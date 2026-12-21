import fs from 'node:fs';
import path from 'node:path';
import zlib from 'node:zlib';
import {exportPdfPages} from './pdf-reader.mjs';

const request=JSON.parse(fs.readFileSync(0,'utf8'));
globalThis.cssColors=request.colors||{};
globalThis.encodePng=(width,height,data)=>{
  const uint=n=>{const b=Buffer.alloc(4);b.writeUInt32BE(n);return b};
  function chunk(type,content){
    const block=Buffer.concat([Buffer.from(type),content]);
    return Buffer.concat([uint(content.length),block,uint(zlib.crc32(block))]);
  }
  const rows=Buffer.alloc(height*(1+4*width));
  for(let y=0;y<height;y++)rows.set(data.subarray(y*width*4,(y+1)*width*4),1+y*(1+4*width));
  const png=Buffer.concat([Buffer.from("89504e470d0a1a0a","hex"),
    chunk("IHDR",Buffer.concat([uint(width),uint(height),Buffer.from([8,6,0,0,0])])),
    chunk("IDAT",zlib.deflateSync(rows)),chunk("IEND",Buffer.alloc(0))]);
  return 'data:image/png;base64,'+png.toString("base64");
};

// Small selector adapter for parsed XML. Styles never execute as code.
function svgDocument(input){
  const all=[];
  function make([tag,attr,children],parent){
    function matches(selector){
      const parts=selector.trim().replace(/\s*>\s*/g,">").split(/(>|\s+)/);
      function test(node,key){
        if(!node||!key)return false;
        const ids=key.match(/#[\w:-]+/g)||[],classes=key.match(/\.[\w-]+/g)||[];
        const name=key.split(/[.#]/)[0];
        return (!name||name==="*"||name===node.localName)&&ids.every(v=>node.getAttribute("id")===v.slice(1))
          &&classes.every(v=>(node.getAttribute("class")||"").split(/\s+/).includes(v.slice(1)));
      }
      let current=node;
      if(!test(current,parts.pop()))return false;
      while(parts.length){
        const sep=parts.pop(),key=parts.pop();
        current=current.parent;
        if(sep!==">")while(current&&!test(current,key))current=current.parent;
        if(!test(current,key))return false;
      }
      return true;
    }
    const node={nodeType:1,localName:tag,parent,matches,
      attributes:Object.entries(attr).map(([name,value])=>({name,value})),
      getAttribute:name=>Object.hasOwn(attr,name)?attr[name]:null,
      get textContent(){return this.childNodes.map(c=>c.nodeType===3?c.nodeValue:c.textContent).join("")}};
    all.push(node);
    node.childNodes=children.map(c=>typeof c==="string"?{nodeType:3,nodeValue:c}:make(c,node));
    node.children=node.childNodes.filter(c=>c.nodeType===1);
    return node;
  }
  return {documentElement:make(input,null),all};
}
function store(p,id){
  const m=Design.metrics(p);
  if(!Number.isFinite(p.width+p.height))throw Error("Invalid page dimensions.");
  fs.writeFileSync(id+".json",JSON.stringify({...p,defs:Array.from(p.defs),warnings:[]}));
  const svg=Design.render(p).replace(/(<svg [^>]*?)width="[^"]*" height="[^"]*"/,(_,prefix)=>{
    const fit=Math.min(1450/p.width,900/p.height);
    return prefix+'width="'+Math.max(1,Math.round(p.width*fit))+'" height="'+Math.max(1,Math.round(p.height*fit))+'"';
  });
  fs.writeFileSync(id+".svg",svg);
  return {id,title:p.title,width:p.width,height:p.height,objects:m.count,groups:m.groups,texts:m.texts.length,
    shapes:m.shapes,images:m.images,gradients:m.gradients,warnings:[...p.warnings],
    fonts:[...new Set(m.texts.flatMap(n=>n.runs.map(r=>r.style.family)))]};
}
async function execute(){
  if(request.action==="export"){
    const pages=request.pages.map(({id,width,height,matrix})=>{
      const p=JSON.parse(fs.readFileSync(id+".json","utf8"));
      return {...p,defs:new Map(p.defs),width,height,matrix};
    });
    const entries=ExportPPTX.packageParts(pages,{grouped:request.group});
    for(const [name,data] of Object.entries(entries)){
      const file=path.join(request.destination,name);
      if(typeof data==="string"&&/="(NaN|Infinity|-Infinity)"/.test(data))throw Error("Check the page dimensions and text sizes.");
      fs.mkdirSync(path.dirname(file),{recursive:true});
      fs.writeFileSync(file,data);
    }
    return {parts:Object.keys(entries).length};
  }
  const {id,kind,title}=request;
  if(kind==="svg")return [store(importSVG(svgDocument(request.tree),title,request.liveText,request.outlineArt),id)];
  if(kind==="pdf"){
    const results=[];
    await exportPdfPages(new Uint8Array(fs.readFileSync(request.file)),msg=>{
      if(msg.type!=="page")return;
      const p=PdfInput.readPage(msg,title);
      if(!p.root.children.length){
        p.warnings.add("Blank or unsupported PDF page.");
        p.root.children.push({tag:"rect",attrs:{x:0,y:0,width:p.width,height:p.height,fill:"#ffffff"}});
        p.root.matrix=ExportPPTX.identity;
      }
      results.push(store(p,id+"_"+msg.index));
    });
    if(!results.length)throw Error("PDF contains no readable pages.");
    return results;
  }
  const {width,height,mime}=request;
  const p=Design.page(title,width,height);
  const href="data:image/"+mime+";base64,"+fs.readFileSync(request.file).toString("base64");
  p.root.children.push({tag:"image",name:title,attrs:{x:0,y:0,width,height,href}});
  p.warnings.add("One movable picture. Text and shapes within a flat image remain pixels.");
  return [store(p,id)];
}
try{console.log("RESULT "+JSON.stringify(await execute()))}
catch(error){console.error(error.message);process.exitCode=1}
