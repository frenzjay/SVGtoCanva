// Shared page model. Only the small set of shapes below is passed to previews.
globalThis.Design=(()=>{
  const {identity,compose,point}=ExportPPTX;
  const values=v=>String(v??"").match(/[-+]?(?:\d+\.?\d*|\.\d+)(?:[eE][-+]?\d+)?/g)?.map(Number)||[];
  const clamp=n=>Math.min(1,Math.max(0,n));
  const pct=v=>String(v).endsWith("%")?parseFloat(v)/100:parseFloat(v);
  function length(v,base=1,em=16,alt=0){
    if(v==null || v==="")return alt;
    const n=parseFloat(v); if(!Number.isFinite(n))return alt;
    const unit=String(v).trim().match(/[%a-z]+$/i)?.[0]?.toLowerCase()||"px";
    return n*({mm:96/25.4,cm:96/2.54,in:96,pt:96/72,pc:16,em,rem:16,"%":base/100,q:96/101.6}[unit]??1);
  }
  function transform(str){
    let m=identity;
    for(const [,type,params] of String(str||"").matchAll(/(\w+)\s*\(([^)]*)\)/g)){
      const args=values(params),[x,y,z]=args;
      let a;
      if(type==="matrix"&&args.length===6)a=args;
      if(type==="translate")a=[1,0,0,1,x,y||0];
      if(type==="scale")a=[x,0,0,y??x,0,0];
      if(type==="rotate"){
        const r=x*Math.PI/180,c=Math.cos(r),s=Math.sin(r);
        a=[c,s,-s,c,(y||0)*(1-c)+(z||0)*s,(z||0)*(1-c)-(y||0)*s];
      }
      if(type==="skewX")a=[1,0,Math.tan(x*Math.PI/180),1,0,0];
      if(type==="skewY")a=[1,Math.tan(x*Math.PI/180),0,1,0,0];
      if(!a||!a.every(Number.isFinite))throw Error("Unsupported transform "+type);
      m=compose(m,a);
    }
    return m;
  }
  function page(title,width,height){
    if(!(width>0 && height>0 && isFinite(width+height)))throw Error("Missing page size.");
    return {title,width,height,root:{tag:"g",attrs:{},children:[]},defs:new Map(),warnings:new Set()};
  }
  function measure(runs){
    let width=0;
    for(const {style:s,str} of runs){
      // Leave space for replacement fonts. Text is never auto-shrunk.
      width+=Array.from(str,c=>/[ilt.,' |!]/.test(c)?.34:/[MW@%]/.test(c)?.99:c.charCodeAt(0)>1000?1:.67)
                  .reduce((sum,v)=>sum+v,0)*s.size+str.length*(s["letter-spacing"]||0);
    }
    return width;
  }
  function text(x,y,runs,anchor="start",baseline=.38,name=""){
    const size=Math.max(...runs.map(r=>r.style.size));
    const width=Math.max(size*1.2,measure(runs)*1.09+size*.25);
    return {tag:"text",name,runs,attrs:{x,y,size,width,anchor,baseline}};
  }
  const flatten=root=>root.tag==="g"?root.children.flatMap(flatten):[root];
  function metrics(p){
    let groups=0;
    function count(node){if(node.tag==="g"){if(!node.layout&&node.children.length>1)groups++;node.children.forEach(count)}}
    p.root.children.forEach(count);
    const leaves=flatten(p.root),texts=leaves.filter(n=>n.tag==="text"),images=leaves.filter(n=>n.tag==="image");
    if(!leaves.length)throw Error("No supported visible objects on this page.");
    return {count:leaves.length,groups,texts,images:images.length,shapes:leaves.length-texts.length-images.length,gradients:p.defs.size};
  }
  const xstr=s=>String(s).replace(/&/g,"&amp;").replace(/"/g,"&quot;").replace(/</g,"&lt;").replace(/>/g,"&gt;").replace(/[\x00-\x08\x0B\x0C\x0E-\x1F]/g,"");
  function attrs(obj){
    return Object.entries(obj).filter(([,v])=>v!=null).map(([k,v])=>' '+k+'="'+xstr(v)+'"').join("");
  }
  function render(p) {
    function markup(n){
      if(n.tag==="text"){
        const {x,y,anchor,size,baseline}=n.attrs;
        const body=n.runs.map(({str,style:s})=>'<tspan'+attrs({"font-family":s.family,"font-size":s.size,"font-weight":s["font-weight"],"font-style":s["font-style"],"letter-spacing":s["letter-spacing"],fill:s.fill,"fill-opacity":(s.alpha??1)*(s["fill-opacity"]??1)})+'>'+xstr(str)+'</tspan>').join("");
        return '<text xml:space="preserve"'+attrs({x,y:y+(.38-baseline)*size,"text-anchor":anchor,transform:n.matrix?"matrix("+n.matrix.join(" ")+")":null})+'>'+body+'</text>';
      }
      const a={...n.attrs};
      if(n.matrix)a.transform="matrix("+n.matrix.join(" ")+")";
      return '<'+n.tag+attrs(a)+'>'+(n.children||[]).map(markup).join("")+'</'+n.tag+'>';
    }
    return '<svg xmlns="http://www.w3.org/2000/svg" width="'+p.width+'" height="'+p.height+'" viewBox="0 0 '+p.width+' '+p.height+'"><defs>'+Array.from(p.defs.values(),markup).join("")+'</defs>'+markup(p.root)+'</svg>';
  }
  return {page,text,metrics,render,transform,length,pct,values,clamp,measure,flatten};
})();
