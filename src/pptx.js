/* Convert normalized geometry into editable PowerPoint shapes.
   No remote conversion, page screenshots, or font outlines. */
(function () {
  "use strict";
  const drawing = "http://schemas.openxmlformats.org/drawingml/2006/main";
  const presentation = "http://schemas.openxmlformats.org/presentationml/2006/main";
  const rel = "http://schemas.openxmlformats.org/officeDocument/2006/relationships";
  const ns = 'xmlns:p="' + presentation + '" xmlns:a="' + drawing + '" xmlns:r="' + rel + '"';
  const xml = '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>';
  const mime = "application/vnd.openxmlformats-officedocument.presentationml.presentation";
  const round = Math.round;
  const escape = str => String(str).replace(/&/g,"&amp;").replace(/</g,"&lt;")
    .replace(/>/g,"&gt;").replace(/"/g,"&quot;").replace(/[\x00-\x08\x0B\x0C\x0E-\x1F]/g,"");
  const numbers = str => (str.match(/[-+]?(?:\d*\.)?\d+(?:[Ee][+-]?\d+)?/g) || []).map(Number);
  const percent = v => parseFloat(v) / (String(v).endsWith("%") ? 100 : 1);
  const pct = n => round(100000 * Math.min(1, Math.max(0, n)));
  const pretty = name => name.replace(/^Layer_/, "").replace(/[-_]/g, " ").replace(/^./, c => c.toUpperCase());

  const identity = [1,0,0,1,0,0];
  function compose([a,b,c,d,e,f], [g,h,i,j,k,l]) {
    return [a*g+c*h,b*g+d*h,a*i+c*j,b*i+d*j,a*k+c*l+e,b*k+d*l+f];
  }
  const point = ([a,b,c,d,e,f],x,y) => [a*x+c*y+e,b*x+d*y+f];
  const scaleX = m => Math.hypot(m[0], m[1]);
  const scaleY = m => Math.hypot(m[2], m[3]);
  function bounds(points) {
    let x=Infinity,y=Infinity,x2=-Infinity,y2=-Infinity;
    for(const [u,v] of points){x=Math.min(x,u);y=Math.min(y,v);x2=Math.max(x2,u);y2=Math.max(y2,v)}
    return {x,y,w:x2-x,h:y2-y};
  }
  function boxAt(m,cx,cy,w,h) {
    const [mx,my] = point(m,cx,cy);
    w *= scaleX(m);
    h *= scaleY(m);
    const flip = m[0]*m[3] < m[1]*m[2];
    let deg = Math.atan2(m[1],m[0])*180/Math.PI + (flip ? 180 : 0);
    return {x:mx-w/2,y:my-h/2,w,h,rot:round((deg+360)%360*60000),flipH:flip};
  }

  function color(hex,opacity = 1) {
    let val = hex.replace("#","").toUpperCase();
    if (val.length === 3) val = val.replace(/./g, c => c+c);
    if (!/^[0-9A-F]{6}$/.test(val)) throw Error("Unsupported color " + hex);
    return `<a:srgbClr val="${val}">${opacity < 1 ? '<a:alpha val="'+pct(opacity)+'"/>' : ''}</a:srgbClr>`;
  }
  function fill(paint,alpha,defs) {
    if (!paint || paint === "none") return '<a:noFill/>';
    if (!paint.startsWith("url(")) return '<a:solidFill>'+color(paint,alpha)+'</a:solidFill>';
    const grad = defs.get(paint.slice(5,-1));
    if (!grad) throw Error("Missing gradient " + paint);
    const a = grad.attrs;
    let mode, radius = 1;
    if (grad.tag === "radialGradient") {
      const x = percent(a.cx), y = percent(a.cy);
      // Circle gradients in DrawingML run to the furthest corner of the tile.
      radius = percent(a.r) / Math.hypot(Math.max(x,1-x),Math.max(y,1-y));
      mode = `<a:path path="circle"><a:fillToRect l="${pct(x)}" t="${pct(y)}" r="${pct(1-x)}" b="${pct(1-y)}"/></a:path>`;
    } else {
      const angle = Math.atan2(percent(a.y2)-percent(a.y1), percent(a.x2)-percent(a.x1));
      mode = `<a:lin ang="${round((angle*180/Math.PI+360)%360*60000)}" scaled="1"/>`;
    }
    const stops = grad.children.map(({attrs:s}) => {
      const stop = color(s["stop-color"], alpha * (s["stop-opacity"] ?? 1));
      return `<a:gs pos="${pct(percent(s.offset)*radius)}">${stop}</a:gs>`;
    });
    return '<a:gradFill rotWithShape="1"><a:gsLst>'+stops.join("")+'</a:gsLst>'+mode+'<a:tileRect/></a:gradFill>';
  }

  const noLine = '<a:ln><a:noFill/></a:ln>';
  function stroke(s, unit, defs) {
    const width = +(s["stroke-width"] ?? 1);
    if (!s.stroke || s.stroke === "none" || !width) return noLine;
    const cap = s["stroke-linecap"] === "round" ? "rnd" : "flat";
    let dash = "";
    if (s["stroke-dasharray"]) {
      const [d,g=d] = numbers(s["stroke-dasharray"]);
      dash = `<a:custDash><a:ds d="${round(d/width*100000)}" sp="${round(g/width*100000)}"/></a:custDash>`;
    }
    return `<a:ln w="${round(unit*width)}" cap="${cap}">`+
      fill(s.stroke,s.alpha*(s["stroke-opacity"] ?? 1),defs)+dash+'<a:round/></a:ln>';
  }

  function preset(kind,adj = "") {
    return `<a:prstGeom prst="${kind}"><a:avLst>${adj}</a:avLst></a:prstGeom>`;
  }
  function freeform(a,m,unit) {
    const ops = [], points = [];
    for (const [kind, ...coords] of SVGPaths.read(a.d)) {
      const pts = [];
      for (let i=0;i<coords.length;i+=2) pts.push(point(m,coords[i],coords[i+1]));
      points.push(...pts);
      ops.push({kind,pts});
    }
    const box = bounds(points);
    const path = ops.map(({kind,pts}) => {
      if (kind === "close") return "<a:close/>";
      const xy = pts.map(([x,y]) => `<a:pt x="${round((x-box.x)*unit)}" y="${round((y-box.y)*unit)}"/>`);
      return `<a:${kind}>${xy.join("")}</a:${kind}>`;
    }).join("");
    const geom = '<a:custGeom><a:avLst/><a:gdLst/><a:ahLst/><a:cxnLst/><a:rect l="l" t="t" r="r" b="b"/><a:pathLst>'+
      `<a:path w="${Math.max(1,round(box.w*unit))}" h="${Math.max(1,round(box.h*unit))}">${path}</a:path></a:pathLst></a:custGeom>`;
    return {box,geom};
  }
  function geometry(tag,a,m,unit) {
    if (tag === "rect" || tag === "image") {
      const w=+a.width, h=+a.height;
      const box = boxAt(m,+(a.x||0)+w/2,+(a.y||0)+h/2,w,h);
      const adj = `<a:gd name="adj" fmla="val ${pct(+a.rx/Math.min(w,h))}"/>`;
      return {box,geom:a.rx ? preset("roundRect",adj) : preset("rect")};
    }
    if (tag === "ellipse") return {box:boxAt(m,+a.cx,+a.cy,2*a.rx,2*a.ry),geom:preset("ellipse")};
    if (tag === "line") {
      const p = point(m,+a.x1,+a.y1), q = point(m,+a.x2,+a.y2);
      const box = bounds([p,q]);
      box.flipV = (q[0]-p[0])*(q[1]-p[1]) < 0;
      return {box,geom:preset("line")};
    }
    if (tag === "path") return freeform(a,m,unit);
    throw Error("Unsupported element " + tag);
  }

  function textBox(node,s,m,ctx) {
    const {x,y,width,size,anchor,baseline=0.38} = node.attrs;
    const runs=node.runs, full=runs.map(r=>r.str).join("");
    const cx=x+(anchor==="middle"?0:anchor==="end"?-width/2:width/2);
    const box=boxAt(m,cx,y-size*baseline,width,node.attrs.height||size*1.16);
    const toSize=n=>round(n*scaleY(m)*ctx.unit/127);
    let boxEffects="";
    const body = runs.map(({str,style}) => {
      const f = style;
      const bold = Number(style["font-weight"])>=600 || style["font-weight"]==="bold";
      const italic = style["font-style"] === "italic";
      const ink = fill(style.fill,(style.alpha??1)*(style["fill-opacity"] ?? 1),ctx.defs);
      const line = f.stroke && f.stroke!=="none" ? stroke({alpha:1,...f},scaleY(m)*ctx.unit,ctx.defs) : "";
      const d=f.shadow,unit=scaleY(m)*ctx.unit;
      const glow=f.glow?'<a:glow rad="'+round(f.glow.radius*unit)+'">'+color(f.glow.color,f.glow.alpha)+'</a:glow>':"";
      const shade=d?'<a:outerShdw blurRad="'+round(2*d.blur*unit)+'" dist="'+round(Math.hypot(d.dx,d.dy)*unit)+'" dir="'+round((Math.atan2(d.dy,d.dx)*180/Math.PI+360)%360*60000)+'" rotWithShape="0">'+color(d.color,d.alpha)+'</a:outerShdw>':"";
      const useBox=glow && shade && runs.length===1;
      if(useBox)boxEffects='<a:effectLst>'+shade+'</a:effectLst>';
      const shadow=glow||shade?'<a:effectLst>'+glow+(useBox?"":shade)+'</a:effectLst>':"";
      const spacing = toSize(+(style["letter-spacing"]||0));
      return `<a:r><a:rPr lang="en-US" sz="${Math.min(400000,Math.max(100,toSize(f.size)))}" b="${+bold}" i="${+italic}" spc="${spacing}" kern="0">`+
        line+ink+shadow+`<a:latin typeface="${escape(f.family)}"/></a:rPr><a:t>${escape(str)}</a:t></a:r>`;
    }).join("");
    const paragraph = `<a:pPr algn="${anchor==="middle"?"ctr":anchor==="end"?"r":"l"}" marL="0" indent="0"><a:lnSpc><a:spcPct val="100000"/></a:lnSpc>`+
      '<a:spcBef><a:spcPts val="0"/></a:spcBef><a:spcAft><a:spcPts val="0"/></a:spcAft><a:buNone/></a:pPr>';
    const warp=node.wordArt?'<a:prstTxWarp prst="textPlain"><a:avLst/></a:prstTxWarp>':"";
    const tx = '<p:txBody><a:bodyPr wrap="none" lIns="0" tIns="0" rIns="0" bIns="0" anchor="ctr">'+warp+'<a:noAutofit/></a:bodyPr>'+
      '<a:lstStyle/><a:p>'+paragraph+body+'</a:p></p:txBody>';
    return {box,props:preset("rect")+'<a:noFill/>'+noLine+boxEffects,tx,name:node.name || full.slice(0,65)};
  }

  function placement(box,unit,group=false) {
    const {x,y,w,h,rot,flipH,flipV}=box;
    const off = `x="${round(x*unit)}" y="${round(y*unit)}"`;
    const ext = `cx="${round(w*unit)}" cy="${round(h*unit)}"`;
    return '<a:xfrm'+(rot?' rot="'+rot+'"':'')+(flipH?' flipH="1"':'')+(flipV?' flipV="1"':'')+'>'+
      `<a:off ${off}/><a:ext ${ext}/>`+(group?`<a:chOff ${off}/><a:chExt ${ext}/>`:'')+'</a:xfrm>';
  }
  function nonVisual(id,name,kind,isText=false) {
    return `<p:nv${kind}Pr><p:cNvPr id="${id}" name="${escape(name)}"/><p:cNv${kind}Pr${isText?' txBox="1"':''}/><p:nvPr/></p:nv${kind}Pr>`;
  }
  function imageShape(a,box,ctx,name,id,alpha) {
    const match = (a.href || a["xlink:href"] || "").match(/^data:image\/(png|jpeg|gif|svg\+xml);base64,(.+)$/i);
    if (!match) throw Error("Use a PNG, JPEG, GIF or SVG for the added logo.");
    const binary = Uint8Array.from(atob(match[2]), c=>c.charCodeAt(0));
    const file = "image"+(++ctx.pkg.media)+"."+match[1].replace("+xml","");
    ctx.pkg.files["ppt/media/"+file]=binary;
    ctx.links.push(["image","../media/"+file]);
    const src = `<a:blip r:embed="rId${ctx.links.length}"><a:alphaModFix amt="${pct(alpha)}"/></a:blip>`;
    return '<p:pic>'+nonVisual(id,name,"Pic")+'<p:blipFill>'+src+'<a:stretch><a:fillRect/></a:stretch></p:blipFill>'+
      '<p:spPr>'+placement(box,ctx.unit)+preset("rect")+noLine+'</p:spPr></p:pic>';
  }
  function walk(node,ctx,m,style,label) {
    const pieces = [];
    for (const item of node.children) {
      const {tag,attrs:a} = item;
      if (["defs","desc","title"].includes(tag) || a.display==="none") continue;
      const mat = item.pageAligned ? ctx.pageMatrix : compose(m,item.matrix || identity);
      const s = {...style,...a,alpha:style.alpha*(a.opacity ?? 1)};
      const name = item.name || (tag + " " + (ctx.id+1));
      if (tag === "g") {
        const groupName = name;
        const children = walk(item,ctx,mat,s,groupName);
        // Keep group geometry in the global coordinate space until the user moves it.
        if ((ctx.grouped || item.outlineGroup) && !item.layout && children.length>1) {
          const box = bounds(children.flatMap(({box:b})=>[[b.x,b.y],[b.x+b.w,b.y+b.h]]));
          const group = '<p:grpSp>'+nonVisual(++ctx.id,groupName,"GrpSp")+
            '<p:grpSpPr>'+placement(box,ctx.unit,true)+'</p:grpSpPr>'+children.map(c=>c.xml).join("")+'</p:grpSp>';
          pieces.push({box,xml:group});
        } else pieces.push(...children);
        continue;
      }
      let shape;
      if (tag === "text") {
        shape = textBox(item,s,mat,ctx);
        if (!shape) continue;
      } else {
        const {box,geom} = geometry(tag,a,mat,ctx.unit);
        if (tag === "image") {
          pieces.push({box,xml:imageShape(a,box,ctx,name,++ctx.id,s.alpha)});
          continue;
        }
        const ink = tag === "line" ? "<a:noFill/>" : fill(s.fill,s.alpha*(s["fill-opacity"] ?? 1),ctx.defs);
        shape = {box, name, props:geom+ink+stroke(s,ctx.unit*Math.sqrt(scaleX(mat)*scaleY(mat)),ctx.defs)};
      }
      const {box,tx,props} = shape;
      const line = tag === "line";
      const nv = nonVisual(++ctx.id,shape.name,line?"CxnSp":"Sp",!!tx);
      const sp = line ? "cxnSp" : "sp";
      const obj = `<p:${sp}>`+nv+'<p:spPr>'+placement(box,ctx.unit)+props+'</p:spPr>'+(tx||"")+`</p:${sp}>`;
      pieces.push({box,xml:obj,tx});
    }
    return pieces;
  }

  function relationships(links) {
    const refs = links.map(([kind,target],i) =>
      `<Relationship Id="rId${i+1}" Type="${rel}/${kind}" Target="${target}"/>`);
    return xml+'<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'+refs.join("")+'</Relationships>';
  }
  const rootGroup = nonVisual(1,"","GrpSp")+'<p:grpSpPr/>';
  function makeSlide(pkg,design,index,grouped) {
    const root = design.root;
    const {width,height} = design;
    const unit = 9525;
    const size = `<p:sldSz cx="${round(width*unit)}" cy="${round(height*unit)}" type="custom"/>`;
    if (pkg.size && pkg.size!==size) throw Error("Use the same page size for all slides.");
    pkg.size = size;
    const ctx = {pkg,unit,width,defs:design.defs,id:1,grouped,pageMatrix:design.matrix||identity,links:[["slideLayout","../slideLayouts/slideLayout1.xml"]]};
    const shapes = walk(root,ctx,compose(design.matrix||identity,root.matrix||identity),{fill:"#000000",alpha:1},"Shape");
    if(!shapes.length) throw Error("No visible objects in "+design.title);
    pkg.count += ctx.id-1;
    const tree = rootGroup+shapes.map(p=>p.xml).join("");
    const slide = `<p:sld ${ns}><p:cSld name="${escape(design.title)}"><p:spTree>${tree}</p:spTree></p:cSld>`+
      '<p:clrMapOvr><a:masterClrMapping/></p:clrMapOvr></p:sld>';
    pkg.files['ppt/slides/slide'+index+'.xml'] = xml+slide;
    pkg.files['ppt/slides/_rels/slide'+index+'.xml.rels'] = relationships(ctx.links);
  }

  function theme() {
    const palette = {dk1:"171A21",lt1:"FFFFFF",dk2:"252733",lt2:"EEF0F8",accent1:"574CD4",accent2:"FA6854",
      accent3:"F4C24A",accent4:"4AD5BF",accent5:"494663",accent6:"9E3150",hlink:"444CF3",folHlink:"5E2BCB"};
    const colors = Object.entries(palette).map(([k,v])=>`<a:${k}>${color(v)}</a:${k}>`).join("");
    const fontBlock = (k,f) => `<a:${k}Font><a:latin typeface="${f}"/><a:ea typeface=""/><a:cs typeface=""/></a:${k}Font>`;
    const solid = '<a:solidFill><a:schemeClr val="phClr"/></a:solidFill>';
    const lines = [6350,12700,19050].map(w=>`<a:ln w="${w}">${solid}<a:prstDash val="solid"/></a:ln>`).join("");
    const effects = '<a:effectStyle><a:effectLst/></a:effectStyle>'.repeat(3);
    return xml+`<a:theme xmlns:a="${drawing}" name="SVGtoCanva"><a:themeElements><a:clrScheme name="Standard">${colors}</a:clrScheme>`+
      '<a:fontScheme name="Export">'+fontBlock("major","Noto Serif Display")+fontBlock("minor","Lato")+'</a:fontScheme>'+
      '<a:fmtScheme name="Export"><a:fillStyleLst>'+solid.repeat(3)+'</a:fillStyleLst><a:lnStyleLst>'+lines+'</a:lnStyleLst>'+
      '<a:effectStyleLst>'+effects+'</a:effectStyleLst><a:bgFillStyleLst>'+solid.repeat(3)+'</a:bgFillStyleLst></a:fmtScheme></a:themeElements></a:theme>';
  }
  function packageParts(designs,{grouped=false}={}) {
    const files = {};
    const pkg = {files,count:0,media:0};
    designs.forEach((d,i)=>makeSlide(pkg,d,i+1,grouped));
    if (!designs.length) throw Error("Choose a file first.");
    const slides = designs.map((_,i)=>`<p:sldId id="${256+i}" r:id="rId${i+2}"/>`).join("");
    files["_rels/.rels"] = relationships([["officeDocument","ppt/presentation.xml"]]);
    files["ppt/presentation.xml"] = xml+`<p:presentation ${ns}><p:sldMasterIdLst><p:sldMasterId id="2147483648" r:id="rId1"/></p:sldMasterIdLst>`+
      `<p:sldIdLst>${slides}</p:sldIdLst>${pkg.size}<p:notesSz cx="6858000" cy="9144000"/></p:presentation>`;
    files["ppt/_rels/presentation.xml.rels"] = relationships([["slideMaster","slideMasters/slideMaster1.xml"],
      ...designs.map((_,i)=>["slide","slides/slide"+(i+1)+".xml"])]);
    const tree = '<p:spTree>'+rootGroup+'</p:spTree>';
    files["ppt/slideMasters/slideMaster1.xml"] = xml+`<p:sldMaster ${ns}><p:cSld>${tree}</p:cSld>`+
      '<p:clrMap bg1="lt1" tx1="dk1" bg2="lt2" tx2="dk2" accent1="accent1" accent2="accent2" accent3="accent3" accent4="accent4" accent5="accent5" accent6="accent6" hlink="hlink" folHlink="folHlink"/>'+
      '<p:sldLayoutIdLst><p:sldLayoutId id="2147483649" r:id="rId1"/></p:sldLayoutIdLst><p:txStyles><p:titleStyle/><p:bodyStyle/><p:otherStyle/></p:txStyles></p:sldMaster>';
    files["ppt/slideMasters/_rels/slideMaster1.xml.rels"] = relationships([["slideLayout","../slideLayouts/slideLayout1.xml"],["theme","../theme/theme1.xml"]]);
    files["ppt/slideLayouts/slideLayout1.xml"] = xml+`<p:sldLayout ${ns} type="blank" preserve="1"><p:cSld name="Blank">${tree}</p:cSld>`+
      '<p:clrMapOvr><a:masterClrMapping/></p:clrMapOvr></p:sldLayout>';
    files["ppt/slideLayouts/_rels/slideLayout1.xml.rels"] = relationships([["slideMaster","../slideMasters/slideMaster1.xml"]]);
    files["ppt/theme/theme1.xml"] = theme();
    const types = {"presentation.xml":"presentation.main","slideMasters/slideMaster1.xml":"slideMaster","slideLayouts/slideLayout1.xml":"slideLayout"};
    designs.forEach((_,i)=>types["slides/slide"+(i+1)+".xml"]="slide");
    const overrides = Object.entries(types).map(([path,kind])=>
      `<Override PartName="/ppt/${path}" ContentType="application/vnd.openxmlformats-officedocument.presentationml.${kind}+xml"/>`).join("");
    const media = {png:"png",jpeg:"jpeg",gif:"gif",svg:"svg+xml"};
    const defaults = Object.entries(media).map(([ext,kind])=>`<Default Extension="${ext}" ContentType="image/${kind}"/>`).join("");
    files["[Content_Types].xml"] = xml+'<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">'+
      '<Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/><Default Extension="xml" ContentType="application/xml"/>'+
      defaults+overrides+'<Override PartName="/ppt/theme/theme1.xml" ContentType="application/vnd.openxmlformats-officedocument.theme+xml"/></Types>';
    return files;
  }

  globalThis.ExportPPTX = {packageParts,compose,identity,point,scaleX,scaleY};
})();
