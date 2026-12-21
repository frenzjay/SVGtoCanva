// Read untrusted XML in an inert document. Never insert original markup into the UI.
globalThis.importSVG=(doc,title,liveText=false,outlineArt=false)=>{
  const {length,values,pct,clamp,transform}=Design;
  const {compose,identity,point}=ExportPPTX;
  const root=doc.documentElement;
  if(root.localName!=="svg")throw Error("Invalid SVG. Check the XML or use an SVG saved by your design app.");
  if(doc.all.length>70000)throw Error("This SVG has too many elements. Split it into smaller drawings.");
  const [vx=0,vy=0,sw,sh]=values(root.getAttribute("viewBox"));
  const W=length(root.getAttribute("width"),sw||300,16,sw||300),H=length(root.getAttribute("height"),sh||150,16,sh||150);
  const p=Design.page(title,W,H),warn=msg=>p.warnings.add(msg);
  const w=sw||W,h=sh||H,diag=Math.hypot(w,h)/Math.SQRT2;
  function viewport(sw,sh,W,H,x,y,ratio="xMidYMid meet"){
    let a=W/sw,b=H/sh,dx=0,dy=0;
    if(!ratio.includes("none")){
      a=b=ratio.includes("slice")?Math.max(a,b):Math.min(a,b);
      dx=(W-sw*a)*(ratio.includes("xMin")?0:ratio.includes("xMax")?1:.5);
      dy=(H-sh*a)*(ratio.includes("YMin")?0:ratio.includes("YMax")?1:.5);
    }
    return [a,0,0,b,dx-x*a,dy-y*b];
  }
  p.root.matrix=viewport(w,h,W,H,vx,vy,root.getAttribute("preserveAspectRatio")||undefined);
  const allIds=new Map(Array.from(doc.all.filter(el=>el.getAttribute("id")),e=>[e.getAttribute("id"),e]));
  const href=el=>el.getAttribute("href")||el.getAttribute("xlink:href")||"";
  const ref=el=>href(el).startsWith("#")?allIds.get(href(el).slice(1)):null;
  const styleRules=[];
  function declarations(raw){
    const result=Object.create(null);
    for(const piece of raw.split(";")){
      const i=piece.indexOf(":");if(i<0)continue;
      const k=piece.slice(0,i).trim(),v=piece.slice(i+1).replace(/!important/g,"").trim();
      if(k==="font"){
        const m=v.match(/^(.*?)\s*(\d+(?:\.\d+)?(?:px|pt|em|rem|%))(?:\/\S+)?\s+(.+)/i);
        if(m){result["font-size"]=m[2];result["font-family"]=m[3];result["font-weight"]=m[1].match(/bold|[1-9]00/)?.[0]||"400";result["font-style"]=/italic/.test(m[1])?"italic":"normal"}
      }else result[k]=v;
    }
    return result;
  }
  for(const block of doc.all.filter(el=>el.localName==="style")){
    const css=block.textContent.replace(/\/\*[\s\S]*?\*\//g,"").replace(/@import\s+(?:url\([^)]*\)|"[^"]*"|'[^']*')[^;]*;/gi,"");
    for(const [,selectors,decl] of css.matchAll(/([^{}]+)\{([^{}]*)\}/g)){
      const style=declarations(decl);
      for(const selector of selectors.split(",")){
        if(selector.includes("@")||selector.length>250)continue;
        try{root.matches(selector)}catch{continue}
        const rank=(selector.match(/#/g)||[]).length*100+(selector.match(/[.:\[]/g)||[]).length*10+(selector.match(/(^|\s)[a-z]/ig)||[]).length;
        styleRules.push({selector,style,rank});
      }
    }
  }
  styleRules.sort((a,b)=>a.rank-b.rank);
  const cache=new WeakMap();
  function attributes(el){
    if(cache.has(el))return cache.get(el);
    const a=Object.fromEntries(Array.from(el.attributes,x=>[x.name,x.value]));
    for(const rule of styleRules)if(el.matches(rule.selector))Object.assign(a,rule.style);
    Object.assign(a,declarations(a.style||""));
    cache.set(el,a);return a;
  }
  function cascade(el,parent){
    const a=attributes(el);
    const s={...parent};
    for(const [key,v] of Object.entries(a)){
      if(v==="inherit")continue;
      if(key.startsWith("--")||/^(?:color|fill|stroke|font|paint-order|text-anchor|visibility|letter-spacing|dominant-baseline|stop-)/.test(key))s[key]=v;
    }
    s.alpha=parent.alpha*clamp(pct(a.opacity??1));
    s.size=length(a["font-size"],parent.size,parent.size,parent.size);
    return s;
  }
  const initial={alpha:1,size:16,fill:"#000000",color:"#000000","font-family":"serif"};
  const named={black:"#000000",white:"#ffffff",red:"#ff0000",green:"#008000",blue:"#0000ff",transparent:"#00000000",yellow:"#ffff00",navy:"#000080",orange:"#ffa500",purple:"#800080",gold:"#ffd700",gray:"#808080",grey:"#808080",teal:"#008080"};
  function solid(v,s){
    v=v.trim().replace(/var\((--[\w-]+)(?:,\s*([^)]+))?\)/g,(_,key,f)=>s[key]||f||"black").toLowerCase();
    if(v==="currentcolor")v=s.color||"black";
    v=named[v]||v;
    if(!v.startsWith("#")){
      const hsl=v.match(/^hsla?\(.*\)$/);
      if (hsl){
        let [h,s,l,a=1]=values(v);s/=100;l/=100;
        const f=n=>{const k=(n+h/30)%12;return Math.round(255*(l-s*Math.min(l,1-l)*Math.max(-1,Math.min(k-3,9-k,1))))};
        v="rgba("+[f(0),f(8),f(4),a].join(",")+")";
      }else v=globalThis.cssColors[v]||v;
    }
    if(/^rgba?\(/.test(v)){
      let [r,g,b,a=1]=values(v);
      if(/^[^(]+\([\d.]+%/.test(v)){r*=2.55;g*=2.55;b*=2.55}
      return ["#"+[r,g,b].map(n=>Math.round(clamp(n/255)*255).toString(16).padStart(2,"0")).join(""),a];
    }
    if(/^#[a-f0-9]{3,4}$/i.test(v))v="#"+v.slice(1).split("").map(c=>c+c).join("");
    if(!/^#[a-f0-9]{6}([a-f0-9]{2})?$/i.test(v)){warn("A color was unavailable and became black.");return ["#000000",1]}
    return [v.slice(0,7),v.length===9?parseInt(v.slice(7),16)/255:1];
  }
  const gradKeys=new Map();
  function gradient(el,bounds){
    let a={},stops=[];
    for(let sub=el,level=0;sub && level<16;sub=ref(sub),level++){
      a={...attributes(sub),...a};
      if(!stops.length)stops=Array.from(sub.children).filter(c=>c.localName==="stop");
    }
    const user=a.gradientUnits==="userSpaceOnUse",key=a.id+(user?"/"+bounds.join(","):"");
    if(gradKeys.has(key))return gradKeys.get(key);
    const id="gradient"+(gradKeys.size+1),radial=el.localName==="radialGradient";
    const [left,top,bw,bh]=user?bounds:[0,0,1,1];
    const matrix=transform(a.gradientTransform);
    const pt=(x,y)=>{
      const [px,py]=point(matrix,length(x,user?w:1),length(y,user?h:1));
      return [(px-left)/(bw||1),(py-top)/(bh||1)];
    };
    const attrs={id};
    if(radial){
      [attrs.cx,attrs.cy]=pt(a.cx??"50%",a.cy??"50%");
      attrs.r=length(a.r??"50%",user?diag:1)*ExportPPTX.scaleX(matrix)/(Math.min(bw||1,bh||1));
      if(a.fx||a.fy||a.fr)warn("Off-center radial highlights are approximated.");
    }else{
      [attrs.x1,attrs.y1]=pt(a.x1??0,a.y1??0);
      [attrs.x2,attrs.y2]=pt(a.x2??"100%",a.y2??0);
    }
    if(a.spreadMethod && a.spreadMethod!=="pad")warn("Repeating gradients use a single blend.");
    let pos=0;
    const children=stops.map(stop=>{
      const s=cascade(stop,cascade(el,initial)),[value,alpha]=solid(s["stop-color"]||"black",s);
      pos=Math.max(pos,clamp(pct(attributes(stop).offset||0)));
      return {tag:"stop",attrs:{offset:pos,"stop-color":value,"stop-opacity":alpha*clamp(pct(s["stop-opacity"]??1))}};
    });
    if(!children.length)return null;
    if(children.length===1)children.push({tag:"stop",attrs:{...children[0].attrs,offset:1}});
    p.defs.set(id,{tag:el.localName,attrs,children});gradKeys.set(key,id);return id;
  }
  function paint(s,key,bounds){
    let v=String(s[key]||"none").trim(),alpha=clamp(pct(s[key+"-opacity"]??1))*s.alpha;
    if(v==="none")return {[key]:"none"};
    const link=v.match(/^url\(\s*['"]?#([^'") ]+)['"]?\s*\)\s*(.*)$/);
    if(link){
      const el=allIds.get(link[1]);
      if(el && /^(linear|radial)Gradient$/.test(el.localName)){
        const id=gradient(el,bounds);
        if(id)return {[key]:"url(#"+id+")",[key+"-opacity"]:alpha};
      }
      warn("Patterns or missing paint references use a fallback color.");v=link[2]||"#808080";
    }
    const [color,op]=solid(v,s);
    return {[key]:color,[key+"-opacity"]:alpha*op};
  }
  function textNodes(el,s,m,name){
    const a=attributes(el),lines=[];
    const initialX=length(a.x,w,s.size);
    let x=initialX+length(a.dx,w,s.size),y=length(a.y,h,s.size)+length(a.dy,h,s.size);
    let runs=[],base=s;
    function finish(){
      if(runs.length && runs.some(r=>r.str.trim())){
        const align={"middle":0,"central":0,"hanging":-.4,"text-before-edge":-.5}[base["dominant-baseline"]]??.38;
        const t=Design.text(x,y,runs,base["text-anchor"],align,name);
        t.matrix=m;
        if(outlineArt)t.sourceIndex=Number(a["data-outline-index"]);
        const f=runs[0].style;
        if(liveText){
          // One regular editable field, including its effects. Do not leave
          // behind separate copies of a word when the user changes the text.
          for(const {style} of runs){
            if(outlineArt && style.stroke!=="none" && style["stroke-width"]>0 &&
               style.fill!=="none" && style.stroke.startsWith("#")){
              style.outline={ink:style.stroke,alpha:style["stroke-opacity"]??1,radius:style["stroke-width"]/2};
            }
            if(style["paint-order"]?.startsWith("stroke") && style.stroke!=="none" &&
               style["stroke-width"]>0 && style.fill!=="none" && style.stroke!==style.fill &&
               style.stroke.startsWith("#")){
              style.glow={color:style.stroke,radius:style["stroke-width"]*1.05,alpha:style["stroke-opacity"]??1};
              style["stroke-width"]=Math.min(style.size*.022,style["stroke-width"]*.25);
            }
          }
        }else if(runs.length===1 && f.stroke!=="none" && f["stroke-width"]>0){
          // Plain WordArt has a tight ink box. Regular text boxes have margins
          // for font substitution that would visibly stretch these letters.
          t.wordArt=true;
          t.attrs.width=Math.max(1,Design.measure(runs)*.90);
          t.attrs.height=f.size*(/[a-z]/.test(runs[0].str)?.90:.74);
          if(f["paint-order"]?.startsWith("stroke") && f.fill!=="none" && f.fill!==f.stroke){
            const outline={...f,fill:f.stroke,"fill-opacity":f["stroke-opacity"]};
            lines.push({...t,name:(name||runs[0].str)+" outline",runs:[{str:runs[0].str,style:outline}]});
            t.runs=[{str:runs[0].str,style:{...f,stroke:"none",shadow:null}}];
          }
        }
        lines.push(t);
      }
      runs=[];
    }
    function visit(node,style,depth){
      if(depth>30)throw Error("Too many nested text spans.");
      for(const child of node.childNodes){
        if(child.nodeType===3){
          let str=child.nodeValue.replace(/[\r\n\t ]+/g," ");
          if(!runs.length)str=str.trimStart();
          if(!str)continue;
          const f=style["font-family"].split(",")[0].trim().replace(/['"]/g,"");
          const family=({"sans-serif":"Arial",serif:"Times New Roman",monospace:"Courier New","system-ui":"Arial",Z003:"Noto Serif Display",P052:"Noto Serif"})[f]||f||"Arial";
          const size=style.size*(f==="Z003"?.85:f==="P052"?.93:1);
          const ink=paint(style,"fill",[0,0,w,h]);
          const edge=paint(style,"stroke",[0,0,w,h]);
          runs.push({str,style:{family,size,...ink,...edge,shadow:style.shadow,
            "stroke-width":length(style["stroke-width"],diag,size,1),"paint-order":style["paint-order"],
            "stroke-linejoin":style["stroke-linejoin"],"font-weight":style["font-weight"],
            "font-style":style["font-style"],"letter-spacing":length(style["letter-spacing"],size,size)}});
        }else if(child.nodeType===1 && ["tspan","a","textPath"].includes(child.localName)){
          if(child.localName==="textPath")warn("Curved text becomes a straight text box.");
          const b=attributes(child),sub=cascade(child,style);
          if(b.display==="none"||sub.visibility==="hidden")continue;
          if(b.x!=null||b.y!=null||b.dy!=null){
            const advance=Design.measure(runs);finish();
            x=length(b.x,w,sub.size,b.dy!=null?initialX:x+advance)+length(b.dx,w,sub.size);
            y=length(b.y,h,sub.size,y)+length(b.dy,h,sub.size);base=sub;
          }else if(length(b.dx,w,sub.size)>.1*sub.size && runs.length && !/\s$/.test(runs.at(-1).str)){
            runs.at(-1).str+=" ";
          }
          visit(child,sub,depth+1);
        }
      }
    }
    visit(el,s,0);finish();return lines;
  }
  function appendLayer(items,child){
    const behind=items.at(-1);
    if(liveText && child.tag==="text" && behind?.tag==="text" &&
       child.runs.length===1 && behind.runs.length===1 &&
       child.runs[0].str===behind.runs[0].str && child.attrs.anchor===behind.attrs.anchor &&
       child.matrix.every((v,i)=>v===behind.matrix[i])){
      const bg=behind.runs[0].style,fg=child.runs[0].style;
      const dx=behind.attrs.x-child.attrs.x,dy=behind.attrs.y-child.attrs.y;
      // Only merge near-identical overprints, never repeated labels in a list.
      if(bg.family===fg.family && bg.size===fg.size &&
         bg["letter-spacing"]===fg["letter-spacing"] && bg["font-weight"]===fg["font-weight"] &&
         bg["font-style"]===fg["font-style"] && Math.hypot(dx,dy)<=fg.size*.18 &&
         bg.fill.startsWith("#") && bg.stroke===bg.fill && bg["stroke-width"]>0 &&
         fg.stroke!=="none" && fg.fill!==bg.fill){
        fg.shadow={color:bg.fill,alpha:bg["fill-opacity"]??1,dx,dy,blur:0};
        // Some importers calculate a text glow on the untracked run width.
        // Let the font supply its own spacing for the combined outline.
        if(outlineArt && fg.outline){
          fg.outline.back={sourceIndex:behind.sourceIndex,dx,dy,ink:bg.fill,radius:bg["stroke-width"]/2,alpha:bg["fill-opacity"]??1};
        }else if(fg.glow && fg["letter-spacing"]>0)fg["letter-spacing"]=0;
        items.pop();
      }
    }
    items.push(child);
  }
  let visited=0;
  function walk(el,parent,depth=0,using=false){
    if(++visited>80000||depth>80)throw Error("Too many nested or repeated objects.");
    const tag=el.localName,a=attributes(el);
    if(["style","title","metadata","desc","defs","clipPath","mask","pattern","filter","radialGradient","linearGradient","marker"].includes(tag)||a.display==="none"||(tag==="symbol"&&!using))return [];
    const s=cascade(el,parent);
    if(!s.alpha)return [];
    const name=a["inkscape:label"]||a["aria-label"]||a.id||"";
    let matrix=transform(a.transform);
    const X=k=>length(a[k],w,s.size),Y=k=>length(a[k],h,s.size);
    const x=X("x"),y=Y("y");
    if(tag==="image" && a["data-page-effect"]==="true"){
      const data=href(el);
      if(/^data:image\/png;base64,[a-z0-9+/]+=*$/i.test(data))
        return [{tag,attrs:{x,y,width:X("width"),height:Y("height"),href:data},pageAligned:true,name}];
    }
    if(s.visibility==="hidden" && tag==="image")return [];
    const filter=allIds.get((a.filter||"").match(/^url\(\s*['"]?#([^)'"]+)/)?.[1]);
    const drop=filter?.children.length===1 && filter.children[0].localName==="feDropShadow";
    if(drop){
      const t=attributes(filter.children[0]);
      const [color,alpha]=solid(t["flood-color"]||"black",s);
      s.shadow={color,alpha:alpha*clamp(pct(t["flood-opacity"]??1)),dx:length(t.dx??2),dy:length(t.dy??2),blur:length(t.stdDeviation??2)};
    }
    if([a["clip-path"],a.mask,!drop && a.filter,a["marker-end"],a["marker-start"]].some(v=>v&&v!=="none"))warn("Some clipping, masks, filters or markers are approximated in PPTX.");
    if(tag==="rect" && filter?.children[0]?.localName==="feTurbulence" && !a.fill &&
       !filter.children.some(c=>["SourceGraphic","SourceAlpha"].includes(attributes(c).in)))return [];
    if(tag==="use"){
      const original=ref(el);if(!original){warn("An external or missing symbol was skipped.");return []}
      matrix=compose(matrix,[1,0,0,1,x,y]);
      const [vx,vy,bw,bh]=values(original.getAttribute("viewBox"));
      if(bw&&bh)matrix=compose(matrix,viewport(bw,bh,X("width")||bw,Y("height")||bh,vx,vy));
      return [{tag:"g",attrs:{},matrix,name,children:walk(original,s,depth+1,true)}];
    }
    if(["svg","symbol","g","a","switch"].includes(tag)){
      if(tag==="svg"){
        const [vx,vy,bw,bh]=values(a.viewBox);
        matrix=compose(matrix,[1,0,0,1,x,y]);
        if(bw&&bh)matrix=compose(matrix,viewport(bw,bh,X("width")||bw,Y("height")||bh,vx,vy,a.preserveAspectRatio));
      }
      const children=[];
      for(const c of el.children){
        for(const item of walk(c,s,depth+1))appendLayer(children,item);
        if(tag==="switch"&&children.length)break;
      }
      return children.length?[{tag:"g",attrs:{},name,matrix,children}]:[];
    }
    if(s.visibility==="hidden")return [];
    if(tag==="text")return textNodes(el,s,matrix,name);
    let kind=tag,attrs,bounds=[vx,vy,w,h];
    if(tag==="rect"||tag==="image"){
      const width=X("width"),height=Y("height");
      if(width<=0 || height<=0)return [];
      bounds=[x,y,width,height];attrs={x,y,width,height};
      if(tag==="rect")attrs.rx=Math.min(X("rx")||Y("ry"),width/2,height/2);
      else{
        const data=href(el).replace(/\s/g,"");
        if(!/^data:image\/(?:png|jpeg|gif);base64,[a-z0-9+/]+=*$/i.test(data)){
          warn("A linked or unsupported image was skipped. Embed it as PNG or JPEG in the SVG.");return [];
        }
        return [{tag,attrs:{...attrs,href:data,opacity:s.alpha},matrix,name}];
      }
    }else if(tag==="circle"||tag==="ellipse"){
      kind="ellipse";
      const cx=X("cx"),cy=Y("cy"),r=length(a.r,diag,s.size),rx=r||X("rx"),ry=r||Y("ry");
      if(!(rx>0 && ry>0))return [];
      bounds=[cx-rx,cy-ry,rx*2,ry*2];attrs={cx,cy,rx,ry};
    }else if(tag==="line"){
      attrs={x1:X("x1"),x2:X("x2"),y1:Y("y1"),y2:Y("y2")};
    }else if(["polygon","polyline","path"].includes(tag)){
      kind="path";
      const d=tag==="path"?a.d:a.points?"M"+a.points+(tag==="polygon"?" Z":""):"";
      if(!d?.trim())return [];
      try{
        const steps=SVGPaths.read(d);
        if(steps.length<2)return [];
        let lo=Infinity,top=Infinity,hi=-Infinity,bottom=-Infinity;
        for(const step of steps)for(let i=1;i<step.length;i+=2){
          lo=Math.min(lo,step[i]);hi=Math.max(hi,step[i]);top=Math.min(top,step[i+1]);bottom=Math.max(bottom,step[i+1]);
        }
        bounds=[lo,top,hi-lo,bottom-top];
      }catch(e){warn(e.message+" One path was skipped.");return []}
      attrs={d};
    }else{
      if(el.namespaceURI===root.namespaceURI)warn("Skipped unsupported "+tag+" content.");
      return [];
    }
    const ink=kind==="line"?{fill:"none"}:paint(s,"fill",bounds),edge=paint(s,"stroke",bounds);
    if(ink.fill==="none"&&edge.stroke==="none")return [];
    const dash=s["stroke-dasharray"];
    return [{tag:kind,attrs:{...attrs,...ink,...edge,"stroke-width":length(s["stroke-width"],diag,s.size,1),
      "stroke-dasharray":dash && dash!=="none"?values(dash).join(" "):null,"stroke-linecap":s["stroke-linecap"],"fill-rule":s["fill-rule"]},matrix,name}];
  }
  const style=cascade(root,initial);
  p.root.matrix=compose(p.root.matrix,transform(attributes(root).transform));
  for(const child of root.children)for(const item of walk(child,style))appendLayer(p.root.children,item);
  if(!Design.flatten(p.root).length)throw Error("No supported shapes or text found. Embed linked images in the SVG first.");
  return p;
};
