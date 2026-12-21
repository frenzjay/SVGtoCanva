// Decode each PDF paint operation into the same editable primitives as SVG.
globalThis.PdfInput=(()=>{
  const {identity,point,compose}=ExportPPTX;
  const translate=(x,y)=>[1,0,0,1,x,y];
  function pathData(data){
    let out="";
    for(let i=0;i<data.length;){
      const cmd=data[i++],count=[2,2,6,4,0][cmd];
      if(count==null)return "";
      out+="MLCQZ"[cmd];
      for(let j=0;j<count;j++)out+=(j?" ":"")+Math.round(data[i++]*10000)/10000;
    }
    return out;
  }
  function picture(img){
    if(!img?.data)return null;
    const {width,height,data,kind}=img;
    const raw={data:new Uint8Array(width*height*4)};
    if(kind===3)raw.data.set(data);
    else for(let i=0;i<width*height;i++){
      if(kind===2)raw.data.set(data.subarray(i*3,i*3+3),4*i);
      else{
        const byte=data[Math.floor(i/width)*Math.ceil(width/8)+Math.floor((i%width)/8)];
        raw.data.fill(byte&(128>>(i%width%8))?255:0,i*4,i*4+3);
      }
      raw.data[i*4+3]=255;
    }
    return globalThis.encodePng(width,height,raw.data);
  }
  function readPage({page,ops,assets,fonts,index},title){
    const [x0,y0,x1,y1]=page.view,unit=(page.userUnit||1)*4/3;
    const rotated=page.rotate%180!==0;
    const width=rotated?y1-y0:x1-x0,height=rotated?x1-x0:y1-y0;
    const p=Design.page(title+" · "+(index+1),width*unit,height*unit);
    const initial=({0:[1,0,0,-1,-x0,y1],90:[0,1,1,0,-y0,-x0],180:[-1,0,0,1,x1,-y0],270:[0,-1,-1,0,y1,x1]})[page.rotate]||identity;
    const stack=[],items=p.root.children,warn=m=>p.warnings.add(m);
    let s={matrix:initial,fill:"#000000",stroke:"#000000",width:1,ca:1,CA:1,font:"Arial",size:12,scale:1,char:0,space:0,rise:0,leading:0,mode:0};
    let line=identity,offset=0,clipNext=false;
    p.root.matrix=[unit,0,0,unit,0,0];
    function gradient(key,bounds){
      const pattern=assets.get(key);
      if(pattern?.[0]!=="RadialAxial"){warn("A PDF pattern could not be reproduced.");return "#888888"}
      const [,type,,stops,a,b,,r]=pattern,id="g"+p.defs.size;
      const [l,t,R,B]=bounds||[0,0,width,height],w=R-l||1,h=B-t||1;
      const radial=type==="radial";
      const attrs=radial?{id,cx:(b[0]-l)/w,cy:(b[1]-t)/h,r:r/Math.min(w,h)}:
        {id,x1:(a[0]-l)/w,y1:(a[1]-t)/h,x2:(b[0]-l)/w,y2:(b[1]-t)/h};
      p.defs.set(id,{tag:radial?"radialGradient":"linearGradient",attrs,children:stops.map(([offset,hex])=>({tag:"stop",attrs:{offset,"stop-color":hex}}))});
      return "url(#"+id+")";
    }
    function ink(val,bounds){return typeof val==="string"&&val.startsWith("#")?val:gradient(val,bounds)}
    function text(glyphs){
      let str="",advance=0,nominal=0;
      const size=Math.abs(s.size);
      for(const g of glyphs){
        if(typeof g==="number"){advance-=g*size/1000;continue}
        if(!g)continue;
        str+=g.unicode||"";
        nominal+=(g.width||0)*size/1000;
        advance+=s.char+(g.isSpace?s.space:0);
      }
      const at=compose(compose(s.matrix,line),translate(offset,s.rise));
      offset+=(advance+nominal)*s.scale;
      if(!str.trim()||s.mode===3||s.mode===7||!size)return;
      const raw=(fonts[s.font]||s.font).replace(/^[A-Z]{6}\+/,"");
      const family=raw.replace(/[-,](regular|medium|bold|light|italic|black|semibold|book|oblique|heavy|roman|thin|extra|normal|PSMT).*/i,"").replace(/PSMT$/,"").replace(/([a-z])([A-Z])/g,"$1 $2");
      const weight=/Bold|Black|Heavy/i.test(raw)?"700":"400",style=/Italic|Oblique/i.test(raw)?"italic":"normal";
      const run={str,style:{family,size,fill:ink(s.fill),alpha:s.ca,"font-weight":weight,"font-style":style,"letter-spacing":advance/Math.max(1,str.length)}};
      // Normalize the font matrix so the output uses ordinary font sizes.
      const sy=Math.hypot(at[2],at[3])||1;
      run.style.size*=sy;run.style["letter-spacing"]*=sy;
      const node=Design.text(0,0,[run]);
      node.attrs.width=Math.max(node.attrs.width,(advance+nominal)*sy*1.07);
      node.matrix=compose(at,[s.scale/sy,0,0,-1/sy,0,0]);items.push(node);
    }
    function move(x,y){line=compose(line,translate(x,y));offset=0}
    for(const [op,values] of ops){
      const v=values||[],a=v[0],b=v[1];
      switch(op){
        case 2:s.width=a;break;
        case 3:s.cap=a===1?"round":"butt";break;
        case 6:s.dash=a?.length?a.join(" "):null;break;
        case 9:for(const [key,val] of a||[]){
          if(["ca","CA"].includes(key))s[key]=val;
          if(key==="LW")s.width=val;
          if(key==="SMask"&&val)warn("A PDF mask may look different.");
        }break;
        case 10:case 76:stack.push({...s});break;
        case 74:stack.push({...s});if(a)s.matrix=compose(s.matrix,a);break;
        case 11:case 75:case 77:s=stack.pop()||s;break;
        case 12:s.matrix=compose(s.matrix,v);break;
        case 29:case 30:clipNext=true;break;
        case 31:line=identity;offset=0;break;
        case 33:s.char=a;break;
        case 34:s.space=a;break;
        case 35:s.scale=a/100;break;
        case 36:s.leading=a;break;
        case 37:s.font=a;s.size=b;break;
        case 38:s.mode=a;break;
        case 39:s.rise=a;break;
        case 40:case 41:if(op===41)s.leading=-b;move(a,b);break;
        case 42:line=Array.from(typeof a==="number"?v:a);offset=0;break;
        case 43:move(0,-s.leading);break;
        case 44:case 45:text(a);break;
        case 46:move(0,-s.leading);text(a);break;
        case 47:s.space=a;s.char=b;move(0,-s.leading);text(v[2]);break;
        case 52:case 55:if(a==="Shading")s[op===52?"stroke":"fill"]=b;else warn("A patterned fill may change.");break;
        case 58:s.stroke=a;break;
        case 59:s.fill=a;break;
        case 62:{
          const shape=s.clip||{tag:"rect",attrs:{x:0,y:0,width,height},matrix:initial};
          items.push({...shape,attrs:{...shape.attrs,fill:gradient(a,shape.bounds),"fill-opacity":s.ca}});
          break;
        }
        case 85:case 86:{
          const img=op===85?assets.get(a):a,href=picture(img);
          if(!href){warn("An image did not decode.");break}
          items.push({tag:"image",matrix:compose(s.matrix,[1,0,0,-1,0,1]),attrs:{width:1,height:1,href,opacity:s.ca}});
          break;
        }
        case 91:{
          const d=pathData(b?.[0]||[]),bounds=v[2];
          if(!d){clipNext=false;break}
          const path={tag:"path",matrix:s.matrix,attrs:{d},bounds};
          if(clipNext){s.clip=path;clipNext=false}
          if(a===28)break;
          const fill=a>=22&&a<=27?ink(s.fill,bounds):"none";
          const stroke=a===20||a===21||(a>=24&&a<=27)?ink(s.stroke,bounds):"none";
          items.push({...path,attrs:{d,fill,stroke,"fill-opacity":s.ca,"stroke-opacity":s.CA,
            "stroke-width":s.width||.25,"stroke-dasharray":s.dash,"stroke-linecap":s.cap}});
          break;
        }
        case 83:case 84:case 87:case 88:case 89:case 90:warn("Some repeated or masked PDF images were skipped.");break;
      }
    }
    warn("PDF reconstruction is approximate. Check fonts, clipping, blends and images.");
    if(!items.some(n=>n.tag==="text"))warn("No live text detected. Scans and outlined lettering cannot become text automatically.");
    return p;
  }
  return {readPage};
})();
