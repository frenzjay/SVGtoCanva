// SVG path tokens to absolute DrawingML moves, lines, curves and closed contours.
globalThis.SVGPaths=(()=>{
  function arc(x,y,rx,ry,angle,large,sweep,X,Y,ops){
    rx=Math.abs(rx);ry=Math.abs(ry);
    if(x===X && y===Y)return;
    if(!rx||!ry){ops.push(["lnTo",X,Y]);return}
    const phi=angle*Math.PI/180,c=Math.cos(phi),s=Math.sin(phi);
    const u=c*(x-X)/2+s*(y-Y)/2,v=c*(y-Y)/2-s*(x-X)/2;
    const scale=Math.max(1,Math.hypot(u/rx,v/ry));
    rx*=scale;ry*=scale;
    const k=(large===sweep?-1:1)*Math.sqrt(Math.max(0,1/((u/rx)**2+(v/ry)**2)-1));
    const a=k*rx*v/ry,b=-k*ry*u/rx;
    const cx=(x+X)/2+c*a-s*b,cy=(y+Y)/2+s*a+c*b;
    const start=Math.atan2((v-b)/ry,(u-a)/rx);
    let delta=Math.atan2((-v-b)/ry,(-u-a)/rx)-start;
    if(sweep && delta<0)delta+=2*Math.PI;
    if(!sweep && delta>0)delta-=2*Math.PI;
    const segments=Math.max(1,Math.ceil(Math.abs(delta)/(Math.PI/2)));
    const step=delta/segments, h=4/3*Math.tan(step/4);
    function xy(t,f=0){
      const x=rx*(Math.cos(t)-f*Math.sin(t)),y=ry*(Math.sin(t)+f*Math.cos(t));
      return [cx+c*x-s*y,cy+s*x+c*y];
    }
    for(let i=0;i<segments;i++){
      const t=start+i*step;
      ops.push(["cubicBezTo",...xy(t,h),...xy(t+step,-h),...xy(t+step)]);
    }
  }
  function read(d) {
    const number=/[-+]?(?:\d+\.?\d*|\.\d+)(?:[Ee][-+]?\d+)?/y;
    const skip=/[\s,]*/y, ops=[];
    let x=0,y=0,mx=0,my=0,cmd="",last="",ctrlX=0,ctrlY=0,i=0;
    function spaces(){skip.lastIndex=i;skip.exec(d);i=skip.lastIndex}
    function take(flag=false){
      spaces();
      if(flag && /[01]/.test(d[i]))return +d[i++];
      number.lastIndex=i;
      const t=number.exec(d);
      if(!t || !Number.isFinite(+t[0]))throw Error("Invalid SVG path near character "+i);
      i=number.lastIndex;
      return +t[0];
    }
    while(i<d.length){
      spaces();if(i>=d.length)break;
      if(/[a-z]/i.test(d[i]))cmd=d[i++];
      const op=cmd.toUpperCase(),relative=cmd!==op;
      const X=()=>take()+(relative?x:0),Y=()=>take()+(relative?y:0);
      let nx=x,ny=y;
      if(op==="M"){
        nx=mx=X();ny=my=Y();ops.push(["moveTo",nx,ny]);cmd=relative?"l":"L";
      }else if(op==="Z"){
        ops.push(["close"]);nx=mx;ny=my;cmd="";
      }else if(op==="L"||op==="H"||op==="V"){
        if(op!=="V")nx=X();if(op!=="H")ny=Y();ops.push(["lnTo",nx,ny]);
      }else if(op==="Q"||op==="T"){
        ctrlX=op==="Q"?X():["Q","T"].includes(last)?2*x-ctrlX:x;
        ctrlY=op==="Q"?Y():["Q","T"].includes(last)?2*y-ctrlY:y;
        nx=X();ny=Y();ops.push(["quadBezTo",ctrlX,ctrlY,nx,ny]);
      }else if(op==="C"||op==="S"){
        const a=op==="C"?X():["C","S"].includes(last)?2*x-ctrlX:x;
        const b=op==="C"?Y():["C","S"].includes(last)?2*y-ctrlY:y;
        ctrlX=X();ctrlY=Y();nx=X();ny=Y();
        ops.push(["cubicBezTo",a,b,ctrlX,ctrlY,nx,ny]);
      }else if(op==="A"){
        const rx=take(),ry=take(),angle=take(),large=take(true),sweep=take(true);
        nx=X();ny=Y();arc(x,y,rx,ry,angle,large,sweep,nx,ny,ops);
      }else throw Error("Unrecognized SVG path near character "+i);
      x=nx;y=ny;last=op;
      if(ops.length>200000)throw Error("Simplify the longest path before exporting.");
    }
    if(!ops.length || ops[0][0]!=="moveTo")throw Error("Path has no start point.");
    return ops;
  }
  return {read};
})();
