if(!Uint8Array.prototype.toHex)Object.defineProperty(Uint8Array.prototype,"toHex",{value(){return Array.from(this,b=>b.toString(16).padStart(2,"0")).join("")}});
Math.sumPrecise??=(v=>[...v].reduce((a,b)=>a+b,0));
// PDF.js uses the Map upsert methods on pages with shared fonts and shadings.
for (const proto of [Map.prototype, WeakMap.prototype]) {
  if (!proto.getOrInsertComputed) Object.defineProperty(proto,"getOrInsertComputed",{
    configurable:true,writable:true,value(key,make){
      if (this.has(key)) return this.get(key);
      const value=make(key);
      this.set(key,value);
      return value;
    }
  });
  if (!proto.getOrInsert) Object.defineProperty(proto,"getOrInsert",{
    configurable:true,writable:true,value(key,value){
      if (this.has(key)) return this.get(key);
      this.set(key,value);
      return value;
    }
  });
}
