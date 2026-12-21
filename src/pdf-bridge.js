// Local bridge appended to the bundled Mozilla PDF.js worker 6.4.299.
// Changes by SVGtoCanva: request decoded drawing operations, without a network transport.
async function exportPdfPages(data,deliver){
  const {port1,port2}=new MessageChannel();
  port1.start();port2.start();
  try {
    const docId="export";
    const id=WorkerMessageHandler.createDocumentHandler({
      docId,apiVersion:"6.4.299",data,disableAutoFetch:true,enableXfa:false,
      evaluatorOptions:{fontExtraProperties:true,isEvalSupported:false,ignoreErrors:true,maxImageSize:30000000,
        disableFontFace:false,useSystemFonts:true,isOffscreenCanvasSupported:false,isImageDecoderSupported:false,useWasm:false}
    },port1);
    const api=new MessageHandler(docId,id,port2),ready=Promise.withResolvers();
    api.on("DataLoaded",()=>{});api.on("StartRenderPage",()=>{});
    api.on("GetDoc",m=>ready.resolve(m.pdfInfo));
    api.on("DocException",e=>ready.reject(Error(e.message)));
    api.on("PasswordRequest",()=>{throw Error("This PDF needs a password.")});
    api.on("FetchBinaryData",()=>{throw Error("Additional fonts unavailable offline")});
    const shared=new Map(),objects=new Map(),fonts=Object.create(null);
    api.on("commonobj",([key,kind,value])=>{
      if(kind==="Font")fonts[key]=value?.extra?.name||"Arial";
      else if(kind==="Image"||kind==="Pattern")shared.set(key,value);
    });
    api.on("obj",([key,idx,kind,value])=>objects.set(key,value));
    api.on("CopyLocalImage",()=>null);
    api.send("Ready",null);
    const {numPages}=await ready.promise;
    deliver({type:"count",numPages});
    for(let i=0;i<numPages;i++){
      objects.clear();
      const page=await api.sendWithPromise("GetPage",{pageIndex:i});
      const params={pageId:i,pageIndex:i,pageProxyId:i+1,intent:1,cacheKey:"p"+i},ops=[];
      const stream=api.sendWithStream("GetOperatorList",params);
      for await(const part of stream){
        for(let j=0;j<part.fnArray.length;j++)ops.push([part.fnArray[j],part.argsArray[j]]);
      }
      const assets=new Map(objects);
      for(const [key,value] of shared)if(ops.some(([,args])=>args?.[0]===key||args?.[1]===key))assets.set(key,value);
      deliver({type:"page",index:i,page,ops,fonts,assets});
    }
  } finally {port1.close();port2.close()}
}
export {exportPdfPages};
