let renderer=null,wasmExports=null;
const eq=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
const f64Bits=s=>{
    if(typeof s!=="string"||!/^[0-9]{1,20}$/.test(s))throw Error("invalid f64 bits");
    const bits=BigInt(s);if(bits>0xffffffffffffffffn)throw Error("uint64 overflow");
    const v=new DataView(new ArrayBuffer(8));v.setBigUint64(0,bits,true);return v.getFloat64(0,true);
};
self.onmessage=async({data:m})=>{
  try{
    if(m.op==="init"){
      if(renderer)throw Error("duplicate Fidget init");
      const t=performance.now(),url=URL.createObjectURL(new Blob([m.glue],{type:"text/javascript"}));
      try{
        const mod=await import(url);
        wasmExports=await mod.default({module_or_path:m.wasm});
        renderer=new mod.BrowserPreview();
      }finally{URL.revokeObjectURL(url)}
      self.postMessage({op:"ready",initMs:performance.now()-t,memory:wasmExports.memory?.buffer.byteLength??null});
      return;
    }
    if(m.op!=="render"||!renderer)throw Error("Fidget not ready");
    const q=m.request,scale=f64Bits(q.scaleBits),start=performance.now();
    if(!Number.isSafeInteger(q.resolution)||q.resolution<8||q.resolution>1024||!Number.isFinite(scale)
       ||typeof q.graph!=="string"||q.graph.length>1_000_000)throw Error("invalid request");
    const rgba=renderer.render(q.graph,q.resolution,scale,q.rgb);
    const renderMs=performance.now()-start,cacheHit=renderer.cache_hit();
    if(!(rgba instanceof Uint8Array)||rgba.byteLength!==q.resolution*q.resolution*4)throw Error("wrong Fidget bytes");
    let auditMs=0,audit=null;
    if(m.verify===true){
      const t=performance.now();
      const ref=renderer.reference(q.graph,q.resolution,scale,q.rgb);
      audit=eq(rgba,ref);auditMs=performance.now()-t;
      if(!audit)throw Error("Fidget cached/uncached independent reference mismatch");
    }
    // Test-only deliberate delivery delay demonstrates stale-drop even when normal computation is fast.
    if(Number.isInteger(m.delay)&&m.delay>0&&m.delay<=2000)await new Promise(r=>setTimeout(r,m.delay));
    self.postMessage({op:"result",ok:true,request:q,rgba,renderMs,cacheHit,auditMs,audit,
      memory:wasmExports.memory?.buffer.byteLength??null},[rgba.buffer]);
  }catch(e){self.postMessage({op:m.op==="init"?"init-error":"result",ok:false,request:m.request,fallback:true,fatal:e instanceof WebAssembly.RuntimeError,error:String(e).slice(0,512)})}
};
