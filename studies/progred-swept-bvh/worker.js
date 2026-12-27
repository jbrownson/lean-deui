'use strict';
importScripts('sweep-core.js');
const S=globalThis.ProgredSweepStudy,cache=new S.RowCache();
self.onmessage=({data:q})=>{
 try{
  if(q.op==='self-test'){self.postMessage({id:q.id,ok:true,selfTest:S.selfTest()});return}
  if(q.op!=='render')throw Error('unknown operation');
  const start=performance.now(),bin=new Uint8Array(q.wasm),sweeps=new Uint8Array(q.sweeps);
  if(!WebAssembly.validate(bin))throw Error('base Wasm validation');
  let t=performance.now();const module=new WebAssembly.Module(bin);
  if(WebAssembly.Module.imports(module).length)throw Error('unexpected base imports');
  const base=new WebAssembly.Instance(module,{}).exports.field,compileMs=performance.now()-t;
  t=performance.now();const scene=S.build(sweeps,q.rowCounts,base,cache),setupMs=performance.now()-t;
  const setup={compileMs,setupMs,rows:scene.hits+scene.misses,rowHits:scene.hits,rowMisses:scene.misses,
   cacheEntries:scene.cacheEntries,cacheRawBytes:scene.cacheRawBytes,segments:scene.segments};
  const frames=[],transfers=[];
  for(const res of q.resolutions){
   const cam=S.camera(S.f64(q.sizeBits),res),ms=[];let frame;
   for(let n=0;n<q.repeats;n++){
    scene.reset();t=performance.now();frame=S.raster(cam,scene.treeInside,scene.treeValue,q.color);ms.push(performance.now()-t);
   }
   frames.push({resolution:res,allMs:ms,stats:scene.statistics(),hits:frame.hits,rgba:frame.rgba.buffer});
   transfers.push(frame.rgba.buffer);
  }
  self.postMessage({id:q.id,ok:true,setup,frames,totalWorkerMs:performance.now()-start},transfers);
 }catch(e){self.postMessage({id:q.id,ok:false,error:String(e?.stack||e)})}
};
