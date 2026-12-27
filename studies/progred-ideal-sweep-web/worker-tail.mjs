// Append to the exact pinned FIELD1 emitter and swept-BVH core. This
// adapter has no benchmark/self-test operation or arbitrary JS evaluator.
const SW=globalThis.ProgredSweepStudy;
let idealReady=false,idealActive=false,idealBase=null;
let idealRows=new SW.RowCache(1024,2*1024*1024);
const idealCheck=(v,msg)=>{if(!v)throw Error(msg)};
const idealHex=/^[0-9a-f]{64}$/;
const idealNatString=(s,maxDigits)=>typeof s==='string'&&s.length<=maxDigits&&/^(0|[1-9][0-9]*)$/.test(s);
function idealU64(s){
 idealCheck(idealNatString(s,20),'Invalid exact uint64 bits');
 const b=BigInt(s);idealCheck(b<=0xffffffffffffffffn,'Uint64 overflow');return b;
}
async function idealSha(bytes){return Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',bytes)),x=>x.toString(16).padStart(2,'0')).join('')}
function idealValidate(q,bytes,hash){
 idealCheck(q&&q.kind==='ideal-sweep-f64-v1'&&q.version==='SWEEP1','Invalid SWEEP1 kind/version');
 for(const k of ['session','generation','serial'])idealCheck(idealNatString(q[k],40),'Invalid SWEEP1 ticket');
 idealCheck(typeof q.graph==='string'&&new TextEncoder().encode(q.graph).length<=65536&&q.graph.startsWith('FIELD1\n'),'Invalid bounded FIELD1');
 idealCheck(typeof q.material==='string'&&new TextEncoder().encode(q.material).length<=1024,'Invalid material');
 const sb=idealU64(q.sizeBits),rb=idealU64(q.radiusBits),size=SW.f64(sb),radius=SW.f64(rb);
 idealCheck(Number.isFinite(size)&&size>0&&size<=250000&&Number.isFinite(radius)&&radius>0&&radius<=1000000,'Invalid ideal bounds');
 idealCheck(Number.isSafeInteger(q.resolution)&&q.resolution>=1&&q.resolution<=160,'Invalid ideal resolution');
 idealCheck(Array.isArray(q.colorBits)&&q.colorBits.length===3,'Invalid exact color');
 const color=q.colorBits.map(s=>SW.f64(idealU64(s)));
 idealCheck(color.every(x=>Number.isFinite(x)&&x>=0&&x<=1),'Invalid exact color channels');
 idealCheck(Array.isArray(q.rowCounts)&&q.rowCounts.length<=4096,'Invalid world row counts');
 let total=0;
 for(const n of q.rowCounts){idealCheck(Number.isSafeInteger(n)&&n>=0&&n<=100000,'Invalid world row count');total+=n;idealCheck(total<=100000,'SWEEP1 segment budget')}
 idealCheck(bytes instanceof Uint8Array&&bytes.byteLength===total*56&&bytes.byteLength===q.byteCount&&bytes.byteLength<=5600000,'Invalid exact SWEEP1 byte count');
 idealCheck(typeof hash==='string'&&idealHex.test(hash),'Invalid SWEEP1 payload hash');
 const dv=new DataView(bytes.buffer,bytes.byteOffset,bytes.byteLength);
 for(let off=48;off<bytes.length;off+=56)idealCheck(dv.getBigUint64(off,true)===rb,'World radius bits disagree with checked typed request');
 return {size,color,total};
}
self.onmessage=async({data:m})=>{
 const q=m.request,payloadSha256=m.payloadSha256;let owns=false;
 try{
  if(m.op==='init'){
   idealCheck(!idealReady&&typeof emitWasm==='function'&&typeof SW.build==='function','Invalid/duplicate SWEEP1 init');
   idealReady=true;self.postMessage({op:'ready',kind:'ideal-sweep-f64-v1'});return;
  }
  idealCheck(m.op==='render'&&idealReady&&!idealActive,'Unknown/busy SWEEP1 operation');
  idealActive=true;owns=true;const start=performance.now(),bytes=m.sweeps;
  const data=idealValidate(q,bytes,payloadSha256);
  const tHash=performance.now();
  idealCheck(await idealSha(bytes)===payloadSha256,'SWEEP1 transfer SHA-256 mismatch');
  const hashMs=performance.now()-tHash;
  let t=performance.now();
  const graphHit=idealBase?.graph===q.graph;
  if(!graphHit){
   const bin=emitWasm(q.graph);idealCheck(WebAssembly.validate(bin),'Invalid generated base module');
   const module=new WebAssembly.Module(bin);idealCheck(WebAssembly.Module.imports(module).length===0,'Unexpected base module imports');
   const instance=new WebAssembly.Instance(module,{});idealCheck(typeof instance.exports.field==='function','Missing exact base export');
   idealBase={graph:q.graph,field:instance.exports.field,memory:instance.exports.memory};
  }
  const compileMs=performance.now()-t;
  t=performance.now();const scene=SW.build(bytes,q.rowCounts,idealBase.field,idealRows),setupMs=performance.now()-t;
  const cam=SW.camera(data.size,q.resolution);scene.reset();t=performance.now();
  const frame=SW.raster(cam,scene.treeInside,scene.treeValue,data.color),renderMs=performance.now()-t;
  idealCheck(frame.rgba instanceof Uint8Array&&frame.rgba.byteLength===q.resolution*q.resolution*4,'Invalid exact SWEEP1 result length');
  const metrics={hashMs,compileMs,setupMs,renderMs,totalWorkerMs:performance.now()-start,
    graphHit,rowHits:scene.hits,rowMisses:scene.misses,cacheEntries:scene.cacheEntries,cacheRawBytes:scene.cacheRawBytes,
    segments:scene.segments,fieldMemory:idealBase.memory?.buffer.byteLength??null,stats:scene.statistics()};
  self.postMessage({op:'result',request:q,payloadSha256,ok:true,rgba:frame.rgba,metrics},[frame.rgba.buffer]);
 }catch(e){
  const fatal=e instanceof WebAssembly.RuntimeError;
  if(fatal){idealBase=null;idealRows=new SW.RowCache(1024,2*1024*1024)}
  self.postMessage({op:m.op==='init'?'init-error':'result',request:q,payloadSha256,ok:false,fallback:true,fatal,error:String(e?.message||e).slice(0,512)});
 }finally{if(owns)idealActive=false}
};
