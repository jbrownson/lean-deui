// Dedicated exact column worker. Append to the verified adapted FIELD1
// emitter; no renderer, arbitrary JS evaluator, or CAD/CAM strategy here.
const COLUMN_KIND='columns-f64-v1',COLUMN_POLICY='CAD.traceChecked-v1',COLUMN_MAX=622104,COLUMN_CHUNK=512;
const columnCheck=(ok,m)=>{if(!ok)throw Error(m)};
const columnDecimal=(s,d)=>typeof s==='string'&&s.length<=d&&/^(0|[1-9][0-9]*)$/.test(s);
function columnU64(s){columnCheck(columnDecimal(s,20),'Invalid exact extent bits');const b=BigInt(s);columnCheck(b<=0xffffffffffffffffn,'Extent bit overflow');return b}
class ColumnCancelled extends Error{}
let columnReady=false,columnActive=false,columnModules=[];
function columnValidate(q,origins,cancel){
 columnCheck(q&&q.kind===COLUMN_KIND&&q.policy===COLUMN_POLICY,'Invalid column kind/policy');
 for(const k of ['session','generation','serial'])columnCheck(columnDecimal(q[k],40),'Invalid column ticket');
 columnCheck(typeof q.graph==='string'&&new TextEncoder().encode(q.graph).length<=65536&&q.graph.startsWith('FIELD1\n'),'Invalid bounded FIELD1');
 columnCheck(Number.isSafeInteger(q.face)&&q.face>=0&&q.face<=5&&[24,96].includes(q.steps),'Invalid column policy');
 const extent=f64(columnU64(q.extentBits));
 columnCheck(Number.isFinite(extent)&&extent>0&&extent<=1000000,'Invalid column extent');
 columnCheck(Number.isSafeInteger(q.count)&&q.count>0&&q.count<=161*161,'Invalid column count');
 columnCheck(origins instanceof Uint8Array&&origins.byteLength===q.count*24&&origins.byteLength===q.byteCount&&origins.byteLength<=COLUMN_MAX,'Invalid column origin byte count');
 columnCheck(cancel instanceof SharedArrayBuffer&&cancel.byteLength===4,'Missing isolated cancellation token');
 const dv=new DataView(origins.buffer,origins.byteOffset,origins.byteLength);
 for(let i=0;i<origins.byteLength;i+=8)columnCheck(Number.isFinite(dv.getFloat64(i,true)),'Nonfinite column origin');
 return {extent,flag:new Int32Array(cancel)};
}
function columnLive(flag){if(Atomics.load(flag,0)!==0)throw new ColumnCancelled('Superseded column batch')}
function columnKernel(q){
 const i=columnModules.findIndex(x=>x.graph===q.graph&&x.face===q.face&&x.steps===q.steps&&x.policy===q.policy);
 if(i>=0){const [entry]=columnModules.splice(i,1);columnModules.unshift(entry);return {entry,hit:true}}
 const wasm=emitColumnWasm(q.graph,q.face,q.steps);
 columnCheck(WebAssembly.validate(wasm),'Invalid generated column module');
 const mod=new WebAssembly.Module(wasm);
 columnCheck(WebAssembly.Module.imports(mod).length===0,'Unexpected column module imports');
 // Evict before allocating larger instance memory to bound retained cache.
 while(columnModules.length>=2)columnModules.pop();
 const inst=new WebAssembly.Instance(mod,{});
 columnCheck(typeof inst.exports.trace_batch==='function'&&inst.exports.memory.buffer.byteLength===PAGES*65536,'Invalid generated trace exports');
 const entry={graph:q.graph,face:q.face,steps:q.steps,policy:q.policy,inst};
 columnModules.unshift(entry);return {entry,hit:false};
}
function columnTrace(entry,q,origins,extent,flag){
 const out=new Uint8Array(origins.byteLength),mem=new Uint8Array(entry.inst.exports.memory.buffer);
 let chunks=0;
 for(let i=0;i<q.count;i+=COLUMN_CHUNK){
  columnLive(flag);
  const n=Math.min(COLUMN_CHUNK,q.count-i),sz=n*24;
  columnCheck(2*sz<=mem.byteLength,'Column kernel memory bound');
  mem.set(origins.subarray(i*24,i*24+sz),0);
  const status=entry.inst.exports.trace_batch(0,sz,n,extent);
  if(status!==0)throw new Fallback('Nonfinite final field value: discard entire column batch');
  columnLive(flag);
  out.set(mem.subarray(sz,2*sz),i*24);chunks++;
 }
 columnLive(flag);return {out,chunks};
}
self.onmessage=({data:m})=>{
 const q=m.request;let owns=false;
 try{
  if(m.op==='init'){
   columnCheck(!columnReady&&crossOriginIsolated&&typeof SharedArrayBuffer==='function'&&typeof emitColumnWasm==='function','Isolated column worker unavailable');
   columnReady=true;self.postMessage({op:'ready',kind:COLUMN_KIND});return;
  }
  columnCheck(m.op==='columns'&&columnReady&&!columnActive,'Unknown or busy column operation');
  columnActive=true;owns=true;
  const start=performance.now(),origins=m.origins,{extent,flag}=columnValidate(q,origins,m.cancel);
  columnLive(flag);
  let t=performance.now();const {entry,hit}=columnKernel(q),compileMs=performance.now()-t;
  columnLive(flag);t=performance.now();
  const {out:brackets,chunks}=columnTrace(entry,q,origins,extent,flag),traceMs=performance.now()-t;
  columnLive(flag);
  columnCheck(brackets.byteLength===origins.byteLength,'Malformed column output');
  const metrics={compileMs,traceMs,totalWorkerMs:performance.now()-start,chunks,moduleHit:hit,moduleCount:columnModules.length,
    memoryBytes:columnModules.reduce((n,x)=>n+x.inst.exports.memory.buffer.byteLength,0)};
  // Echo the exact original owned bytes alongside the full independent bracket result.
  self.postMessage({op:'result',request:q,ok:true,origins,brackets,metrics},[origins.buffer,brackets.buffer]);
 }catch(e){
  const fatal=e instanceof WebAssembly.RuntimeError;
  if(fatal)columnModules=[];
  self.postMessage({op:m.op==='init'?'init-error':'result',request:q,ok:false,
    cancelled:e instanceof ColumnCancelled,fallback:true,fatal,error:String(e?.message||e).slice(0,512)});
 }finally{if(owns)columnActive=false}
};
