// Raw CI host adapter for independent SWEEP1 typed request. The eventual
// static release must use its manifest capability and strip test hold/query.
const idealEnabled=qp.get('ideal')==='1';
const idealHold=qp.get('idealDelay')==='1';
const IDEAL_SCALARS=['kind','version','session','generation','serial','graph','sizeBits','radiusBits','material','resolution','byteCount'];
const idealArrayEq=(a,b)=>Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((v,i)=>v===b[i]);
const idealSame=(a,b)=>IDEAL_SCALARS.every(k=>a?.[k]===b?.[k])&&idealArrayEq(a?.colorBits,b?.colorBits)&&idealArrayEq(a?.rowCounts,b?.rowCounts);
const idealMsg=e=>String(e?.message||e).slice(0,512);
async function idealHash(bytes){return Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',bytes)),x=>x.toString(16).padStart(2,'0')).join('')}
function idealBound(q){
 if(!q||q.kind!=='ideal-sweep-f64-v1'||q.version!=='SWEEP1'||!Number.isSafeInteger(q.byteCount)||
    q.byteCount<0||q.byteCount>5600000||q.byteCount%56||!Number.isSafeInteger(q.resolution)||q.resolution<1||q.resolution>160||
    typeof q.graph!=='string'||new TextEncoder().encode(q.graph).length>65536||
    typeof q.material!=='string'||new TextEncoder().encode(q.material).length>1024||
    !Array.isArray(q.colorBits)||q.colorBits.length!==3||!Array.isArray(q.rowCounts)||q.rowCounts.length>4096)throw Error('Invalid bounded ideal request');
 let n=0;for(const k of q.rowCounts){if(!Number.isSafeInteger(k)||k<0||k>100000)throw Error('Invalid world row count');n+=k;if(n>100000)throw Error('SWEEP1 segment budget')}
 if(n*56!==q.byteCount)throw Error('SWEEP1 byte count mismatch');
 for(const k of ['session','generation','serial','sizeBits','radiusBits'])if(typeof q[k]!=='string'||!/^(0|[1-9][0-9]{0,39})$/.test(q[k]))throw Error('Invalid SWEEP1 decimal field');
}
async function idealAsset(){
 const d=IDEAL_ASSET,path='/browser-spike/ideal-assets/ideal-worker.mjs';
 if(!d||d.path!==path||!Number.isSafeInteger(d.bytes)||d.bytes<=0||d.bytes>1000000||!/^[0-9a-f]{64}$/.test(d.sha256))throw Error('Invalid ideal worker descriptor');
 const url=new URL(path,location.href);if(url.origin!==location.origin)throw Error('Ideal asset origin mismatch');
 const r=await fetch(url,{credentials:'same-origin',redirect:'error',signal:AbortSignal.timeout(5000)});
 if(!r.ok||!r.body)throw Error('Ideal asset HTTP '+r.status);
 const result=new Uint8Array(d.bytes),reader=r.body.getReader();let n=0;
 try{for(;;){const {done,value}=await reader.read();if(done)break;if(n+value.byteLength>result.length)throw Error('Oversize ideal worker');result.set(value,n);n+=value.byteLength}}
 finally{await reader.cancel().catch(()=>{})}
 if(n!==result.length||await idealHash(result)!==d.sha256)throw Error('Ideal asset SHA-256 mismatch');
 return result;
}
function idealReceive(w,ms,send){
 return new Promise((resolve,reject)=>{
  const cleanup=()=>{clearTimeout(timer);w.removeEventListener('message',got);w.removeEventListener('error',fail)};
  const got=({data})=>{cleanup();resolve(data)},fail=e=>{cleanup();reject(Error(e.message||'Ideal worker error'))};
  const timer=setTimeout(()=>{cleanup();reject(Error('Ideal worker timeout'))},ms);
  w.addEventListener('message',got);w.addEventListener('error',fail);
  try{send()}catch(e){cleanup();reject(e)}
 });
}
class IdealOwner{
 constructor(){
  this.session=null;this.generation=null;this.latest=null;this.active=null;
  this.worker=null;this.workerSession=null;this.disabled=false;this.bootMs=0;
  this.testBaseSize=null;this.testHeld=null;
 }
 current(q){return q.session===this.session&&q.generation===this.generation}
 event(q,data){post('idealReady',{event:{kind:q.kind,session:q.session,generation:q.generation,serial:q.serial,sizeBits:q.sizeBits,...data}})}
 frame(f){
  if(!f)return;
  if(this.session!==f.session){this.session=f.session;this.disabled=false;this.testBaseSize=null}
  this.generation=f.generation;
  if(this.testHeld&&!this.current(this.testHeld.q))this.testHeld.release();
  if(this.latest&&!this.current(this.latest))this.latest=null;
  if(!f.enabled){this.latest=null;return}
  if(f.request&&this.current(f.request)){this.latest=f.request;this.pump()}
 }
 async boot(q){
  if(this.worker&&this.workerSession===q.session)return this.worker;
  if(this.worker){this.worker.terminate();this.worker=null}
  if(this.disabled)throw Error('Ideal backend disabled after host/asset failure');
  const start=performance.now(),source=await idealAsset();
  const url=URL.createObjectURL(new Blob([source],{type:'text/javascript'}));let w;
  try{
   w=new Worker(url,{type:'module'});
   const r=await idealReceive(w,5000,()=>w.postMessage({op:'init'}));
   if(r.op!=='ready'||r.kind!=='ideal-sweep-f64-v1')throw Error(r.error||'Ideal worker init failed');
   this.worker=w;this.workerSession=q.session;this.bootMs=performance.now()-start;return w;
  }catch(e){w?.terminate();throw e}
  finally{URL.revokeObjectURL(url)}
 }
 copy(q){
  idealBound(q);
  const n=q.byteCount;let ptr=0,ticket=0;
  try{
   ptr=n?(Module._malloc(n)>>>0):0;
   ticket=Module.stringToNewUTF8(JSON.stringify({session:q.session,generation:q.generation,serial:q.serial}))>>>0;
   if(!ticket||(n&&!ptr))throw Error('SWEEP1 copy allocation failed');
   check(Module._progred_ideal_copy(ticket,ptr,n),'ideal binary copy');
   const heap=Module.HEAPU8||self.HEAPU8;
   if(!(heap instanceof Uint8Array)||ptr+n>heap.length)throw Error('Invalid SWEEP1 heap view');
   // Slice creates normal owned ArrayBuffer, not the shared pthread heap.
   const bytes=n?heap.slice(ptr,ptr+n):new Uint8Array(0);
   if(!(bytes.buffer instanceof ArrayBuffer))throw Error('SWEEP1 copy is not transferable private memory');
   return bytes;
  }finally{if(ticket)Module._free(ticket);if(ptr)Module._free(ptr)}
 }
 ingest(q,ok,rgba,error){
  const n=rgba?.byteLength||0;let meta=0,ptr=0;
  try{
   meta=Module.stringToNewUTF8(JSON.stringify({...q,ok,error:idealMsg(error||'')}))>>>0;
   ptr=n?(Module._malloc(n)>>>0):0;
   if(!meta||n>102400||(n&&!ptr))throw Error('Ideal reply allocation failed');
   if(n){
    const heap=Module.HEAPU8||self.HEAPU8;
    if(!(heap instanceof Uint8Array)||ptr+n>heap.length)throw Error('Invalid ideal reply heap view');
    heap.set(rgba,ptr);
   }
   check(Module._progred_ideal_ingest(meta,ptr,n),'ideal binary reply');
  }finally{if(ptr)Module._free(ptr);if(meta)Module._free(meta)}
 }
 hold(q,payloadSha256){
  // CI only: actual validated completed changed-size reply, released by
  // real generation change or bounded timeout. Not a production path.
  return new Promise(resolve=>{
   let timer;const release=()=>{clearTimeout(timer);if(this.testHeld?.q===q)this.testHeld=null;resolve()};
   this.testHeld={q,release};timer=setTimeout(release,5000);
   this.event(q,{held:true,payloadSha256});
  });
 }
 async pump(){
  if(this.active||!this.latest)return;
  const q=this.latest;this.latest=null;this.active=q;const start=performance.now();
  try{
   if(!this.current(q))return;
   idealBound(q);
   const w=await this.boot(q);
   if(!this.current(q))return;
   let t=performance.now();const bytes=this.copy(q),copyMs=performance.now()-t;
   t=performance.now();const payloadSha256=await idealHash(bytes),hashMs=performance.now()-t;
   if(!this.current(q)){this.event(q,{stale:true,payloadSha256});return}
   const r=await idealReceive(w,10000,()=>w.postMessage({op:'render',request:q,sweeps:bytes,payloadSha256},[bytes.buffer]));
   if(!this.current(q)){this.event(q,{stale:true,payloadSha256});return}
   if(r.op!=='result'||!idealSame(q,r.request)||r.payloadSha256!==payloadSha256)throw Error('Mismatched SWEEP1 result');
   if(r.ok===false&&r.fallback===true){
    if(r.fatal){this.worker?.terminate();this.worker=null}
    this.ingest(q,false,null,r.error||'Ideal request rejected');
    this.event(q,{ok:false,error:idealMsg(r.error),payloadSha256});return;
   }
   if(!r.ok||!(r.rgba instanceof Uint8Array)||r.rgba.byteLength!==q.resolution*q.resolution*4)throw Error('Invalid SWEEP1 RGBA');
   if(idealHold&&this.testBaseSize!==null&&q.sizeBits!==this.testBaseSize)await this.hold(q,payloadSha256);
   const hash=await idealHash(r.rgba),graphSha256=await idealHash(new TextEncoder().encode(q.graph));
   if(!this.current(q)){this.event(q,{stale:true,payloadSha256});return}
   t=performance.now();this.ingest(q,true,r.rgba,'');
   if(this.testBaseSize===null)this.testBaseSize=q.sizeBits;
   this.event(q,{ok:true,payloadSha256,hash,graphSha256,resolution:q.resolution,byteCount:q.byteCount,radiusBits:q.radiusBits,material:q.material,colorBits:q.colorBits,rowCounts:q.rowCounts,copyMs,hashMs,
    bootMs:this.bootMs,ingestMs:performance.now()-t,effectMs:performance.now()-start,metrics:r.metrics});
  }catch(e){
   this.worker?.terminate();this.worker=null;
   if(this.current(q)){
    this.disabled=true;
    try{this.ingest(q,false,null,idealMsg(e))}
    catch(f){console.error('Ideal fallback ingress failed',idealMsg(f))}
    this.event(q,{ok:false,error:idealMsg(e)});
   }else this.event(q,{stale:true,error:idealMsg(e)});
  }finally{this.active=null;this.pump()}
 }
}
const idealOwner=new IdealOwner();
