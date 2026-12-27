// Raw CI only: exact column CAM-preview request transport. No analytic or
// ideal replacement, no export hook, no URL option in a production pack.
const columnsEnabled=qp.get('columnBackend')==='exact-f64';
const columnHold=qp.get('columnDelay')==='1';
const columnFault=qp.get('columnFault')||'';
const COLUMN_KEYS=['kind','policy','session','generation','serial','graph','extentBits','face','steps','count','byteCount'];
const columnSame=(a,b)=>COLUMN_KEYS.every(k=>a?.[k]===b?.[k]);
const columnMsg=e=>String(e?.message||e).slice(0,512);
const columnEq=(a,b)=>a instanceof Uint8Array&&b instanceof Uint8Array&&a.length===b.length&&a.every((v,i)=>v===b[i]);
async function columnHash(bytes){return Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',bytes)),x=>x.toString(16).padStart(2,'0')).join('')}
function columnBound(q){
 if(!q||q.kind!=='columns-f64-v1'||q.policy!=='CAD.traceChecked-v1'||!Number.isSafeInteger(q.face)||q.face<0||q.face>5||
    ![24,96].includes(q.steps)||!Number.isSafeInteger(q.count)||q.count<=0||q.count>161*161||
    q.byteCount!==q.count*24||q.byteCount>622104||typeof q.graph!=='string'||new TextEncoder().encode(q.graph).length>65536)
   throw Error('Invalid bounded column request');
 for(const k of ['session','generation','serial','extentBits'])if(typeof q[k]!=='string'||!/^(0|[1-9][0-9]{0,39})$/.test(q[k]))throw Error('Invalid column decimal field');
}
async function columnAsset(){
 const d=COLUMN_ASSET,path='/browser-spike/column-assets/column-worker.mjs';
 if(!d||d.path!==path||!Number.isSafeInteger(d.bytes)||d.bytes<=0||d.bytes>1000000||!/^[0-9a-f]{64}$/.test(d.sha256))throw Error('Invalid column worker descriptor');
 const url=new URL(path,location.href);if(url.origin!==location.origin)throw Error('Column asset origin mismatch');
 const r=await fetch(url,{credentials:'same-origin',redirect:'error',signal:AbortSignal.timeout(5000)});
 if(!r.ok||!r.body)throw Error('Column asset HTTP '+r.status);
 const result=new Uint8Array(d.bytes),reader=r.body.getReader();let n=0;
 try{for(;;){const {done,value}=await reader.read();if(done)break;if(n+value.byteLength>result.length)throw Error('Oversize column worker');result.set(value,n);n+=value.byteLength}}
 finally{await reader.cancel().catch(()=>{})}
 if(n!==result.length||await columnHash(result)!==d.sha256)throw Error('Column asset SHA-256 mismatch');
 return result;
}
function columnReceive(w,ms,send){
 return new Promise((resolve,reject)=>{
  const cleanup=()=>{clearTimeout(timer);w.removeEventListener('message',got);w.removeEventListener('error',fail)};
  const got=({data})=>{cleanup();resolve(data)},fail=e=>{cleanup();reject(Error(e.message||'Column worker error'))};
  const timer=setTimeout(()=>{cleanup();reject(Error('Column worker timeout'))},ms);
  w.addEventListener('message',got);w.addEventListener('error',fail);
  try{send()}catch(e){cleanup();reject(e)}
 });
}
class ColumnOwner{
 constructor(){
  this.session=null;this.generation=null;this.latest=null;this.active=null;
  this.worker=null;this.workerSession=null;this.disabled=false;this.bootMs=0;
  this.testBaseExtent=null;this.testHeld=null;this.faultUsed=false;
 }
 current(q){return q.session===this.session&&q.generation===this.generation}
 event(q,data){post('columnsReady',{event:{kind:q.kind,session:q.session,generation:q.generation,serial:q.serial,
   extentBits:q.extentBits,face:q.face,steps:q.steps,count:q.count,byteCount:q.byteCount,...data}})}
 frame(f){
  if(!f)return;
  if(this.session!==f.session){this.session=f.session;this.disabled=false;this.testBaseExtent=null;this.faultUsed=false}
  this.generation=f.generation;
  if(this.active&&!this.current(this.active.q))Atomics.store(this.active.flag,0,1);
  if(this.testHeld&&!this.current(this.testHeld.q))this.testHeld.release();
  if(this.latest&&!this.current(this.latest))this.latest=null;
  if(!f.enabled){this.latest=null;return}
  if(f.request&&this.current(f.request)){this.latest=f.request;this.pump()}
 }
 async boot(q){
  if(this.worker&&this.workerSession===q.session)return this.worker;
  if(this.worker){this.worker.terminate();this.worker=null}
  if(this.disabled)throw Error('Column backend disabled after host/asset failure');
  if(!crossOriginIsolated||typeof SharedArrayBuffer!=='function')throw Error('Column worker isolation unavailable');
  const start=performance.now(),source=await columnAsset(),url=URL.createObjectURL(new Blob([source],{type:'text/javascript'}));let w;
  try{
   w=new Worker(url,{type:'module'});
   const r=await columnReceive(w,5000,()=>w.postMessage({op:'init'}));
   if(r.op!=='ready'||r.kind!=='columns-f64-v1')throw Error(r.error||'Column worker init failed');
   this.worker=w;this.workerSession=q.session;this.bootMs=performance.now()-start;return w;
  }catch(e){w?.terminate();throw e}
  finally{URL.revokeObjectURL(url)}
 }
 copy(q){
  columnBound(q);
  const n=q.byteCount;let ptr=0,ticket=0;
  try{
   ptr=Module._malloc(n)>>>0;
   ticket=Module.stringToNewUTF8(JSON.stringify({session:q.session,generation:q.generation,serial:q.serial}))>>>0;
   if(!ticket||!ptr)throw Error('Column origin copy allocation failed');
   check(Module._progred_columns_copy_origins(ticket,ptr,n),'column origin copy');
   const heap=Module.HEAPU8||self.HEAPU8;
   if(!(heap instanceof Uint8Array)||ptr+n>heap.length)throw Error('Invalid column origin heap view');
   const bytes=heap.slice(ptr,ptr+n);
   if(!(bytes.buffer instanceof ArrayBuffer))throw Error('Column copy not in transferable private memory');
   return bytes;
  }finally{if(ticket)Module._free(ticket);if(ptr)Module._free(ptr)}
 }
 ingest(q,ok,origins,brackets,error){
  const on=origins?.byteLength||0,bn=brackets?.byteLength||0;let meta=0,optr=0,bptr=0;
  try{
   if(on>622104||bn!==on||on%24||ok&&(on!==q.byteCount||!(origins instanceof Uint8Array)||!(brackets instanceof Uint8Array)))
    throw Error('Invalid column reply lengths');
   meta=Module.stringToNewUTF8(JSON.stringify({...q,ok,error:columnMsg(error||'')}))>>>0;
   optr=on?(Module._malloc(on)>>>0):0;bptr=bn?(Module._malloc(bn)>>>0):0;
   if(!meta||(on&&!optr)||(bn&&!bptr))throw Error('Column reply allocation failed');
   if(on){
    const heap=Module.HEAPU8||self.HEAPU8;
    if(!(heap instanceof Uint8Array)||optr+on>heap.length||bptr+bn>heap.length)throw Error('Invalid column reply heap view');
    heap.set(origins,optr);heap.set(brackets,bptr);
   }
   check(Module._progred_columns_ingest(meta,optr,on,bptr,bn),'column binary reply');
  }finally{if(optr)Module._free(optr);if(bptr)Module._free(bptr);if(meta)Module._free(meta)}
 }
 hold(q,originHash){
  // CI only: hold a real completed changed-extent result, release on
  // actual structured generation change (or bounded timeout).
  return new Promise(resolve=>{
   let timer;const release=()=>{clearTimeout(timer);if(this.testHeld?.q===q)this.testHeld=null;resolve()};
   this.testHeld={q,release};timer=setTimeout(release,5000);
   this.event(q,{held:true,originHash});
  });
 }
 async pump(){
  if(this.active||!this.latest)return;
  const q=this.latest;this.latest=null;
  let flag=null,originHash=null;const start=performance.now();
  try{
   if(!this.current(q))return;
   columnBound(q);
   flag=new Int32Array(new SharedArrayBuffer(4));this.active={q,flag};
   const w=await this.boot(q);
   if(!this.current(q)||Atomics.load(flag,0))return;
   let t=performance.now();const original=this.copy(q),tx=original.slice(),copyMs=performance.now()-t;
   originHash=await columnHash(original);
   if(!this.current(q)||Atomics.load(flag,0)){this.event(q,{stale:true,originHash});return}
   const r=await columnReceive(w,10000,()=>w.postMessage({op:'columns',request:q,origins:tx,cancel:flag.buffer},[tx.buffer]));
   if(!this.current(q)||Atomics.load(flag,0)){this.event(q,{stale:true,originHash,cancelled:r.cancelled===true});return}
   if(r.op!=='result'||!columnSame(q,r.request))throw Error('Mismatched column response');
   if(r.ok===false&&r.fallback===true){
    if(r.fatal){this.worker?.terminate();this.worker=null}
    this.ingest(q,false,null,null,r.error||'Column worker rejected request');
    this.event(q,{ok:false,error:columnMsg(r.error),originHash});return;
   }
   // Negative CI-only fault injection, not production and not a simulated field.
   let fault=null;
   if(!this.faultUsed&&columnFault==='echo'&&r.origins instanceof Uint8Array){
    this.faultUsed=true;fault='echo';r.origins[0]^=1;
   }
   if(!r.ok||!columnEq(r.origins,original)||!(r.brackets instanceof Uint8Array)||r.brackets.byteLength!==q.byteCount)
    throw Error('Column exact origin echo/bracket length mismatch');
   if(!this.faultUsed&&columnFault==='bracket'){
    this.faultUsed=true;fault='bracket';r.brackets[0]=255; // invalid tag, must fail typed Lean decoder
   }
   if(columnHold&&this.testBaseExtent!==null&&q.extentBits!==this.testBaseExtent)await this.hold(q,originHash);
   const bracketHash=await columnHash(r.brackets),graphHash=await columnHash(new TextEncoder().encode(q.graph));
   if(!this.current(q)||Atomics.load(flag,0)){this.event(q,{stale:true,originHash});return}
   t=performance.now();this.ingest(q,true,r.origins,r.brackets,'');
   if(this.testBaseExtent===null)this.testBaseExtent=q.extentBits;
   this.event(q,{ok:true,originHash,bracketHash,graphHash,echoExact:true,fault,
    copyMs,bootMs:this.bootMs,ingestMs:performance.now()-t,effectMs:performance.now()-start,metrics:r.metrics});
  }catch(e){
   this.worker?.terminate();this.worker=null;
   if(this.current(q)&&!(flag&&Atomics.load(flag,0))){
    this.disabled=true;
    try{this.ingest(q,false,null,null,columnMsg(e))}
    catch(f){console.error('Column fallback ingress failed',columnMsg(f))}
    this.event(q,{ok:false,error:columnMsg(e),originHash});
   }else this.event(q,{stale:true,error:columnMsg(e),originHash});
  }finally{this.active=null;this.pump()}
 }
}
const columnOwner=new ColumnOwner();
