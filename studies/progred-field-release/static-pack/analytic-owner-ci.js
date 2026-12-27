const FIELD_KEYS=['session','generation','serial','graph','backend','sizeBits','material','requestedResolution','resolution','scaleBits','rgb'];
const sameField=(a,b)=>FIELD_KEYS.every(k=>a?.[k]===b?.[k]);
const msg=e=>String(e?.message||e).slice(0,512);
async function digest(bytes){
  return Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',bytes)),x=>x.toString(16).padStart(2,'0')).join('');
}
async function asset(d,limit){
  return ProgredChunks.verifiedBytes(base,d,limit,AbortSignal.timeout(5000));
}
function receive(w,ms,send){
  return new Promise((resolve,reject)=>{
    const done=()=>{clearTimeout(timer);w.removeEventListener('message',got);w.removeEventListener('error',failed)};
    const got=({data})=>{done();resolve(data)};
    const failed=e=>{done();reject(Error(e.message||'Fidget worker error'))};
    const timer=setTimeout(()=>{done();reject(Error('Fidget worker timeout'))},ms);
    w.addEventListener('message',got);w.addEventListener('error',failed);
    try{send()}catch(e){done();reject(e)}
  });
}
class FieldOwner{
  constructor(){
    this.session=null;this.generation=null;this.active=null;this.latest=null;
    this.worker=null;this.workerBackend=null;this.workerSession=null;this.disabled=false;this.bootMs=0;
    this.testBaseSize=null;this.testHeld=null;
  }
  current(q){return q.session===this.session&&q.generation===this.generation}
  frame(f){
    if(!f)return;
    if(this.session!==f.session){if(this.active)throw Error('Analytic session changed while active');this.worker?.terminate();this.worker=null;this.workerBackend=null;this.workerSession=null;this.session=f.session;this.disabled=false;this.testBaseSize=null}
    this.generation=f.generation;
    if(this.testHeld&&!this.current(this.testHeld.q))this.testHeld.release();
    if(this.latest&&!this.current(this.latest))this.latest=null;
    if(!f.enabled){this.latest=null;return;}
    if(f.request){
      const q=f.request;
      if(!this.current(q)||q.backend!==f.backend)return;
      this.latest=q;this.pump();
    }
  }
  async boot(q){
    if(this.worker&&this.workerBackend===q.backend&&this.workerSession===q.session)return this.worker;
    if(this.worker){this.worker.terminate();this.worker=null}
    if(this.disabled)throw Error('Analytic backend disabled after host/asset failure');
    const start=performance.now(),p=runtime.fieldAssets;
    let source,initMessage,transfer=[];
    if(q.backend==='exact-f64'){
      source=await asset(p.exact,1000000);
      initMessage={op:'init'};
    }else if(q.backend==='fidget'){
      let glue,wasm;
      [source,glue,wasm]=await Promise.all([
        asset(p.worker,1000000),
        asset(p.glue,2000000),
        asset(p.wasm,16000000)
      ]);
      initMessage={op:'init',glue:glue.buffer,wasm:wasm.buffer};
      transfer=[glue.buffer,wasm.buffer];
    }else throw Error('Unknown selected analytic backend');
    const blob=URL.createObjectURL(new Blob([source],{type:'text/javascript'}));
    const w=new Worker(blob,{type:'module'});
    try{
      const r=await receive(w,5000,()=>w.postMessage(initMessage,transfer));
      if(r.op!=='ready'||(q.backend==='exact-f64'&&r.backend!=='exact-f64'))throw Error(r.error||'Analytic worker init failed');
      this.worker=w;this.workerBackend=q.backend;this.workerSession=q.session;this.bootMs=performance.now()-start;
      return w;
    }catch(e){w.terminate();throw e}
    finally{URL.revokeObjectURL(blob)}
  }
  ingest(q,ok,rgba,error){
    const meta=Module.stringToNewUTF8(JSON.stringify({...q,ok,error:msg(error||'')}));
    const n=rgba?.byteLength||0,ptr=n?Module._malloc(n):0;
    try{
      if(n){
        if(!ptr)throw Error('Fidget transfer allocation failed');
        const heap=Module.HEAPU8||self.HEAPU8;
        if(!(heap instanceof Uint8Array))throw Error('Wasm heap byte view unavailable');
        heap.set(rgba,ptr);
      }
      check(Module._progred_fidget_ingest(meta,ptr,n),'analytic binary reply');
    }finally{if(ptr)Module._free(ptr);Module._free(meta)}
  }
  holdExactResult(q){
    // Test-only positive handshake: actual validated result is now held on
    // owner, released by real generation advance or bounded timeout.
    return new Promise(resolve=>{
      let timer;
      const release=()=>{clearTimeout(timer);if(this.testHeld?.q===q)this.testHeld=null;resolve()};
      this.testHeld={q,release};
      timer=setTimeout(release,5000);
      post('fieldReady',{event:{session:q.session,generation:q.generation,serial:q.serial,backend:q.backend,sizeBits:q.sizeBits,held:true}});
    });
  }
  async pump(){
    if(this.active||!this.latest)return;
    const q=this.latest;this.latest=null;this.active=q;const start=performance.now();
    try{
      if(!this.current(q))return;
      const w=await this.boot(q);
      if(!this.current(q))return;
      const r=await receive(w,5000,()=>w.postMessage({op:'render',request:q,verify:q.backend==='fidget'&&runtime.ciHarness,delay:0}));
      if(!this.current(q)){post('fieldReady',{event:{session:q.session,generation:q.generation,serial:q.serial,backend:q.backend,stale:true}});return}
      // A correctly correlated request-local numerical/validation rejection
      // is not a broken runtime: allow the next edited field to try again.
      if(r.op==='result'&&sameField(q,r.request)&&r.ok===false&&r.fallback===true){
        if(r.fatal){this.worker?.terminate();this.worker=null}
        this.ingest(q,false,null,r.error||'Fidget request rejected');
        post('fieldReady',{event:{session:q.session,generation:q.generation,serial:q.serial,backend:q.backend,ok:false,error:msg(r.error)}});
        return;
      }
      if(r.op!=='result'||!sameField(q,r.request)||!r.ok||
         !(r.rgba instanceof Uint8Array)||r.rgba.byteLength!==q.resolution*q.resolution*4||
         (q.backend==='fidget'&&runtime.ciHarness&&r.audit!==true))throw Error(r.error||'Fidget invalid/mismatched result');
      if(q.backend==='exact-f64'&&fieldAudit==='stale'&&this.testBaseSize!==null&&q.sizeBits!==this.testBaseSize)
        await this.holdExactResult(q);
      const hash=await digest(r.rgba),graphHash=await digest(new TextEncoder().encode(q.graph));
      if(!this.current(q)){post('fieldReady',{event:{session:q.session,generation:q.generation,serial:q.serial,backend:q.backend,stale:true}});return}
      const t=performance.now();this.ingest(q,true,r.rgba,'');
      if(q.backend==='exact-f64'&&this.testBaseSize===null)this.testBaseSize=q.sizeBits;
      post('fieldReady',{event:{session:q.session,generation:q.generation,serial:q.serial,
        ok:true,resolution:q.resolution,requestedResolution:q.requestedResolution,backend:q.backend,sizeBits:q.sizeBits,material:q.material,hash,graphHash,scaleBits:q.scaleBits,rgb:q.rgb,cacheHit:r.cacheHit,audit:r.audit,
        renderMs:r.renderMs,auditMs:r.auditMs,bootMs:this.bootMs,ingestMs:performance.now()-t,
        effectMs:performance.now()-start,memory:r.memory,metrics:r.metrics??null}});
    }catch(e){
      console.error('Analytic worker/ingress failure',msg(e),String(e?.stack||'').slice(0,2000));
      this.worker?.terminate();this.worker=null;if(this.current(q))this.disabled=true;
      if(this.current(q)){
        try{this.ingest(q,false,null,msg(e))}
        catch(f){console.error('Fidget fallback ingress failed',msg(f))}
        post('fieldReady',{event:{session:q.session,generation:q.generation,serial:q.serial,backend:q.backend,ok:false,error:msg(e)}});
      }else post('fieldReady',{event:{session:q.session,generation:q.generation,serial:q.serial,backend:q.backend,stale:true,error:msg(e)}});
    }finally{this.active=null;this.pump()}
  }
}
const fieldOwner=new FieldOwner();
