const fidgetEnabled=qp.get('fidget')==='1';
const fidgetVerify=qp.get('fidgetVerify')==='1';
const fidgetDelay=Math.max(0,Math.min(2000,Number(qp.get('fidgetDelay'))||0))|0;
const FIELD_KEYS=['session','generation','serial','graph','backend','sizeBits','material','requestedResolution','resolution','scaleBits','rgb'];
const sameField=(a,b)=>FIELD_KEYS.every(k=>a?.[k]===b?.[k]);
const msg=e=>String(e?.message||e).slice(0,512);
async function digest(bytes){
  return Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',bytes)),x=>x.toString(16).padStart(2,'0')).join('');
}
async function asset(d,path,limit){
  if(!d||d.path!==path||!Number.isSafeInteger(d.bytes)||d.bytes<=0||d.bytes>limit||
     !/^[0-9a-f]{64}$/.test(d.sha256))throw Error('Invalid Fidget asset descriptor');
  const url=new URL(path,location.href);
  if(url.origin!==location.origin)throw Error('Fidget asset origin mismatch');
  const r=await fetch(url,{credentials:'same-origin',redirect:'error',signal:AbortSignal.timeout(5000)});
  if(!r.ok||!r.body)throw Error('Fidget asset HTTP '+r.status);
  const bytes=new Uint8Array(d.bytes),reader=r.body.getReader();let n=0;
  try{for(;;){const {done,value}=await reader.read();if(done)break;
    if(n+value.byteLength>bytes.length)throw Error('Oversize Fidget asset');
    bytes.set(value,n);n+=value.byteLength;
  }}finally{await reader.cancel().catch(()=>{})}
  if(n!==bytes.length||await digest(bytes)!==d.sha256)throw Error('Fidget asset SHA-256 mismatch: '+path);
  return bytes;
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
    this.worker=null;this.disabled=false;this.bootMs=0;
  }
  current(q){return q.session===this.session&&q.generation===this.generation}
  frame(f){
    if(!f||!f.enabled)return;
    if(this.session!==f.session){this.session=f.session;this.disabled=false}
    this.generation=f.generation;
    if(this.latest&&!this.current(this.latest))this.latest=null;
    if(f.request){
      const q=f.request;
      if(!this.current(q))return;
      this.latest=q;this.pump();
    }
  }
  async boot(){
    if(this.worker)return this.worker;
    if(this.disabled)throw Error('Fidget disabled after host/asset failure');
    const start=performance.now(),p='/browser-spike/fidget-assets/';
    // Manifest is embedded in this generated owner; the static pack must
    // separately pin the owner and all three actual asset bytes.
    const [source,glue,wasm]=await Promise.all([
      asset(FIELD_ASSETS.worker,p+'fidget-worker.mjs',1000000),
      asset(FIELD_ASSETS.glue,p+'geometry_spike.js',2000000),
      asset(FIELD_ASSETS.wasm,p+'geometry_spike_bg.wasm',16000000)
    ]);
    const blob=URL.createObjectURL(new Blob([source],{type:'text/javascript'}));
    const w=new Worker(blob,{type:'module'});
    try{
      const r=await receive(w,5000,()=>w.postMessage({op:'init',glue:glue.buffer,wasm:wasm.buffer},[glue.buffer,wasm.buffer]));
      if(r.op!=='ready')throw Error(r.error||'Fidget worker init failed');
      this.worker=w;this.bootMs=performance.now()-start;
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
  async pump(){
    if(this.active||!this.latest)return;
    const q=this.latest;this.latest=null;this.active=q;const start=performance.now();
    try{
      if(!this.current(q))return;
      const w=await this.boot();
      if(!this.current(q))return;
      const r=await receive(w,5000,()=>w.postMessage({op:'render',request:q,verify:fidgetVerify,delay:fidgetDelay}));
      if(!this.current(q)){post('fieldReady',{event:{session:q.session,generation:q.generation,serial:q.serial,stale:true}});return}
      // A correctly correlated request-local numerical/validation rejection
      // is not a broken runtime: allow the next edited field to try again.
      if(r.op==='result'&&sameField(q,r.request)&&r.ok===false&&r.fallback===true){
        if(r.fatal){this.worker?.terminate();this.worker=null}
        this.ingest(q,false,null,r.error||'Fidget request rejected');
        post('fieldReady',{event:{session:q.session,generation:q.generation,serial:q.serial,ok:false,error:msg(r.error)}});
        return;
      }
      if(r.op!=='result'||!sameField(q,r.request)||!r.ok||
         !(r.rgba instanceof Uint8Array)||r.rgba.byteLength!==q.resolution*q.resolution*4||
         (fidgetVerify&&r.audit!==true))throw Error(r.error||'Fidget invalid/mismatched result');
      const hash=await digest(r.rgba),graphHash=await digest(new TextEncoder().encode(q.graph));
      if(!this.current(q)){post('fieldReady',{event:{session:q.session,generation:q.generation,serial:q.serial,stale:true}});return}
      const t=performance.now();this.ingest(q,true,r.rgba,'');
      post('fieldReady',{event:{session:q.session,generation:q.generation,serial:q.serial,
        ok:true,resolution:q.resolution,requestedResolution:q.requestedResolution,backend:q.backend,sizeBits:q.sizeBits,material:q.material,hash,graphHash,scaleBits:q.scaleBits,rgb:q.rgb,cacheHit:r.cacheHit,audit:r.audit,
        renderMs:r.renderMs,auditMs:r.auditMs,bootMs:this.bootMs,ingestMs:performance.now()-t,
        effectMs:performance.now()-start,memory:r.memory}});
    }catch(e){
      console.error('Analytic worker/ingress failure',msg(e),String(e?.stack||'').slice(0,2000));
      this.worker?.terminate();this.worker=null;this.disabled=true;
      if(this.current(q)){
        try{this.ingest(q,false,null,msg(e))}
        catch(f){console.error('Fidget fallback ingress failed',msg(f))}
        post('fieldReady',{event:{session:q.session,generation:q.generation,serial:q.serial,ok:false,error:msg(e)}});
      }else post('fieldReady',{event:{session:q.session,generation:q.generation,serial:q.serial,stale:true,error:msg(e)}});
    }finally{this.active=null;this.pump()}
  }
}
const fieldOwner=new FieldOwner();
