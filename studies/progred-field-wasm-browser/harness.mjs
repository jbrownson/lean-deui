const FIELDS=['session','generation','serial','graph','backend','sizeBits','material',
 'requestedResolution','resolution','scaleBits','rgb'];
const same=(a,b)=>FIELDS.every(k=>a?.[k]===b?.[k]);
const requireOK=(ok,msg)=>{if(!ok)throw Error(msg)};
const status=document.getElementById('status');
async function digest(bytes){return Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',bytes)),x=>x.toString(16).padStart(2,'0')).join('')}
const equal=(a,b)=>a.byteLength===b.byteLength&&a.every((x,i)=>x===b[i]);
async function fetchChecked(entry,limit=4000000){
 requireOK(entry&&/^[A-Za-z0-9_.\/-]+$/.test(entry.path)&&!entry.path.startsWith('/')&&!entry.path.includes('..')&&
  Number.isSafeInteger(entry.bytes)&&entry.bytes>0&&entry.bytes<=limit&&/^[a-f0-9]{64}$/.test(entry.sha256),'bad static descriptor');
 const url=new URL(entry.path,location.href);requireOK(url.origin===location.origin,'same-origin asset only');
 const r=await fetch(url,{credentials:'same-origin',redirect:'error',signal:AbortSignal.timeout(5000)});
 requireOK(r.ok&&r.body,'asset HTTP '+r.status);
 const data=new Uint8Array(entry.bytes),reader=r.body.getReader();let offset=0;
 try{for(;;){const {done,value}=await reader.read();if(done)break;
  requireOK(offset+value.length<=data.length,'asset length exceeded');data.set(value,offset);offset+=value.length;
 }}finally{await reader.cancel().catch(()=>{})}
 requireOK(offset===entry.bytes&&await digest(data)===entry.sha256,'asset integrity '+entry.path);
 return data;
}
function rpc(worker,message,timeout=15000){
 const t=performance.now();
 return new Promise((resolve,reject)=>{
  let timer;
  const cleanup=()=>{clearTimeout(timer);worker.removeEventListener('message',onMessage);worker.removeEventListener('error',onError)};
  const onMessage=({data})=>{cleanup();resolve({reply:data,wallMs:performance.now()-t})};
  const onError=e=>{cleanup();reject(Error(e.message||'worker failure'))};
  timer=setTimeout(()=>{cleanup();reject(Error('worker timeout'))},timeout);
  worker.addEventListener('message',onMessage);worker.addEventListener('error',onError);
  try{worker.postMessage(message)}catch(e){cleanup();reject(e)}
 });
}
async function boot(entry){
 const start=performance.now(),source=await fetchChecked(entry,1000000),assetMs=performance.now()-start;
 const blob=URL.createObjectURL(new Blob([source],{type:'text/javascript'}));
 const worker=new Worker(blob,{type:'module'});
 try{
  const r=await rpc(worker,{op:'init'});
  requireOK(r.reply.op==='ready'&&r.reply.backend==='exact-f64','worker init protocol');
  return {worker,bootMs:performance.now()-start,assetMs};
 }catch(e){worker.terminate();throw e}
 finally{URL.revokeObjectURL(blob)}
}
function request(descriptor,generation,serial,resolution=descriptor.resolution,session='1'){
 return {...descriptor,session,generation:String(generation),serial:String(serial),resolution};
}
function good(req,result,bench=false){
 const r=result.reply;
 requireOK(r.op==='result'&&same(r.request,req)&&r.ok&&r.cacheHit!==undefined&&
  r.rgba instanceof Uint8Array&&r.rgba.byteLength===4*req.resolution*req.resolution,'wrong or stale result: '+r.error);
 if(bench)requireOK(r.pixels instanceof Uint32Array&&r.pixels.length===req.resolution*req.resolution,'missing packed pixels');
 return r;
}
function goodDirect(req,result){
 const r=result.reply;requireOK(r.op==='result'&&same(req,r.request)&&r.ok&&
  r.rgba instanceof Uint8Array&&r.rgba.length===4*req.resolution*req.resolution&&
  r.pixels instanceof Uint32Array&&r.pixels.length===req.resolution*req.resolution,'bad direct comparator');
 return r;
}
function verifyRGBA(r,ref){requireOK(equal(r.rgba,ref.rgba),'actual Lean RGBA mismatch')}
function verifyPixels(r,ref){
 const dv=new DataView(ref.pixels.buffer,ref.pixels.byteOffset,ref.pixels.byteLength);
 requireOK(r.pixels.length*8===dv.byteLength,'reference pixel count');
 for(let i=0;i<r.pixels.length;i++)requireOK(BigInt(r.pixels[i])===dv.getBigUint64(i*8,true),'actual Lean packed pixel '+i);
 verifyRGBA(r,ref);
}
const decode=b=>new TextDecoder('utf-8',{fatal:true}).decode(b);
async function loadFixture(item){
 const [json,field]=await Promise.all([fetchChecked(item.request),fetchChecked(item.field)]);
 const descriptor=JSON.parse(decode(json));requireOK(descriptor.graph===decode(field),'typed graph / actual FIELD1 file mismatch');
 const refs={};
 for(const [n,r] of Object.entries(item.refs)){
  const [pixels,rgba]=await Promise.all([fetchChecked(r.pixels),fetchChecked(r.rgba)]);
  refs[n]={pixels,rgba};
 }
 return {descriptor,refs};
}
function times(values){
 const a=[...values].sort((x,y)=>x-y),i=Math.floor(a.length/2);
 return {values,median:a.length%2?a[i]:(a[i-1]+a[i])/2};
}
// Test harness for the exact same latest/current fields as the proposed
// BrowserField owner. Not another production transport. The actual mailbox
// remains authoritative in Lean once integrated. In-flight sync work is
// deliberately NOT claimed cancellable; only current result can publish.
class LatestHarness {
 constructor(worker){this.worker=worker;this.current=null;this.active=null;this.latest=null;this.accepted=[];this.stale=[]}
 submit(req,delay=0){
  this.current=req;
  if(this.latest){this.latest.resolve({stale:true,request:this.latest.req});this.latest=null}
  return new Promise((resolve,reject)=>{this.latest={req,delay,resolve,reject};this.pump()});
 }
 async pump(){
  if(this.active||!this.latest)return;
  const q=this.latest;this.latest=null;this.active=q;
  try{
   const res=await rpc(this.worker,{op:'render',request:q.req,delay:q.delay});
   requireOK(res.reply.op==='result'&&same(res.reply.request,q.req),'correlation failed');
   if(!same(q.req,this.current)){this.stale.push(q.req.serial);q.resolve({stale:true,request:q.req})}
   else{
    const r=good(q.req,res);this.accepted.push(q.req.serial);q.resolve({stale:false,r,wallMs:res.wallMs});
   }
  }catch(e){q.reject(e)}finally{this.active=null;this.pump()}
 }
}
async function runBenchmark(expectedManifestHash){
 const manifestBytes=new Uint8Array(await (await fetch('manifest.json',{credentials:'same-origin',redirect:'error'})).arrayBuffer());
 requireOK(manifestBytes.length<=1000000&&await digest(manifestBytes)===expectedManifestHash,'manifest integrity');
 const manifest=JSON.parse(decode(manifestBytes));requireOK(manifest.format===1,'manifest format');
 const fixtures={};
 for(const [name,desc] of Object.entries(manifest.fixtures))fixtures[name]=await loadFixture(desc);
 const a=fixtures.default,dr=fixtures.density8,br=fixtures.brass,sz=fixtures.size36,de=fixtures.depth16;
 requireOK(a.descriptor.graph===dr.descriptor.graph&&a.descriptor.sizeBits===dr.descriptor.sizeBits&&
  a.descriptor.material===dr.descriptor.material&&a.descriptor.graph===br.descriptor.graph&&
  a.descriptor.graph!==de.descriptor.graph&&a.descriptor.graph!==sz.descriptor.graph,'actual fixture edits');
 const candidate=await boot(manifest.candidate),baseReq=request(a.descriptor,1,1);
 let candidateResult,candidateWallMs;
 try{
  const r=await rpc(candidate.worker,{op:'render',request:baseReq});
  candidateResult=good(baseReq,r);candidateWallMs=r.wallMs;verifyRGBA(candidateResult,a.refs[96]);
  const wrong=request(a.descriptor,2,2,128),rejected=await rpc(candidate.worker,{op:'render',request:wrong});
  requireOK(!rejected.reply.ok&&same(wrong,rejected.reply.request),'production 96 guard failed');
 }finally{candidate.worker.terminate()}
 status.textContent='Actual typed 96-pixel candidate verified; running browser timing.';
 const b=await boot(manifest.benchmark),worker=b.worker;
 const requests=[],scaling=[];let serial=0,generation=0;const next=(fixture,n)=>request(fixture.descriptor,++generation,++serial,n);
 try{
  for(const [name,fixture,wantHit] of [
   ['default',a,false],['density8',dr,true],['brass',br,true],['depth16',de,false],['size36',sz,false],['undo-default',a,false]]){
   const q=next(fixture),reply=await rpc(worker,{op:'render',request:q}),r=good(q,reply);
   verifyRGBA(r,fixture.refs[96]);requireOK(r.cacheHit===wantHit,'compiled graph cache '+name);
   requests.push({name,cacheHit:r.cacheHit,wallMs:reply.wallMs,renderMs:r.renderMs,metrics:r.metrics,
    hash:await digest(r.rgba),generation:q.generation});
  }
  // Unsupported actual authored cosine field should not poison an exact
  // compiled field or disable the session; actual editor can fall back.
  const uq=next(fixtures.orb),ur=await rpc(worker,{op:'render',request:uq});
  requireOK(ur.reply.op==='result'&&same(uq,ur.reply.request)&&!ur.reply.ok&&ur.reply.fallback===true&&
    !ur.reply.rgba,'unsupported actual field was not a local fallback');
  const q=next(a),res=await rpc(worker,{op:'render',request:q}),recover=good(q,res);
  verifyRGBA(recover,a.refs[96]);requireOK(recover.cacheHit,'local fallback poisoned exact compiled graph');
  // Generation supersession: actual edited field is delayed, new size is
  // queued while busy, then real original GID request (undo) supersedes.
  const owner=new LatestHarness(worker);
  const old=next(de),latest=next(sz),undo=next(a);
  let t=performance.now();
  const oldP=owner.submit(old,140),sizeP=owner.submit(latest);
  const enqueueMs=performance.now()-t;const [stale,accepted]=await Promise.all([oldP,sizeP]);
  requireOK(stale.stale&&accepted.stale===false,'superseded generation accepted');
  verifyRGBA(accepted.r,sz.refs[96]);
  const obsolete=next(sz),back=next(a);t=performance.now();
  const obsoleteP=owner.submit(obsolete,140),backP=owner.submit(back);
  const undoEnqueueMs=performance.now()-t;const [oldAgain,backResult]=await Promise.all([obsoleteP,backP]);
  requireOK(oldAgain.stale&&!backResult.stale&&owner.accepted.length===2&&owner.stale.length===2&&
    owner.accepted.includes(back.serial)&&!owner.accepted.includes(obsolete.serial),'stale undo guard');
  verifyRGBA(backResult.r,a.refs[96]);
  for(const k of FIELDS)requireOK(!same(undo,{...undo,[k]:typeof undo[k]==='number'?undo[k]+1:undo[k]+'x'}),'key mismatch accepted '+k);
  for(const n of [96,128,160,512]){
   // Distinct opt-in benchmark op: production render path refuses >96.
   async function once(op){
    const q=next(a,n),response=await rpc(worker,{op,request:q});
    const r=op==='bench'?good(q,response,true):goodDirect(q,response);
    return {response,r};
   }
   for(let k=0;k<2;k++){await once('bench');await once('benchDirect')}
   const wasm=[],js=[],parts=[];let w,d;
   for(let k=0;k<5;k++){
    const W=async()=>{w=await once('bench');wasm.push(w.response.wallMs);parts.push({renderMs:w.r.renderMs,...w.r.metrics})};
    const J=async()=>{d=await once('benchDirect');js.push(d.response.wallMs)};
    if(k%2===0){await W();await J()}else{await J();await W()}
   }
   requireOK(equal(w.r.rgba,d.r.rgba)&&equal(new Uint8Array(w.r.pixels.buffer),new Uint8Array(d.r.pixels.buffer)),
     'direct F64 browser packed/RGBA parity '+n);
   if(n<=160){verifyPixels(w.r,a.refs[n]);verifyPixels(d.r,a.refs[n])}
   scaling.push({resolution:n,leanReference:n<=160,exactDirectParity:true,
    rgbaHash:await digest(w.r.rgba),rgbaBytes:w.r.rgba.length,
    wasmWallMs:times(wasm),directJSWallMs:times(js),wasmParts:parts});
   status.textContent='Exact browser Worker '+n+'² verification complete.';
  }
  return {verified:true,sourceCommit:manifest.sourceCommit,sourceTree:manifest.sourceTree,
   workerSha256:manifest.candidate.sha256,benchmarkWorkerSha256:manifest.benchmark.sha256,
   candidate:{assetMs:candidate.assetMs,bootMs:candidate.bootMs,firstRenderMs:candidateResult.renderMs,firstWallMs:candidateWallMs,
    metrics:candidateResult.metrics,rgbaHash:await digest(candidateResult.rgba)},
   benchmarkBootMs:b.bootMs,requests,scaling,unsupportedOrbFallback:true,
   stale:{accepted:owner.accepted,discarded:owner.stale,enqueueMs,undoEnqueueMs,
    exactSize:true,exactUndo:true},note:'Standalone actual typed GID fixture Worker, not integrated editor paint timing. 512 parity against exact static JS only.'};
 }finally{worker.terminate()}
}
window.runBenchmark=runBenchmark;
status.textContent='Ready.';
