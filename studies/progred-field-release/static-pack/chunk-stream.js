/* Version-paired, same-origin static runtime. No URL query parameters. */
(function(g){
'use strict';
const PART=16*1024*1024,HEX=/^[0-9a-f]{64}$/;
const digest=async bytes=>Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',bytes)),x=>x.toString(16).padStart(2,'0')).join('');
function requireOk(test,message){if(!test)throw Error(message);}
class IntegrityError extends Error {
 constructor(path,expected,actual){super('runtime asset SHA-256 mismatch: '+path);this.name='IntegrityError';this.code='HASH_MISMATCH';this.path=path;this.expected=expected;this.actual=actual;}
}
function asset(base,path){
 requireOk(typeof path==='string'&&/^runtime\/[A-Za-z0-9._-]+$/.test(path),'unsafe runtime path');
 const u=new URL(path,base);requireOk(u.origin===base.origin&&u.href.startsWith(base.href+'runtime/'),'nonlocal runtime path');return u;
}
function size(x){return Number.isSafeInteger(x)&&x>0;}
function staged(code,path,e){
 if(e?.code==='HASH_MISMATCH'||e?.assetStage)return e;
 const err=new Error(code+' '+path+': '+String(e?.message||e));err.code=code;err.path=path;err.assetStage=code;err.originalName=e?.name||null;return err;
}
async function checkedFetch(base,path,opts){
 let r;try{r=await fetch(asset(base,path),opts);}catch(e){throw staged('ASSET_FETCH',path,e);}
 if(!r.ok)throw staged('ASSET_HTTP',path,Error('status '+r.status));
 if(!r.body)throw staged('ASSET_BODY',path,Error('response body missing'));return r;
}
async function verifiedBytes(base,entry,max=PART,signal){
 requireOk(size(entry.bytes)&&entry.bytes<=max&&HEX.test(entry.sha256),'invalid runtime asset descriptor');
 const r=await checkedFetch(base,entry.path,{credentials:'same-origin',redirect:'error',signal});
 // Bound the allocation to the declared size, even if a broken server returns a bigger response.
 const result=new Uint8Array(entry.bytes);let reader,n=0;try{reader=r.body.getReader();}catch(e){throw staged('ASSET_READER',entry.path,e);}
 try{for(;;){const {done,value}=await reader.read();if(done)break;if(n+value.byteLength>result.length)throw Error('oversize runtime asset');result.set(value,n);n+=value.byteLength;}}
 catch(e){throw staged('ASSET_READ',entry.path,e);}
 finally{await reader.cancel().catch(()=>{});}
 if(n!==entry.bytes)throw staged('ASSET_SIZE',entry.path,Error('truncated runtime asset '+n+'/'+entry.bytes));
 let actual;try{actual=await digest(result);}catch(e){throw staged('ASSET_DIGEST',entry.path,e);}
 if(actual!==entry.sha256)throw new IntegrityError(entry.path,entry.sha256,actual);return result;
}
function validateParts(entry){
 requireOk(entry&&size(entry.bytes)&&HEX.test(entry.sha256)&&Array.isArray(entry.parts)&&entry.parts.length>0&&entry.parts.length<=10000,'invalid runtime stream descriptor');
 let total=0;const paths=new Set();for(const part of entry.parts){requireOk(size(part.bytes)&&part.bytes<=PART&&HEX.test(part.sha256)&&!paths.has(part.path),'invalid runtime chunk');paths.add(part.path);total+=part.bytes;}
 requireOk(total===entry.bytes,'runtime stream length mismatch');
}
async function manifest(base,release){
 requireOk(base.origin===location.origin&&typeof release.version==='string'&&HEX.test(release.sha256),'invalid release pin');
 const r=await checkedFetch(base,release.path,{credentials:'same-origin',redirect:'error',cache:'no-store'});
 const parts=[];let reader,n=0;try{reader=r.body.getReader();}catch(e){throw staged('MANIFEST_READER',release.path,e);}
 try{for(;;){const {done,value}=await reader.read();if(done)break;n+=value.byteLength;requireOk(n<=1024*1024,'manifest too large');parts.push(value);}}catch(e){throw staged('MANIFEST_READ',release.path,e);}finally{await reader.cancel().catch(()=>{});}
 const bytes=new Uint8Array(n);let at=0;for(const part of parts){bytes.set(part,at);at+=part.length;}
 requireOk(await digest(bytes)===release.sha256,'manifest SHA-256 mismatch');const m=JSON.parse(new TextDecoder().decode(bytes));
 requireOk(m.format===2&&m.version===release.version&&m.profile===release.profile&&typeof m.ciHarness==='boolean'&&m.ciHarness===release.ciHarness&&size(m.wasmRaw?.bytes)&&HEX.test(m.wasmRaw.sha256),'runtime version/profile mismatch');
 requireOk(m.wasmInput==='verified-bytes'&&release.wasmInput===m.wasmInput,'verified byte-input profile mismatch');
 const domains=m.domainFixtures===true;
 requireOk((m.domainFixtures===undefined||typeof m.domainFixtures==='boolean')&&(release.domainFixtures===undefined||typeof release.domainFixtures==='boolean')&&domains===(release.domainFixtures===true)&&(!domains||(m.profile==='current'&&m.textBackend==='browser')),'domain fixture profile mismatch');
 const sourceReader=m.sourceReader===true;
 requireOk(typeof m.liveSwitch==='boolean'&&typeof release.liveSwitch==='boolean'&&m.liveSwitch===release.liveSwitch&&(!m.liveSwitch||(!m.ciHarness&&sourceReader)),'live switch profile mismatch');
 requireOk((m.sourceReader===undefined||typeof m.sourceReader==='boolean')&&(release.sourceReader===undefined||typeof release.sourceReader==='boolean')&&sourceReader===(release.sourceReader===true)&&(!sourceReader||domains),'source reader fixture profile mismatch');
 const field=m.fieldAssets;
 requireOk(m.profile==='current'&&domains&&sourceReader&&m.textBackend==='browser'&&field&&
   JSON.stringify(m.rendererModes)===JSON.stringify(['exact-f64','fidget','lean'])&&JSON.stringify(m.rendererModes)===JSON.stringify(release.rendererModes)&&
   m.defaultRenderer==='exact-f64'&&release.defaultRenderer===m.defaultRenderer,'analytic renderer policy mismatch');
 const descriptors={exact:['exact-f64-worker','mjs',1000000],worker:['fidget-worker','mjs',1000000],glue:['geometry-spike','js',2000000],wasm:['geometry-spike','wasm',16000000]};
 requireOk(Object.keys(field).sort().join(',')==='exact,glue,wasm,worker','invalid analytic manifest');
 for(const [k,[stem,ext,limit]] of Object.entries(descriptors)){
  const d=field[k];requireOk(d&&size(d.bytes)&&d.bytes<=limit&&HEX.test(d.sha256)&&
   d.path==='runtime/'+stem+'-'+d.sha256.slice(0,24)+'.'+ext,'invalid analytic descriptor '+k);
  asset(base,d.path);
 }
 requireOk(m.idealSweep===true&&release.idealSweep===true&&m.idealAsset&&m.idealAsset.bytes===29089&&m.idealAsset.sha256==='c894c3d6d0c71d2c9b21f9af9b9b249c1f9cb5f621985db6ee9e25a20c2ab53c'&&m.idealAsset.path==='runtime/ideal-worker-'+m.idealAsset.sha256.slice(0,24)+'.mjs','invalid verified SWEEP1 worker descriptor');
 asset(base,m.idealAsset.path);
 const expected=['odd-squares','fidget-cube','nonogram','evidence','programmable-slice','editor-source','woven-orb','fidget-cube-ideal','fidget-cube-ideal-160'];
 requireOk(expected&&Array.isArray(m.fixtures)&&JSON.stringify(m.fixtures.map(f=>f.id))===JSON.stringify(expected)&&JSON.stringify(release.fixtures)===JSON.stringify(expected),'fixture profile mismatch');
 for(const f of m.fixtures){requireOk(size(f.bytes)&&f.bytes<=PART&&HEX.test(f.sha256)&&f.path==='runtime/fixture-'+f.id+'-'+f.sha256.slice(0,24)+'.gid','invalid fixture descriptor');asset(base,f.path);}
 const textBackend=m.textBackend||'fallback';
 requireOk(['browser','fallback'].includes(textBackend)&&textBackend===(release.textBackend||'fallback'),'text backend mismatch');
 if(textBackend==='browser'){
  requireOk(m.textCore&&size(m.textCore.bytes)&&m.textCore.bytes<=1024*1024&&HEX.test(m.textCore.sha256)&&m.textCore.path==='runtime/browser-text-core-'+m.textCore.sha256.slice(0,24)+'.js','invalid browser text core descriptor');asset(base,m.textCore.path);
  requireOk(Array.isArray(m.fonts)&&m.fonts.map(f=>f.id).join(',')==='sans,mono','invalid browser font list');
  for(const f of m.fonts){requireOk(size(f.bytes)&&f.bytes<=4*1024*1024&&HEX.test(f.sha256)&&f.path==='runtime/font-'+f.id+'-'+f.sha256.slice(0,24)+'.ttf','invalid browser font descriptor');asset(base,f.path);}
 }else requireOk(!m.textCore&&(!m.fonts||m.fonts.length===0),'fallback cannot carry browser text payload');
 for(const part of [m.wasmGzip,m.modules])validateParts(part);
 requireOk(m.script&&size(m.script.bytes)&&m.script.bytes<25*1024*1024&&HEX.test(m.script.sha256),'invalid glue descriptor');asset(base,m.script.path);
 for(const stream of [m.wasmGzip,m.modules])for(const part of stream.parts)asset(base,part.path);
 return m;
}
function verifiedStream(base,entry,progress=()=>{},failure={error:null}){
 validateParts(entry);let at=0,received=0;
 return new ReadableStream({async pull(controller){
  if(at===entry.parts.length){if(received!==entry.bytes){const e=Error('runtime stream length mismatch');failure.error??=e;controller.error(e);}else controller.close();return;}
  try{const part=entry.parts[at++],bytes=await verifiedBytes(base,part);received+=bytes.byteLength;controller.enqueue(bytes);progress(received,entry.bytes);}catch(e){failure.error??=e;controller.error(e);}
 }});
}
async function textAssets(base,m){
 if((m.textBackend||'fallback')!=='browser')return null;
 await verifiedBytes(base,m.textCore,1024*1024);
 // Validate exact fonts before runtime startup, then each font set loads
 // and independently checks the same pinned bytes with FontFace.
 for(const f of m.fonts)await verifiedBytes(base,f,4*1024*1024);
 return {core:asset(base,m.textCore.path).href,fonts:m.fonts.map(f=>({...f,url:asset(base,f.path).href}))};
}
async function prepareText(base,release){const m=await manifest(base,release);const t=await textAssets(base,m);requireOk(t,'not a browser text release');return t;}
async function prepare(base,release,progress=()=>{}){
 const m=await manifest(base,release),text=await textAssets(base,m);
 // Glue stays a real, same-origin content-addressed JS URL: pthread workers reload it.
 await verifiedBytes(base,m.script,25*1024*1024);const script=asset(base,m.script.path).href;
 // The verified bytes are instantiated directly; never create and
 // re-fetch a 118 MB Wasm Blob URL (WebKit buffering failure).
 requireOk(m.wasmRaw.bytes<=256*1024*1024,'Wasm byte allocation exceeds bound');
 let wasm,n=0,reader;try{wasm=new Uint8Array(m.wasmRaw.bytes);}catch(e){throw staged('WASM_ALLOC','runtime/decoded-wasm',e);}
 const wasmFailure={error:null},moduleFailure={error:null};
 try{
  reader=verifiedStream(base,m.wasmGzip,(n,total)=>progress('Wasm download',n,total),wasmFailure)
   .pipeThrough(new DecompressionStream('gzip')).getReader();
  for(;;){const {done,value}=await reader.read();if(done)break;
   requireOk(n+value.byteLength<=wasm.length,'Wasm inflated beyond expected length');wasm.set(value,n);n+=value.byteLength;}
 }catch(e){throw wasmFailure.error||staged('WASM_DECOMPRESS','runtime/wasm-gzip',e);}
 finally{if(reader)await reader.cancel().catch(()=>{});}
 if(wasmFailure.error)throw wasmFailure.error;
 if(n!==wasm.length||Array.from(wasm.subarray(0,8)).join(',')!=='0,97,115,109,1,0,0,0')throw staged('WASM_PAYLOAD','runtime/decoded-wasm',Error('invalid Wasm length or magic'));
 let rawHash;try{rawHash=await digest(wasm);}catch(e){throw staged('WASM_DIGEST','runtime/decoded-wasm',e);}if(rawHash!==m.wasmRaw.sha256)throw new IntegrityError('runtime/decoded-wasm',m.wasmRaw.sha256,rawHash);
 function takeWasm(){requireOk(wasm instanceof Uint8Array,'Wasm bytes already handed off');const bytes=wasm;wasm=null;return bytes;}
 const fixtureIds=m.fixtures.map(f=>f.id);
 async function fixture(id){
  const f=m.fixtures.find(f=>f.id===id);requireOk(f,'unknown named fixture');
  return new TextDecoder('utf-8',{fatal:true}).decode(await verifiedBytes(base,f));
 }
 return {script,takeWasm,fieldAssets:m.fieldAssets,idealSweep:m.idealSweep,idealAsset:m.idealAsset,rendererModes:m.rendererModes,defaultRenderer:m.defaultRenderer,wasmInput:m.wasmInput,version:m.version,profile:m.profile,textBackend:m.textBackend||'fallback',domainFixtures:m.domainFixtures===true,sourceReader:m.sourceReader===true,liveSwitch:m.liveSwitch,text,ciHarness:m.ciHarness,fixtures:fixtureIds,fixture,moduleFailure,modules:()=>verifiedStream(base,m.modules,(n,total)=>progress('Module download',n,total),moduleFailure),dispose:()=>{wasm=null;}};
}
g.ProgredChunks={prepare,prepareText,manifest,verifiedStream,verifiedBytes};
})(globalThis);
