/* Actual AOT editor worker, static release variant. Based on verified CI worker.
   Only packaging/boot changes; editor calls, Lean evaluation and canvas packets unchanged. */
importScripts('./release-config.js','./chunk-stream.js','./stream-archive.js');
const base=new URL('../',self.location.href);
let capture=null,ready=false,busy=false,runtime=null,started=false,activeFixture=null;
const post=(type,data={})=>self.postMessage({type,...data});
/* FIELD_AUDIT_DECL */
/* FIELD_OWNER_SOURCE */
let phase='worker-created';
function phaseAt(next){phase=next;post('phase',{phase});}
function fail(error){const e=error||Error('Unknown worker failure');ready=false;post('error',{data:String(e.message||e),phase,code:e.code||'RUNTIME_ERROR',path:e.path||null,assetStage:e.assetStage||null,originalName:e.originalName||e.name||null,expected:e.expected||null,actual:e.actual||null});}
function tagged(code,path,e){if(e?.code)return e;const err=new Error(code+' '+path+': '+String(e?.message||e));err.code=code;err.path=path;err.originalName=e?.name||null;return err;}
function onLine(text){
  if(capture){
    if(text.startsWith('@@PROGRED@@')){try{capture.packets.push(JSON.parse(text.slice(11)))}catch(e){}}
    else if(text.startsWith('{')){try{const d=JSON.parse(text);if(d.severity)capture.diagnostics.push(d)}catch(e){}}
    else if(/DEBUG:PROGRESS|WASM DEBUG/.test(text))post('progress',{data:text});
    else capture.lines.push(text);
  }else{console.log(text);post('progress',{data:text})}
}
function mk(s){const p=Module.stringToNewUTF8(s);const o=Module._lean_mk_string(p);Module._free(p);return o;}
function check(res,label='IO'){const tag=Module.getValue(res+7,'i8')&0xff;console.log(label+' result '+res+' tag '+tag);try{if(tag){try{Module._lean_io_result_show_error(res)}catch(e){console.error(e)}throw Error(label+' result error, tag '+tag)}}finally{Module._progred_release_result?.(res)}}
self.onmessage=async({data:m})=>{
 if(!ready||busy){post('result',{id:m.id,success:false,error:'Worker not ready or busy'});return;}
 if(!['start','step'].includes(m.op)||typeof m.arg!=='string'){post('result',{id:m.id,success:false,error:'Unknown editor operation'});return;}
 busy=true;capture={diagnostics:[],packets:[],lines:[]};const start=performance.now();
 try{
  if(m.op==='start'){
   if(started)throw Error('Open a new worker for a new document');
   const open=JSON.parse(m.arg);
   if(!open||typeof open.id!=='string'||!runtime.rendererModes.includes(open.backend))throw Error('Invalid named fixture or renderer choice');
   /* FIELD_AUDIT_START */
   const gid=await runtime.fixture(open.id);
   if(typeof Module._progred_fidget_configure!=='function'||typeof Module._progred_fidget_ingest!=='function')throw Error('Analytic browser externs unavailable');
   check(Module._progred_fidget_configure(open.backend==='exact-f64'?2:open.backend==='fidget'?1:0),'analytic configuration');
   check(Module._progred_start(mk(gid)));started=true;activeFixture=open.id;
  }else{
   if(!started)throw Error('No editor document');
   const p=JSON.parse(m.arg),op=p.op||'events';
   if(!['events','export','resetScene','pasteText'].includes(op)&&!(runtime.sourceReader&&activeFixture==='editor-source'&&op==='exportLeanSource')/* FIELD_AUDIT_OPS */)throw Error('Unknown editor step operation');
   check(Module._progred_step(mk(m.arg)));
  }
  for(const p of capture.packets){if(p.field){fieldOwner.frame(p.field);p.field.request=null;}}
  post('result',{id:m.id,success:true,ms:performance.now()-start,...capture});
 }
 catch(e){post('result',{id:m.id,success:false,error:String(e?.message||e),...capture});}
 finally{capture=null;busy=false}
};
async function boot(){
 phaseAt('checking-isolation');
 if(!crossOriginIsolated||typeof SharedArrayBuffer!=='function')throw tagged('ISOLATION_REQUIRED','worker',Error('Cross-origin isolation and SharedArrayBuffer required'));
 phaseAt('preparing-runtime');
 runtime=await ProgredChunks.prepare(base,self.PROGRED_RELEASE,(label,n,total)=>post('progress',{data:label+': '+Math.round(n/1048576)+' / '+Math.round(total/1048576)+' MiB'}));
 phaseAt('wasm-verified');
 let pthreadScript=runtime.script;
 if(runtime.textBackend==='browser'){
  phaseAt('browser-text-bootstrap');
  try{importScripts(runtime.text.core);}catch(e){throw tagged('TEXT_CORE_IMPORT',runtime.text.core,e);}
  try{await ProgredBrowserText.loadFonts(runtime.text.fonts);}catch(e){throw tagged('FONT_LOAD',runtime.text.fonts.map(f=>f.path).join(','),e);}
  try{pthreadScript=ProgredBrowserText.pthreadBootstrap({core:runtime.text.core,glue:runtime.script,fonts:runtime.text.fonts});}catch(e){throw tagged('PTHREAD_BOOTSTRAP','browser-text',e);}
 }
 self.Module={
  noInitialRun:true, INITIAL_MEMORY:2048*1024*1024,
  // Exact-size buffer; Emscripten can wrap it as a Uint8Array view without copying.
  wasmBinary:runtime.takeWasm().buffer,
  // Emscripten resolves the filename before instantiateAsync. The
  // standard Emscripten byte input must consume bytes instead; sentinel never served.
  locateFile:p=>{if(p==='lean.wasm')return new URL('runtime/verified-wasm-bytes-only.wasm',base).href;throw Error('Unexpected runtime file '+p);},
  mainScriptUrlOrBlob:pthreadScript,
  print:onLine,printErr:onLine,
  preRun:[()=>{const fs=Module.FS;for(const d of ['/lib','/lib/lean','/workspace','/bin'])try{fs.mkdir(d)}catch(e){};Module.ENV.LEAN_PATH='/lib/lean';fs.chdir('/workspace')}],
  onRuntimeInitialized:async()=>{
   try{
    phaseAt('runtime-initialized');delete Module.wasmBinary;Module._emscripten_runtime_keepalive_push?.();
    phaseAt('loading-modules');
    await loadLibraryArchive(Module.FS,runtime.modules(),(files,bytes)=>post('progress',{data:`Loaded ${files} files / ${Math.round(bytes/1048576)} MiB`}));
    if(runtime.textBackend==='browser'){
     if(Module._deui_browser_text_ready?.()!==1)throw Error('Actual Wasm browser text externs not ready');
    }else if(typeof Module._deui_browser_text_ready==='function')throw Error('Wasm text backend mismatch');
    phaseAt('initializing-lean');Module._lean_initialize_runtime_module();Module._lean_initialize();check(Module._initialize_Progred_WasmExecutable(1),'app init');
    Module._lean_io_mark_end_initialization();if(Module._lean_init_task_manager_using)Module._lean_init_task_manager_using(2);else Module._lean_init_task_manager?.();
    Module._lean_enable_initializer_execution?.();check(Module._lean_init_search_path(),'search path');ready=true;phaseAt('editor-ready');post('ready',{version:runtime.version,profile:runtime.profile,textBackend:runtime.textBackend,domainFixtures:runtime.domainFixtures,sourceReader:runtime.sourceReader,fixtures:runtime.fixtures,rendererModes:runtime.rendererModes,defaultRenderer:runtime.defaultRenderer});
   }catch(e){fail(runtime?.moduleFailure?.error||tagged('LEAN_STARTUP',phase,e))}
  },onAbort:e=>fail(runtime?.moduleFailure?.error||tagged('WASM_RUNTIME_ABORT',phase,e))
 };
 // Same-origin script URL is content-addressed and checked above; retain for pthread startup.
 phaseAt('runtime-script-executing');try{importScripts(runtime.script);}catch(e){throw tagged('GLUE_IMPORT',runtime.script,e);}
}
boot().catch(e=>{runtime?.dispose();fail(e)});
