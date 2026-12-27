Error.stackTraceLimit=60;
importScripts('/browser-spike/stream-archive.js','/browser-spike/text-assets.js');
const qp=new URLSearchParams(location.search),base=qp.get('assetBase')||'/toolchain-wasm/bin',bundle=qp.get('bundle'),aot=qp.get('aot')==='1';
const textBackend=qp.get('text')==='browser'?'browser':'fallback';
let capture=null,ready=false,busy=false;
const diag=[],packets=[];
const post=(type,data={})=>self.postMessage({type,...data});
function onLine(text){
  if(capture){
    if(text.startsWith('@@PROGRED@@')){try{capture.packets.push(JSON.parse(text.slice(11)))}catch(e){}}
    else if(text.startsWith('{')){try{const d=JSON.parse(text);if(d.severity)capture.diagnostics.push(d)}catch(e){}}
    else if(/WASM DEBUG/.test(text)){capture.lines.push(text);console.log(text);post('progress',{data:text});}
    else if(/DEBUG:PROGRESS/.test(text))post('progress',{data:text});
    else capture.lines.push(text);
  }else{console.log(text);post('progress',{data:text})}
}
function mk(s){const p=Module.stringToNewUTF8(s);const o=Module._lean_mk_string(p);Module._free(p);return o;}
function check(res,label='IO'){const tag=Module.getValue(res+7,'i8')&0xff;console.log(label+' result '+res+' tag '+tag);try{if(tag){try{Module._lean_io_result_show_error(res)}catch(e){console.error(e)}throw Error(label+' result error, tag '+tag)}}finally{Module._progred_release_result?.(res)}}
self.Module={
 noInitialRun:true, INITIAL_MEMORY:2048*1024*1024,
 locateFile:p=>base+'/'+p,
 mainScriptUrlOrBlob:base+'/lean.js',
 print:onLine,printErr:onLine,
 preRun:[()=>{const fs=Module.FS;for(const d of ['/lib','/lib/lean','/workspace','/bin'])try{fs.mkdir(d)}catch(e){};Module.ENV.LEAN_PATH='/lib/lean';fs.chdir('/workspace')}],
 onRuntimeInitialized:async()=>{
  try{
   Module._emscripten_runtime_keepalive_push?.();
   if(bundle)await loadLibraryArchive(Module.FS,bundle,(files,bytes)=>post('progress',{data:`Loaded ${files} files / ${Math.round(bytes/1048576)} MiB`}));
   if(textBackend==='browser'){
    if(Module._deui_browser_text_ready?.()!==1)throw Error('Actual Wasm browser text externs not ready');
   }else if(typeof Module._deui_browser_text_ready==='function')throw Error('Wasm text backend mismatch');
   Module._lean_initialize_runtime_module();
   Module._lean_initialize();
   if(aot)check(Module._initialize_Progred_WasmExecutable(1),'app init');
   Module._lean_io_mark_end_initialization();
   if(Module._lean_init_task_manager_using)Module._lean_init_task_manager_using(2);else Module._lean_init_task_manager?.();
   Module._lean_enable_initializer_execution?.();check(Module._lean_init_search_path(),'search path');
   ready=true;post('ready',{textBackend});
  }catch(e){post('error',{data:String(e?.message||e)})}
 },
 onAbort:e=>post('error',{data:String(e)})
};
self.onmessage=({data:m})=>{
 if(!ready||busy){post('result',{id:m.id,success:false,error:'Worker not ready or busy'});return;}
 busy=true;capture={diagnostics:[],packets:[],lines:[]};const start=performance.now();
 try{
  if(aot){const fn=m.op==='start'?Module._progred_start:Module._progred_step;check(fn(mk(m.arg)));}
  else check(Module._lean_wasm_compile(mk(m.code),mk(m.path||'editor.lean')));
  post('result',{id:m.id,success:true,ms:performance.now()-start,...capture});
 }catch(e){const stack=String(e?.stack||'');console.error(stack);post('result',{id:m.id,success:false,error:String(e?.message||e),stack,...capture});}
 finally{capture=null;busy=false}
};
async function boot(){
 if(textBackend==='browser'){
  if(!aot)throw Error('Browser native text requires the AOT editor');
  const assets=await ProgredTextAssets.raw(base);
  importScripts(assets.core);
  await ProgredBrowserText.loadFonts(assets.fonts);
  Module.mainScriptUrlOrBlob=ProgredBrowserText.pthreadBootstrap({core:assets.core,glue:base+'/lean.js',fonts:assets.fonts});
 }
 importScripts(base+'/lean.js');
}
boot().catch(e=>post('error',{data:String(e?.message||e)}));
