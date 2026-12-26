/* Real runtime Worker. Trace startup independently of Emscripten messages. */
importScripts('/core.js');
const qs=new URLSearchParams(location.search),traceChannel=qs.get('trace'),mode=qs.get('mode')||'poll';
const trace=ProgredBrowserText.makeTrace(traceChannel,'host');self.__progredTextTrace=trace;
self.addEventListener('error',e=>trace('host-error',{error:e.message,stack:e.error?.stack}));
self.addEventListener('unhandledrejection',e=>trace('host-rejection',{error:String(e.reason?.stack||e.reason)}));
trace('host-start',{mode});
(async()=>{
 const started=performance.now(),r=await fetch('/fonts.json');
 if(!r.ok)throw Error('Font manifest fetch failed');
 const fonts=await r.json(),bad=qs.has('bad');trace('manifest-ready',{bad});
 if(bad)fonts[0].sha256='0'.repeat(64);
 await ProgredBrowserText.loadFonts(fonts,trace);
 const boot=ProgredBrowserText.pthreadBootstrap({core:'/core.js',glue:'/probe.js',fonts,traceChannel});
 const lines=[],errors=[];let answered=false;
 function finish(v){if(answered)return;answered=true;trace('host-result',{ok:v.ok,code:v.code,error:v.error});self.postMessage({...v,mode,lines,errors});}
 self.Module={
  noInitialRun:true,mainScriptUrlOrBlob:boot,locateFile:f=>{trace('locate-file',{file:f});return '/'+f;},
  print:v=>lines.push(String(v)),printErr:v=>{errors.push(String(v));console.warn('[emcc]',String(v));},
  onAbort:e=>finish({ok:false,error:String(e)}),
  onRuntimeInitialized:()=>{trace('runtime-initialized');setTimeout(async()=>{
   try{
    const t=performance.now();let code;
    trace('probe-begin',{mode});
    if(mode==='blocking')code=Module._deui_browser_probe();
    else{
      code=Module._deui_browser_probe_start();trace('probe-start-return',{code});
      if(code===0){
       const stop=performance.now()+30000;
       for(;;){
        code=Module._deui_browser_probe_poll();if(code!==-1)break;
        if(performance.now()>stop)throw Error('pthread completion timeout');
        await new Promise(r=>setTimeout(r,10));
       }
      }
    }
    finish({ok:code===0,code,bootMs:t-started,probeMs:performance.now()-t});
   }catch(e){finish({ok:false,error:String(e?.stack||e)});}
  },0)}
 };
 trace('glue-import-begin',{boot});
 importScripts('/probe.js');trace('glue-import-complete');
})().catch(e=>{trace('boot-error',{error:String(e?.stack||e)});self.postMessage({ok:false,error:String(e?.message||e)});});
