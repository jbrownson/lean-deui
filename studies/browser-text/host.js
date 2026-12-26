/* Real Emscripten main runtime Worker; pthread wrapper runs real font load. */
importScripts('/core.js');
(async()=>{
 const started=performance.now(),r=await fetch('/fonts.json');
 if(!r.ok)throw Error('Font manifest fetch failed');
 const fonts=await r.json(),bad=new URLSearchParams(location.search).has('bad');
 if(bad)fonts[0].sha256='0'.repeat(64);
 await ProgredBrowserText.loadFonts(fonts);
 const boot=ProgredBrowserText.pthreadBootstrap({core:'/core.js',glue:'/probe.js',fonts});
 const lines=[],errors=[];let answered=false;
 function finish(v){if(answered)return;answered=true;self.postMessage({...v,lines,errors});}
 self.Module={
  noInitialRun:true,mainScriptUrlOrBlob:boot,locateFile:f=>'/'+f,
  print:v=>lines.push(String(v)),printErr:v=>errors.push(String(v)),
  onAbort:e=>finish({ok:false,error:String(e)}),
  onRuntimeInitialized:()=>setTimeout(()=>{
   try{
    const t=performance.now(),code=Module._deui_browser_probe();
    finish({ok:code===0,code,bootMs:t-started,probeMs:performance.now()-t});
   }catch(e){finish({ok:false,error:String(e?.stack||e)});}
  },0)
 };
 importScripts('/probe.js');
})().catch(e=>self.postMessage({ok:false,error:String(e?.message||e)}));
