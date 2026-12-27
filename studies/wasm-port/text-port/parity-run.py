"""Standalone native dynamic/direct vs actual Chromium Wasm text parity."""
import http.server
import json
import math
import os
from pathlib import Path
import subprocess
import threading

from playwright.sync_api import sync_playwright

work = Path(__file__).resolve().parent / "parity-build"
ev = work / "evidence"
ev.mkdir(exist_ok=True)
data = work / "data" / "icudt76l.dat"
native_lib = work / "lean-native" / "lib"
env = os.environ.copy()
env["LC_ALL"] = "C"
env["LD_LIBRARY_PATH"] = ":".join(str(p) for p in (
    work / "build", work / "build/hb-native", native_lib / "lean", native_lib))

def native(variant):
    binpath = work / "native" / variant
    bad = subprocess.run([str(binpath), "--bad-data"], env=env,
                         capture_output=True, text=True, timeout=30)
    (ev / f"{variant}-bad-data.log").write_text(bad.stdout + bad.stderr)
    if bad.returncode != 0:
        raise RuntimeError(f"{variant} did not reject malformed ICU data")
    result = subprocess.run([str(binpath), str(data)], env=env,
                            capture_output=True, text=True, timeout=90)
    (ev / f"{variant}.jsonl").write_text(result.stdout)
    (ev / f"{variant}-stderr.log").write_text(result.stderr)
    if result.returncode != 0:
        raise RuntimeError(f"{variant} probe failed: {result.stderr[-2500:]}")
    return result.stdout

WORKER = r"""
const lines=[],errors=[];
let answered=false;
function finish(x){
 if(answered)return;answered=true;
 self.postMessage({...x,lines,errors});
}
self.Module={
 noInitialRun:true,mainScriptUrlOrBlob:'/probe.js',
 locateFile:path=>'/'+path,
 print:text=>lines.push(String(text)),
 printErr:text=>errors.push(String(text)),
 onAbort:e=>finish({ok:false,error:String(e)}),
 onExit:status=>{if(status!==0)finish({ok:false,error:'exit '+status});},
 onRuntimeInitialized:()=>setTimeout(()=>{
   try {
     if(typeof Module._deui_probe_run!=='function' || typeof Module._deui_probe_bad_data!=='function')
       throw Error('missing actual Wasm probe exports');
     const bad=Module._deui_probe_bad_data();
     if(bad!==0)throw Error('malformed ICU data accepted');
     const code=Module._deui_probe_run();
     finish({ok:code===0,bad,code});
   }catch(e){finish({ok:false,error:String(e?.message||e)});}
 },0)
};
try{importScripts('/probe.js');}catch(e){finish({ok:false,error:String(e?.message||e)});}
"""

class Handler(http.server.SimpleHTTPRequestHandler):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, directory=str(work / "wasm"), **kwargs)
    def end_headers(self):
        self.send_header("Cross-Origin-Opener-Policy", "same-origin")
        self.send_header("Cross-Origin-Embedder-Policy", "require-corp")
        self.send_header("Cross-Origin-Resource-Policy", "same-origin")
        super().end_headers()
    def do_GET(self):
        if self.path == "/":
            body=b"<!doctype html><meta charset=utf-8><title>Wasm text parity probe</title>"
            self.send_response(200);self.send_header("Content-Type","text/html");self.end_headers();self.wfile.write(body)
        elif self.path == "/probe-worker.js":
            self.send_response(200);self.send_header("Content-Type","text/javascript");self.end_headers();self.wfile.write(WORKER.encode())
        else:
            super().do_GET()

def chromium():
    server=http.server.ThreadingHTTPServer(("127.0.0.1",0),Handler)
    thread=threading.Thread(target=server.serve_forever,daemon=True)
    thread.start()
    console=[]
    try:
        with sync_playwright() as playwright:
            browser=playwright.chromium.launch(headless=True,args=["--no-sandbox"])
            page=browser.new_page()
            page.on("console",lambda m:console.append(f"{m.type}: {m.text}"))
            page.on("pageerror",lambda e:console.append(f"pageerror: {e}"))
            page.goto(f"http://127.0.0.1:{server.server_port}/")
            assert page.evaluate("crossOriginIsolated"),"shared-memory browser is not cross-origin isolated"
            result=page.evaluate("""async () => await new Promise(resolve=>{
              const w=new Worker('/probe-worker.js');
              const timer=setTimeout(()=>{w.terminate();resolve({ok:false,error:'timeout'});},180000);
              function done(r){clearTimeout(timer);w.terminate();resolve(r);}
              w.onmessage=e=>done(e.data);
              w.onerror=e=>done({ok:false,error:e.message});
            })""")
            browser.close()
        (ev/"wasm-result.json").write_text(json.dumps(result,ensure_ascii=False,indent=2))
        (ev/"chromium-console.log").write_text("\n".join(console)+"\n")
        stdout="\n".join(result.get("lines",[]))+"\n"
        (ev/"wasm.jsonl").write_text(stdout)
        if not result.get("ok") or result.get("code")!=0 or result.get("bad")!=0:
            raise RuntimeError(f"real Wasm Worker failed: {result.get('error')} {result.get('errors',[])[-8:]}")
        if any(x.startswith("pageerror:") for x in console):
            raise RuntimeError("browser page error")
        return stdout
    finally:
        server.shutdown();server.server_close();thread.join(timeout=10)

def parse(s):
    # All stdout lines must be actual JSON records, not stubbed/synthetic text.
    rows=[json.loads(l) for l in s.splitlines() if l.strip()]
    assert rows and rows[0]=={"kind":"versions","hb":"10.2.0","icu":"76.1","data":"76.1","unicode":"16.0"}
    assert rows[-1]=={"kind":"done","samples":25,"shapes":300}
    breaks=[x for x in rows if x["kind"]=="breaks"]
    shapes=[x for x in rows if x["kind"]=="shape"]
    kern=[x for x in rows if x["kind"]=="kerning"]
    assert len(rows)==328 and len(breaks)==25 and len(shapes)==300 and len(kern)==1
    assert len({x["id"] for x in breaks})==25
    assert len({(x["id"],x["font"],x["size"]) for x in shapes})==300
    assert {x["font"] for x in shapes}=={0,1,2}
    assert kern[0]["kerned"]<kern[0]["sum"]
    assert any(x["commands"] and x["points"] for x in shapes)
    for s in shapes:
        assert all(math.isfinite(x) for x in s["points"])
        assert sum({0:0,1:2,2:2,3:6}[c] for c in s["commands"])==len(s["points"])
    return rows

def compare(a,b,label,limit):
    assert len(a)==len(b)
    worst=0.0
    for i,(x,y) in enumerate(zip(a,b)):
        if x["kind"]!="shape":
            assert x==y,(label,i,x,y)
            continue
        q=x["points"];r=y["points"]
        assert {k:v for k,v in x.items() if k!="points"}=={k:v for k,v in y.items() if k!="points"},(
            label,i,x["id"],"metric/caret/outline command mismatch")
        assert len(q)==len(r),(label,i,"outline count mismatch")
        err=max((abs(c-d) for c,d in zip(q,r)),default=0.0)
        worst=max(worst,err)
        assert err<=limit,(label,i,x["id"],"outline coordinate mismatch",err,limit)
    print(f"{label}: exact metric/caret/break/command equality; max outline delta {worst:g} px")
    return worst

dynamic=parse(native("dynamic"))
direct=parse(native("direct"))
native_delta=compare(dynamic,direct,"native dlopen vs direct",0.0)
wasm=parse(chromium())
wasm_delta=compare(dynamic,wasm,"native dlopen vs Chromium Wasm",1/256)
summary={"verified":True,"samples":25,"shapes_per_backend":300,
         "native_max_outline_delta_px":native_delta,"wasm_max_outline_delta_px":wasm_delta,
         "max_allowed_wasm_outline_delta_px":1/256,
         "bad_data_refused_native_and_wasm":True,
         "native_runtime":"Lean 4.34.0 release", "wasm_runtime":"5d697411 corrected 32-bit"}
(ev/"result.json").write_text(json.dumps(summary,indent=2)+"\n")
print(json.dumps(summary))
