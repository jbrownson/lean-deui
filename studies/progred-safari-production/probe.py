#!/usr/bin/env python3
"""Exact production direct-byte Progred startup and real math edit/undo.

Production static package only. Passive Worker/scene observer; never sends
Lean events. Each trial fresh browser + local same-origin isolated server.
Linux Playwright WebKit is not an authenticated Safari/macOS session.
"""
import argparse, hashlib, json, time, traceback
from pathlib import Path
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from threading import Thread
from urllib.parse import urlsplit
from playwright.sync_api import sync_playwright

OBSERVE="""() => {
 const Native=window.Worker,q={frames:[],events:[],phases:[],held:null,next:0,frame:null,failed:null};
 function add(type,details){q.events.push({ms:performance.now(),type,...details});if(q.events.length>800)q.events.shift();}
 window.Worker=function(...args){
  const w=new Native(...args);add('worker-created',{url:String(args[0])});
  w.addEventListener('error',e=>{q.failed=e.message||'Worker error';add('worker-error',{data:q.failed});});
  w.addEventListener('message',({data:m})=>{
   if(m.type==='phase'||m.type==='progress'||m.type==='ready'||m.type==='error'){
    add(m.type,{phase:m.phase,code:m.code,path:m.path,assetStage:m.assetStage,originalName:m.originalName,data:String(m.data||'').slice(0,400),version:m.version});
   }
   if(m.type==='phase')q.phases.push(m.phase);
   if(m.type==='error')q.failed=m.data;
   if(m.type==='result'&&!m.success){q.failed=m.error||'Failed worker call';add('result-error',{data:q.failed});}
   if(m.type==='result'&&m.success){const r=m.packets?.at(-1);if(r?.packet){q.frames.push(r);add('frame',{busy:r.busy,dirty:r.dirty,width:r.width,height:r.height});}}
  });
  return w;
 };
 window.Worker.prototype=Native.prototype;Object.setPrototypeOf(window.Worker,Native);
 function texts(s,x=0,y=0,out=[]){
  if(s[0]==='group'||s[0]==='clip')for(const c of s[3])texts(c,x+s[1],y+s[2],out);
  else if(s[0]==='shape'&&s[1][0]==='text'){const t=s[1];out.push({text:t[6],x:x+t[1],y:y+t[2],size:t[4]});}
  return out;
 }
 q.read=async()=>{
  if(q.frames.length>q.next){
   const {applyPacket}=await import(new URL('./scene.mjs',location.href));
   for(;q.next<q.frames.length;q.next++){q.frame=q.frames[q.next];q.held=applyPacket(q.held,q.frame.packet);}
  }
  return {frame:q.frame,texts:q.held?texts(q.held.scene):[],failed:q.failed};
 };
 window.__compatEvidence=q;
}"""

class AuditServer(ThreadingHTTPServer):
    daemon_threads=True
    def __init__(self,root):
        self.root=root;self.audit=[];super().__init__(("127.0.0.1",0),Handler)
class Handler(SimpleHTTPRequestHandler):
    def __init__(self,*a,**kw):
        self.record=None;super().__init__(*a,directory=str(a[2].root),**kw)
    def end_headers(self):
        self.send_header("Cross-Origin-Opener-Policy","same-origin")
        self.send_header("Cross-Origin-Embedder-Policy","require-corp")
        self.send_header("Cross-Origin-Resource-Policy","same-origin")
        self.send_header("Cache-Control","no-store")
        super().end_headers()
    def send_response(self,code,message=None):
        if self.record is not None:self.record["status"]=code
        super().send_response(code,message)
    def send_header(self,key,value):
        if self.record is not None and key.lower() in ("content-type","content-length","content-encoding","location"):
            self.record[key.lower()]=value
        super().send_header(key,value)
    def do_GET(self):
        self.record={"path":urlsplit(self.path).path,"start":time.monotonic(),"bytesServed":0}
        self.server.audit.append(self.record)
        try:super().do_GET()
        except (BrokenPipeError,ConnectionResetError) as e:self.record["connectionError"]=str(e)
        finally:self.record["elapsedMs"]=round((time.monotonic()-self.record["start"])*1000,1)
    def copyfile(self,src,dst):
        while b:=src.read(128*1024):
            dst.write(b)
            if self.record is not None:self.record["bytesServed"]+=len(b)
    def log_message(self,*args):pass

def poll(page,predicate,arg=None,timeout=240,label="editor ready"):
    stop=time.monotonic()+timeout;last=None
    while time.monotonic()<stop:
        last=page.evaluate(predicate,arg)
        if last.get("ok") is True:return last["value"]
        if last.get("failed"):raise RuntimeError(str(last))
        page.wait_for_timeout(250)
    raise TimeoutError(f"{label}: {last}")

def wait_value(page,literal,result,dirty,timeout=240):
    return poll(page,"""async ({literal,result,dirty})=>{
      const q=await window.__compatEvidence.read(),f=q.frame,cv=document.querySelector('#cv'),stage=document.querySelector('#stage'),s=stage.getBoundingClientRect(),r=cv.getBoundingClientRect();
      const failed=q.failed||(document.querySelector('#status')?.textContent==='Failed'?document.querySelector('#overlay')?.textContent:null);
      if(failed)return {ok:false,failed};
      if(!f||f.busy||f.dirty!==dirty||stage.dataset.resizing!=='false'||
         innerWidth!==1200||innerHeight!==850||devicePixelRatio!==1||
         f.densityPixels/f.densityPer!==1||f.width!==Math.round(s.width)||f.height!==Math.round(s.height)||
         cv.width!==f.width||cv.height!==f.height||Math.abs(r.width-s.width)>1||Math.abs(r.height-s.height)>1||
         Math.abs(r.top-s.top)>1||Math.abs(r.left-s.left)>1||
         document.querySelector('#status').textContent!==(dirty?'Modified':'Ready')||!q.texts.some(t=>t.text===String(literal))||!q.texts.some(t=>t.text.includes(String(result))))
        return {ok:false,phase:window.__compatEvidence.events.at(-1),width:f?.width,busy:f?.busy,dirty:f?.dirty,status:document.querySelector('#status')?.textContent,stage:[s.width,s.height],canvas:[cv.width,cv.height],resizing:stage.dataset.resizing};
      return {ok:true,value:{width:f.width,height:f.height,dirty:f.dirty,busy:f.busy,canvas:[cv.width,cv.height],frames:window.__compatEvidence.frames.length,ms:performance.now()}};
    }""",arg={"literal":literal,"result":result,"dirty":dirty},timeout=timeout,label=f"literal {literal}, result {result}, dirty {dirty}")

def export_gid(page):
    with page.expect_download(timeout=30000) as d:page.locator("#export").click()
    assert d.value.suggested_filename=="odd-squares.gid"
    return d.value.path().read_bytes()

def real_math(page,out,expected):
    before=export_gid(page)
    assert before==expected,"Initial exact GID differs from pinned fixture"
    hit=page.evaluate("""async ()=>{
      const q=await window.__compatEvidence.read(),cv=document.querySelector('#cv'),r=cv.getBoundingClientRect();
      const t=q.texts.find(t=>t.text==='10'&&t.x>=0&&t.x<cv.width-5&&t.y>=t.size/2&&t.y<cv.height);
      if(!t)throw Error('Visible math literal absent');
      return {x:r.left+(t.x+3)*r.width/cv.width,y:r.top+(t.y-t.size/2)*r.height/cv.height,frames:window.__compatEvidence.frames.length};
    }""")
    page.mouse.click(hit["x"],hit["y"])
    poll(page,"""async n=>{const q=await window.__compatEvidence.read(),at=q.frame?.inputAt;
      if(q.failed)return {ok:false,failed:q.failed};
      return window.__compatEvidence.frames.length>n&&Array.isArray(at)&&at.length===2?{ok:true,value:at}:{ok:false,inputAt:at??null};
    }""",arg=hit["frames"],timeout=20,label="actual typing anchor")
    page.keyboard.press("Control+a");page.keyboard.type("14");page.keyboard.press("Enter")
    after=wait_value(page,14,455,True,timeout=60)
    page.screenshot(path=str(out/"edited.png"))
    changed=export_gid(page);assert changed!=before and b"0x0e00000000000000" in changed
    page.locator("#cv").focus();page.keyboard.press("Control+z")
    restored=wait_value(page,10,165,False,timeout=60)
    page.screenshot(path=str(out/"undo.png"))
    assert export_gid(page)==before
    return {"verified":True,"after":after,"undo":restored,"initialSha256":hashlib.sha256(before).hexdigest(),"changedSha256":hashlib.sha256(changed).hexdigest(),"exactUndo":True}

def expected_pthread_script(root,manifest,origin):
    # Reconstruct precisely the immutable source's only permitted Blob payload,
    # without executing or changing the production runtime. Fail on source drift.
    import ast,re
    core=(root/"wasm-v1"/manifest["textCore"]["path"]).read_text()
    start="const js='const spec='+args+';'+\n"
    end="\n return URL.createObjectURL(new Blob([js],{type:'text/javascript'}));"
    assert core.count(start)==1 and core.count(end)==1
    body=core.split(start,1)[1].split(end,1)[0]
    chunks=[]
    for line in body.splitlines():
        token=line.strip()
        assert re.fullmatch(r"'(?:[^'\\]|\\.)*'[+;]",token),token
        chunks.append(ast.literal_eval(token[:-1]))
    url=lambda asset:origin+"/wasm-v1/"+asset["path"]
    spec={"core":url(manifest["textCore"]),"glue":url(manifest["script"]),
          "traceChannel":None,"fonts":[{**f,"url":url(f)} for f in manifest["fonts"]]}
    script=("const spec="+json.dumps(spec,separators=(",",":"),ensure_ascii=True)+";"+"".join(chunks)).encode()
    assert len(script)<8192 and b'em-pthread' in script and b'importScripts(spec.glue)' in script
    return script

def audit_pthread_blob(root,manifest,origin,requests,responses):
    expected=expected_pthread_script(root,manifest,origin)
    blob_requests=[(i,r) for i,r in enumerate(requests) if r["url"].startswith("blob:") and r["event"]=="request"]
    assert not any(r["url"].startswith("blob:") and r["event"]=="failed" for r in requests),requests
    # Page worker events do not expose nested workers on WebKit; its importScripts
    # request is typed as xhr. Compare MIME and the exact script length instead,
    # and compare actual body when available. No generic blob-XHR allowlist.
    assert len({r["url"] for _,r in blob_requests})<=1,blob_requests
    assert len(responses)==len(blob_requests),(len(responses),blob_requests)
    if not blob_requests:
        return {"expectedBytes":len(expected),"observed":[]}
    wasm_last=max(i for i,r in enumerate(requests) if r["event"]=="response" and "/runtime/lean-wasm-gzip-" in r["url"])
    library_first=min(i for i,r in enumerate(requests) if r["event"]=="request" and "/runtime/library-gzip-" in r["url"])
    evidence=[]
    for idx,req in blob_requests:
        assert wasm_last<idx<library_first,("Blob outside pthread startup window",req)
        assert req["method"]=="GET" and req["resourceType"] in ("xhr","fetch","script","other"),req
        assert req["url"].startswith("blob:"+origin+"/"),req
    for resp in responses:
        assert resp.status==200 and resp.url in {r["url"] for _,r in blob_requests}
        headers=resp.headers
        mime=headers.get("content-type","").split(";",1)[0].strip().lower()
        assert mime in ("text/javascript","application/javascript"),(resp.url,headers)
        raw_length=headers.get("content-length")
        if raw_length is not None:
            n=int(raw_length)
        else:
            # request.sizes is evaluated only after actual startup/edit/undo;
            # never read the body of an unbounded or unknown-length Blob.
            n=resp.request.sizes()["responseBodySize"]
        assert n==len(expected),("Not the exact small pthread JS length",resp.url,n,len(expected),headers)
        actual=None
        try:
            payload=resp.body()
        except Exception:
            # Some WebKit importScripts responses expose metadata but no body.
            pass
        else:
            assert payload==expected,("Unexpected pthread Blob body",len(payload),len(expected))
            actual=hashlib.sha256(payload).hexdigest()
        evidence.append({"url":resp.url,"mime":mime,"bytes":n,"expectedSha256":hashlib.sha256(expected).hexdigest(),"actualSha256":actual,"startupWindow":True})
    return {"expectedBytes":len(expected),"observed":evidence}

def trial(pw,engine,root,out):
    out.mkdir(parents=True,exist_ok=False)
    manifest=json.loads(next((root/"wasm-v1/runtime").glob("manifest-*.json")).read_text())
    assert manifest["ciHarness"] is False and manifest["wasmInput"]=="verified-bytes"
    server=AuditServer(root);Thread(target=server.serve_forever,daemon=True).start()
    origin=f"http://127.0.0.1:{server.server_port}"
    browser=None;page=None;requests=[];console=[];errors=[];events=[];blob_responses=[]
    result={"version":manifest["version"],"engine":engine,"startupVerified":False,"mathVerified":False}
    try:
        browser=getattr(pw,engine).launch(headless=True)
        result["browserVersion"]=browser.version
        page=browser.new_page(viewport={"width":1200,"height":850},accept_downloads=True)
        page.on("console",lambda m:console.append({"type":m.type,"text":m.text[:600]}))
        page.on("pageerror",lambda e:errors.append(str(e)))
        page.on("worker",lambda w:events.append({"type":"page-worker","url":w.url}))
        page.context.on("request",lambda r:requests.append({"event":"request","url":r.url,"resourceType":r.resource_type,"method":r.method}))
        def on_response(r):
            entry={"event":"response","url":r.url,"status":r.status}
            if r.url.startswith("blob:"):
                entry["headers"]=r.headers
                blob_responses.append(r)
            requests.append(entry)
        page.context.on("response",on_response)
        page.context.on("requestfailed",lambda r:requests.append({"event":"failed","url":r.url,"failure":r.failure,"resourceType":r.resource_type}))
        page.add_init_script("("+OBSERVE+")()")
        start=time.monotonic()
        page.goto(origin+"/wasm-v1/browser-spike/editor.html#odd-squares",wait_until="domcontentloaded",timeout=30000)
        result["capabilities"]=page.evaluate("""()=>({userAgent:navigator.userAgent,secureContext:isSecureContext,isolated:crossOriginIsolated,
            sharedArrayBuffer:typeof SharedArrayBuffer,wasm:typeof WebAssembly,cryptoSubtle:!!crypto.subtle,
            decompressionStream:typeof DecompressionStream,readableStream:typeof ReadableStream,
            fontFace:typeof FontFace,worker:typeof Worker,
            tinySharedMemory:(()=>{try{return new WebAssembly.Memory({initial:1,maximum:2,shared:true}).buffer instanceof SharedArrayBuffer}catch(e){return String(e)}})()})""")
        assert result["capabilities"]["isolated"] and result["capabilities"]["sharedArrayBuffer"]=="function",result["capabilities"]
        result["initialFrame"]=wait_value(page,10,165,False)
        result["startupMs"]=round((time.monotonic()-start)*1000,1);result["startupVerified"]=True
        assert not page.evaluate("!!window.editor"),"Not production editor"
        page.screenshot(path=str(out/"before.png"))
        fixture=next(f for f in manifest["fixtures"] if f["id"]=="odd-squares")
        result["math"]=real_math(page,out,(root/"wasm-v1"/fixture["path"]).read_bytes());result["mathVerified"]=True
        assert not errors,errors
        assert all(r["url"].startswith((origin+"/","blob:","data:")) for r in requests),requests
        # The exact production glue resolves this URL but standard byte
        # input must bypass network loading of the Wasm binary.
        assert not any("verified-wasm-bytes-only.wasm" in r["url"] for r in requests), requests
        assert not any("verified-wasm-bytes-only.wasm" in r["path"] for r in server.audit),server.audit
        result["pthreadBlobAudit"]=audit_pthread_blob(root,manifest,origin,requests,blob_responses)
        assert not any("wasm streaming compile failed" in c["text"].lower() or "too much data buffered" in c["text"].lower() for c in console),console
        phases=page.evaluate("window.__compatEvidence.phases")
        expected=["checking-isolation","preparing-runtime","wasm-verified","browser-text-bootstrap","runtime-script-executing","runtime-initialized","loading-modules","initializing-lean","editor-ready"]
        assert all(x in phases for x in expected),phases
        assert [phases.index(x) for x in expected]==sorted(phases.index(x) for x in expected),phases
        for desc in manifest["wasmGzip"]["parts"]+manifest["modules"]["parts"]:
            asset="/wasm-v1/"+desc["path"]
            records=[r for r in server.audit if r["path"]==asset]
            assert any(r.get("status")==200 and r.get("bytesServed")==desc["bytes"] for r in records),(desc,records)
        result["verifiedByteNetworkAudit"]=True
        result["phaseOrder"]=phases
    except Exception as e:
        result["error"]=str(e);result["trace"]=traceback.format_exc()
        if page:
            try:page.screenshot(path=str(out/"failure.png"),timeout=5000)
            except Exception:pass
    finally:
        if page:
            try:result["workerEvents"]=page.evaluate("window.__compatEvidence?.events||[]")
            except Exception:pass
            try:result["visibleStatus"]=page.locator("#status").inner_text(timeout=3000);result["overlay"]=page.locator("#overlay").text_content(timeout=3000)
            except Exception:pass
        if browser:browser.close()
        server.shutdown();server.server_close()
        result.update(requests=requests,serverAudit=server.audit,console=console[-400:],pageErrors=errors,workers=events)
        result["verified"]=result["startupVerified"] and result["mathVerified"] and result.get("verifiedByteNetworkAudit") is True and not errors and "error" not in result
        (out/"evidence.json").write_text(json.dumps(result,indent=2))
        print(json.dumps({k:result[k] for k in ("version","engine","browserVersion","startupVerified","mathVerified","verified","startupMs","error","visibleStatus") if k in result},indent=2),flush=True)
    return result

p=argparse.ArgumentParser(description=__doc__)
p.add_argument("--browser",choices=("webkit","chromium"),required=True)
p.add_argument("--release",type=Path,required=True)
p.add_argument("--out",type=Path,required=True)
a=p.parse_args();a.out.mkdir(parents=True,exist_ok=False)
with sync_playwright() as pw:
    exact=trial(pw,a.browser,a.release.resolve(),a.out/"production")
summary={"engine":a.browser,"standardBytesVerified":exact["verified"],"verified":exact["verified"]}
(a.out/"summary.json").write_text(json.dumps(summary,indent=2))
print(json.dumps(summary,indent=2),flush=True)
raise SystemExit(0 if summary["verified"] else 1)
