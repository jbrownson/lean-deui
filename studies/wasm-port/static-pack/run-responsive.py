#!/usr/bin/env python3
"""Physical responsive QA of *production* static editor; no CI model hooks.

Observe actual Worker result packets (never send model events), use real DOM
pointer/keyboard/input buttons and actual Export downloads. One browser
session is resized from laptop to narrow DPR2, preserving the document.
"""
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from threading import Thread
from playwright.sync_api import sync_playwright
import argparse, base64, hashlib, json, os, struct, time

p=argparse.ArgumentParser()
p.add_argument("dist",type=Path)
p.add_argument("out",type=Path)
args=p.parse_args()
root=args.dist.resolve()
out=args.out.resolve()
out.mkdir(parents=True,exist_ok=False)
manifest=json.loads(next((root/"wasm-v1/runtime").glob("manifest-*.json")).read_text())
assert manifest["ciHarness"] is False and manifest["profile"]=="current" and manifest["textBackend"]=="browser"
assert manifest.get("wasmInput")=="verified-bytes"

class H(SimpleHTTPRequestHandler):
    def __init__(self,*a,**kw):super().__init__(*a,directory=str(root),**kw)
    def end_headers(self):
        self.send_header("Cross-Origin-Opener-Policy","same-origin")
        self.send_header("Cross-Origin-Embedder-Policy","require-corp")
        self.send_header("Cross-Origin-Resource-Policy","same-origin")
        self.send_header("Cache-Control","no-store")
        super().end_headers()
    def log_message(self,*args):pass

server=ThreadingHTTPServer(("127.0.0.1",0),H)
Thread(target=server.serve_forever,daemon=True).start()
origin=f"http://127.0.0.1:{server.server_port}"
results={"verified":False,"production":True,"releaseVersion":manifest["version"]}

# Passive diagnostic observer installed only by Playwright. It clones real
# result packets and uses the repository's actual scene protocol decoder.
# It does not call the worker, set selection, synthesize a document or edit.
OBSERVE="""() => {
 const Native=window.Worker,q={frames:[],held:null,next:0,frame:null,failed:null};
 window.Worker=class extends Native {
  constructor(...args){
   super(...args);
   this.addEventListener('message',({data:m})=>{
    if(m.type==='error')q.failed=m.data;
    if(m.type==='result'&&!m.success)q.failed=m.error||'Failed worker call';
    if(m.type==='result'&&m.success){
     const r=m.packets?.at(-1);
     if(r?.packet)q.frames.push(r);
    }
   });
  }
 };
 function texts(s,x=0,y=0,out=[]){
  if(s[0]==='group'||s[0]==='clip')for(const c of s[3])texts(c,x+s[1],y+s[2],out);
  else if(s[0]==='shape'&&s[1][0]==='text'){const t=s[1];out.push({text:t[6],x:x+t[1],y:y+t[2],size:t[4]});}
  return out;
 }
 q.read=async()=>{
  const {applyPacket}=await import(new URL('./scene.mjs',location.href));
  for(;q.next<q.frames.length;q.next++){
   q.frame=q.frames[q.next];q.held=applyPacket(q.held,q.frame.packet);
  }
  return {frame:q.frame,texts:q.held?texts(q.held.scene):[],failed:q.failed};
 };
 window.__responsiveEvidence=q;
}"""

def poll_evaluate(page, predicate, arg=None, timeout=120, label="editor state"):
    """Await actual evaluated JS values; an async predicate Promise is not truthy evidence."""
    deadline=time.monotonic()+timeout
    last=None
    while time.monotonic()<deadline:
        # Playwright Page.evaluate resolves a returned Promise. Do not use
        # wait_for_function here: its polling saw the Promise before its value.
        # JS exceptions (including worker failure) propagate immediately.
        last=page.evaluate(predicate,arg)
        if isinstance(last,dict) and last.get("ok") is True:
            return last["value"]
        page.wait_for_timeout(200)
    raise AssertionError(f"Timed out waiting for {label}; last observed state: {last}")

def wait_frame(page, width, height, density, literal=10, result=165, dirty=False):
    # Browser width/height are CSS bounds. Validate actual Lean returned
    # device-pixel width/height and Density, not a CSS scale on a fixed image.
    # Return the verified snapshot atomically with the successful predicate.
    return poll_evaluate(page,"""async ({width,height,density,literal,result,dirty})=>{
        const q=await window.__responsiveEvidence.read();
        if(q.failed)throw Error(q.failed);
        const cv=document.querySelector('#cv'),stage=document.querySelector('#stage');
        const r=cv.getBoundingClientRect(),s=stage.getBoundingClientRect(),f=q.frame;
        const snapshot={width:f?.width??null,height:f?.height??null,density:f?f.densityPixels/f.densityPer:null,
                cssWidth:r.width,cssHeight:r.height,top:r.top,status:document.querySelector('#status').textContent,
                viewport:[innerWidth,innerHeight],frames:window.__responsiveEvidence.frames.length};
        const no=reason=>({ok:false,reason,snapshot,devicePixelRatio,stage:[s.width,s.height,s.top,s.left],canvas:[cv.width,cv.height,r.left],resizing:stage.dataset.resizing,busy:f?.busy??null,dirty:f?.dirty??null});
        if(snapshot.status==='Failed')throw Error(document.querySelector('#overlay').textContent||'Editor failed');
        if(!f||f.busy||f.dirty!==dirty||stage.dataset.resizing!=='false')return no('frame not settled');
        if(innerWidth!==width||innerHeight!==height||devicePixelRatio!==density)return no('viewport or DPR mismatch');
        if(f.densityPixels/f.densityPer!==density||f.width!==Math.round(s.width*density)||f.height!==Math.round(s.height*density))return no('Lean dimensions or density mismatch');
        if(cv.width!==f.width||cv.height!==f.height||Math.abs(r.width-s.width)>1||Math.abs(r.height-s.height)>1||Math.abs(r.top-s.top)>1||Math.abs(r.left-s.left)>1)return no('canvas/stage geometry mismatch');
        if(snapshot.status!==(dirty?'Modified':'Ready'))return no('status mismatch');
        if(!q.texts.some(t=>t.text===String(literal))||!q.texts.some(t=>t.text.includes(String(result))))return no('projected literal/result mismatch');
        return {ok:true,value:snapshot};
    }""",arg={"width":width,"height":height,"density":density,"literal":literal,"result":result,"dirty":dirty},
    timeout=120,label=f"{width}x{height} DPR{density} literal={literal} result={result} dirty={dirty}")

def export_gid(page):
    # Actual native DOM Export button, exact bytes returned by the download.
    with page.expect_download(timeout=90000) as d:
        page.locator("#export").click()
    assert d.value.suggested_filename=="odd-squares.gid"
    return d.value.path().read_bytes()

def check_controls(page,width,height,narrow):
    for sel in ("#document","#export")+(("#type",) if narrow else ()):
        box=page.locator(sel).bounding_box()
        assert box and box["x"]>=0 and box["y"]>=0 and box["x"]+box["width"]<=width+1 and box["y"]+box["height"]<=height, (sel,box)
        assert page.locator(sel).is_enabled()
        if narrow:assert box["height"]>=43, (sel,box)
    assert page.locator("#document").input_value()=="odd-squares"
    assert not page.locator("#export-lean").is_visible()
    assert not page.evaluate("!!window.editor"), "Production test API leaked"

def hit_literal(page,touch=None):
    hit=page.evaluate("""async ()=>{
      const q=await window.__responsiveEvidence.read(),cv=document.querySelector('#cv'),r=cv.getBoundingClientRect();
      const t=q.texts.find(t=>t.text==='10'&&t.x>=0&&t.x<cv.width-5&&t.y>=t.size/2&&t.y<cv.height);
      if(!t)throw Error('Math literal not visible in actual viewport');
      return {x:r.left+(t.x+3)*r.width/cv.width,y:r.top+(t.y-t.size/2)*r.height/cv.height};
    }""")
    if touch:
        touch.send("Input.dispatchTouchEvent",{"type":"touchStart","touchPoints":[{"x":hit["x"],"y":hit["y"]}]})
        touch.send("Input.dispatchTouchEvent",{"type":"touchEnd","touchPoints":[]})
    else:page.mouse.click(hit["x"],hit["y"])

def assert_viewport(page,width,height,density,stage):
    observed=page.evaluate("()=>[innerWidth,innerHeight,devicePixelRatio]")
    assert observed==[width,height,density], (stage,observed,[width,height,density])

def capture(page,path,width,height,density,cdp=None):
    # Playwright owns its own emulation state. Its screenshot path may
    # restore the tracked desktop device metrics after raw CDP overrides.
    # For the emulated narrow viewport capture the actual surface directly.
    assert_viewport(page,width,height,density,"before capture")
    if cdp is None:
        page.screenshot(path=str(path))
    else:
        data=base64.b64decode(cdp.send("Page.captureScreenshot",{
            "format":"png","fromSurface":True,"captureBeyondViewport":False
        })["data"],validate=True)
        assert data[:8]==b"\x89PNG\r\n\x1a\n" and data[12:16]==b"IHDR","Invalid CDP screenshot"
        print("narrow screenshot",path.name,struct.unpack(">II",data[16:24]),flush=True)
        path.write_bytes(data)
    assert_viewport(page,width,height,density,"after capture")

def edit_undo(page,name,width,height,density,narrow,expected,touch=None):
    before=wait_frame(page,width,height,density)
    check_controls(page,width,height,narrow)
    capture(page,out/(name+"-before.png"),width,height,density,touch)
    initial=export_gid(page)
    assert initial==expected,"Resize changed the canonical GID"
    assert_viewport(page,width,height,density,"after initial export")
    frames_before=page.evaluate("window.__responsiveEvidence.frames.length")
    hit_literal(page,touch)
    if narrow:
        page.get_by_role("button",name="Open keyboard").click()
        assert page.locator("#keyboard-input").evaluate("(el)=>document.activeElement===el")
    # Selection is real: the editor places its typing anchor into the frame.
    poll_evaluate(page,"""async before=>{
        const q=await window.__responsiveEvidence.read();
        if(q.failed)throw Error(q.failed);
        const frames=window.__responsiveEvidence.frames.length,at=q.frame?.inputAt;
        if(frames>before&&Array.isArray(at)&&at.length===2&&at.every(Number.isFinite))
            return {ok:true,value:at};
        return {ok:false,frames,before,inputAt:at??null};
    }""",arg=frames_before,timeout=15,label="actual typing anchor after physical selection")
    assert_viewport(page,width,height,density,"after physical selection and keyboard focus")
    page.keyboard.press("Control+a")
    if narrow:page.keyboard.insert_text("14")  # actual native DOM textarea input
    else:page.keyboard.type("14")
    page.keyboard.press("Enter")
    assert_viewport(page,width,height,density,"after actual edit input")
    edited=wait_frame(page,width,height,density,14,455,True)
    assert abs(edited["cssHeight"]-before["cssHeight"])<1, ("status changed stage layout",before,edited)
    capture(page,out/(name+"-edited.png"),width,height,density,touch)
    changed=export_gid(page)
    assert changed!=initial and b"0x0e00000000000000" in changed
    assert_viewport(page,width,height,density,"after edited export")
    # Export took keyboard focus; return focus to the real editor transport.
    if narrow:page.get_by_role("button",name="Open keyboard").click()
    else:page.locator("#cv").focus()
    assert_viewport(page,width,height,density,"before physical undo")
    page.keyboard.press("Control+z")
    restored=wait_frame(page,width,height,density)
    assert abs(restored["cssHeight"]-before["cssHeight"])<1, ("undo status changed stage layout",before,restored)
    capture(page,out/(name+"-undo.png"),width,height,density,touch)
    assert export_gid(page)==initial,"Actual undo did not restore exact GID"
    assert_viewport(page,width,height,density,"after restored export")
    final=wait_frame(page,width,height,density)
    assert abs(final["cssHeight"]-before["cssHeight"])<1, ("export focus changed stage layout",before,final)
    return {"before":before,"edited":edited,"undo":restored,"exactUndo":True,
        "initialSha256":hashlib.sha256(initial).hexdigest(),"changedSha256":hashlib.sha256(changed).hexdigest()}

try:
 with sync_playwright() as pw:
    exe=os.getenv("CHROMIUM",pw.chromium.executable_path)
    browser=pw.chromium.launch(executable_path=exe,headless=True,args=["--no-sandbox","--disable-dev-shm-usage"])
    page=browser.new_page(viewport={"width":1200,"height":850},device_scale_factor=1,accept_downloads=True)
    errors=[];requests=[]
    page.on("pageerror",lambda e:errors.append(str(e)))
    page.on("console",lambda m:print("console",m.type,m.text[:160],flush=True))
    page.context.on("request",lambda r:requests.append(r.url))
    page.add_init_script("(" + OBSERVE + ")()")
    try:
        page.goto(origin+"/wasm-v1/browser-spike/editor.html#odd-squares")
        assert page.evaluate("crossOriginIsolated && typeof SharedArrayBuffer==='function'")
        wait_frame(page,1200,850,1)
        initial=export_gid(page)
        results["desktop"]=edit_undo(page,"responsive-desktop",1200,850,1,False,initial)
        # Same live worker, real changed browser viewport and pixel density.
        # The mobile textarea remains a native DOM control, not a fake input.
        # Synchronize Playwright's tracked CSS viewport before overriding actual DPR/mobile metrics.
        page.set_viewport_size({"width":390,"height":844})
        cdp=page.context.new_cdp_session(page)
        cdp.send("Emulation.setDeviceMetricsOverride",{"width":390,"height":844,"deviceScaleFactor":2,"mobile":True,"screenWidth":390,"screenHeight":844})
        cdp.send("Emulation.setTouchEmulationEnabled",{"enabled":True,"maxTouchPoints":1})
        results["narrow"]=edit_undo(page,"responsive-narrow",390,844,2,True,initial,cdp)
        assert not errors,errors
        assert all(u.startswith(origin+"/") or u.startswith("blob:") or u.startswith("data:") for u in requests),requests
        assert not any("/runtime/verified-wasm-bytes-only.wasm" in u for u in requests),"Wasm input unexpectedly fetched raw URL"
        results["verifiedByteInput"]=True
        results["verified"]=True
    finally:
        browser.close()
finally:
    server.shutdown();server.server_close()
    (out/"responsive-evidence.json").write_text(json.dumps(results,indent=2))
    print(json.dumps(results,indent=2),flush=True)
