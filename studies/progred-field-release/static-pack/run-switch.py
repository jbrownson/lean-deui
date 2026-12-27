#!/usr/bin/env python3
"""Opt-in production live Worker switch study. Real pointer/key/downloads only."""
from http.server import SimpleHTTPRequestHandler,ThreadingHTTPServer
from threading import Thread
from pathlib import Path
import argparse,hashlib,json,os,time,traceback
from urllib.parse import urlsplit
from playwright.sync_api import sync_playwright

p=argparse.ArgumentParser()
p.add_argument("dist",type=Path);p.add_argument("out",type=Path);a=p.parse_args()
root=a.dist.resolve();out=a.out.resolve();out.mkdir(parents=True,exist_ok=False)
manifest=json.loads(next((root/"wasm-v1/runtime").glob("manifest-*.json")).read_text())
assert manifest["ciHarness"] is False and manifest["profile"]=="current" and manifest["sourceReader"] is True and manifest["liveSwitch"] is True
assert manifest["textBackend"]=="browser" and manifest["wasmInput"]=="verified-bytes"
audit=[]
class H(SimpleHTTPRequestHandler):
    def __init__(self,*a,**kw):super().__init__(*a,directory=str(root),**kw)
    def do_GET(self):
        audit.append(urlsplit(self.path).path);super().do_GET()
    def end_headers(self):
        self.send_header("Cross-Origin-Opener-Policy","same-origin")
        self.send_header("Cross-Origin-Embedder-Policy","require-corp")
        self.send_header("Cross-Origin-Resource-Policy","same-origin")
        self.send_header("Cache-Control","no-store")
        super().end_headers()
    def log_message(self,*args):pass
server=ThreadingHTTPServer(("127.0.0.1",0),H);Thread(target=server.serve_forever,daemon=True).start()
origin=f"http://127.0.0.1:{server.server_port}"

# Passive actual worker protocol observer, no model events or test hooks.
# A reload destroys this page's observer, which itself makes reuse fail.
OBSERVE="""() => {
 const Native=window.Worker,q={workers:0,results:[],events:[],next:0,frame:null,held:null,gen:0,fixture:null,resets:[],failure:null};
 window.Worker=class extends Native{
  constructor(...args){
   super(...args);q.workers++;
   this.addEventListener('message',({data:m})=>{
    if(m.type==='error'||m.type==='result'&&!m.success){q.failure=m.data||m.error;}
    if(m.type==='ready'||m.type==='phase')q.events.push({type:m.type,phase:m.phase,ms:performance.now(),liveSwitch:m.liveSwitch});
    if(m.type==='result'&&m.success){
     const r=m.packets?.at(-1);if(r?.packet)q.results.push({r,gen:m.documentGeneration,fixture:m.fixture,ms:performance.now()});
    }
   });
  }
 };
 function gather(s,x=0,y=0,ts=[],shapes=[]){
  if(s[0]==='group'||s[0]==='clip')for(const c of s[3])gather(c,x+s[1],y+s[2],ts,shapes);
  else if(s[0]==='shape'){const t=s[1];shapes.push({shape:t,x,y});if(t[0]==='text')ts.push({text:t[6],x:x+t[1],y:y+t[2],font:t[3],size:t[4]});}
  return {ts,shapes};
 }
 q.read=async()=>{
  if(q.next<q.results.length){
   const {applyPacket}=await import(new URL('./scene.mjs',location.href));
   for(;q.next<q.results.length;q.next++){
    const e=q.results[q.next];
    if(e.gen!==q.gen){
     if(e.gen!==q.gen+1||e.r.packet[0]!=='reset')throw Error('New generation without exact reset');
     q.resets.push({fixture:e.fixture,generation:e.gen,ms:e.ms});
    }else if(e.fixture!==q.fixture)throw Error('Fixture changed without new generation');
    q.gen=e.gen;q.fixture=e.fixture;q.frame=e.r;q.held=applyPacket(q.held,e.r.packet);
   }
  }
  const {ts,shapes}=q.held?gather(q.held.scene):{ts:[],shapes:[]};
  return {frame:q.frame,fixture:q.fixture,generation:q.gen,texts:ts,shapes,failed:q.failure};
 };
 window.__switchEvidence=q;
}"""

def poll(page,expr,arg=None,timeout=120,label="state"):
    deadline=time.monotonic()+timeout;last=None
    while time.monotonic()<deadline:
        last=page.evaluate(expr,arg)
        if last.get("ok") is True:return last["value"]
        if last.get("failed"):raise RuntimeError(str(last))
        page.wait_for_timeout(150)
    raise AssertionError(f"{label}: {last}")

def wait_fixture(page,slug,gen,need,dirty=False,absent=None,timeout=180):
    return poll(page,"""async ({slug,gen,need,dirty,absent})=>{
      const q=await window.__switchEvidence.read(),f=q.frame,cv=document.querySelector('#cv'),stage=document.querySelector('#stage'),r=stage.getBoundingClientRect(),c=cv.getBoundingClientRect();
      if(q.failed)return {ok:false,failed:q.failed};
      const status=document.querySelector('#status').textContent;
      if(status==='Failed')return {ok:false,failed:document.querySelector('#overlay').textContent};
      const words=q.texts.map(t=>t.text).join(' ').replace(/\s+/g,' ');
      const snapshot={fixture:q.fixture,generation:q.generation,busy:f?.busy,dirty:f?.dirty,width:f?.width,height:f?.height,density:f?f.densityPixels/f.densityPer:null,status,stage:[r.width,r.height],frameCount:window.__switchEvidence.results.length,ms:performance.now(),timeOrigin:performance.timeOrigin,field:f?.field};
      if(!f||q.fixture!==slug||q.generation!==gen||f.busy||f.dirty!==dirty||!f.slim||stage.dataset.resizing!=='false'||status!==(dirty?'Modified':'Ready'))return {ok:false,snapshot};
      if(document.querySelector('#document').value!==slug||document.querySelector('#document').disabled||location.hash!=='#'+slug)return {ok:false,snapshot,selector:document.querySelector('#document').value};
      if(f.densityPixels/f.densityPer!==1||f.width!==Math.round(r.width)||f.height!==Math.round(r.height)||cv.width!==f.width||cv.height!==f.height||Math.abs(c.width-r.width)>1||Math.abs(c.height-r.height)>1||Math.abs(c.top-r.top)>1)return {ok:false,snapshot};
      if(!f.field||f.field.backend!=='exact-f64'||!f.field.session||(f.progressive||[]).length||
        (slug==='fidget-cube'&&f.field.accepted<=0)||(slug==='woven-orb'&&(f.field.accepted!==0||f.field.failed<=0)))return {ok:false,snapshot};
      if(!need.every(t=>words.includes(t))||absent.some(t=>words.includes(t)))return {ok:false,snapshot,words:words.slice(0,600)};
      return {ok:true,value:snapshot};
    }""",{"slug":slug,"gen":gen,"need":need,"dirty":dirty,"absent":absent or []},timeout,label=f"{slug} generation {gen} dirty={dirty}")

def export(page,source=False):
    with page.expect_download(timeout=60000) as d:page.locator("#export-lean" if source else "#export").click()
    return d.value.suggested_filename,d.value.path().read_bytes()

def hit(page,kind):
    pos=page.evaluate("""async kind=>{
      const q=await window.__switchEvidence.read(),f=q.frame,cv=document.querySelector('#cv'),r=cv.getBoundingClientRect();
      const ts=q.texts.filter(t=>t.x>=0&&t.y>=t.size/2&&t.x<f.width&&t.y<f.height);
      let x,y;
      if(kind==='math'||kind==='cad'){
       let t;
       if(kind==='math')t=ts.find(t=>t.text==='10');
       else{const name=ts.find(t=>t.text==='knurl density');if(name)t=ts.filter(t=>t.text==='5'&&t.x>=name.x&&Math.abs(t.y-name.y)<2).sort((a,b)=>a.x-b.x)[0];}
       if(!t)throw Error('Visible numeric literal absent');x=t.x+3;y=t.y-t.size/2;
      }else if(kind==='nonogram'){
       const colors=new Set([0x355762,0xe3e9e8,0xffffff]);
       const tiles=q.shapes.filter(({shape})=>shape[0]==='fill'&&colors.has(shape[2])).map(({shape,x,y})=>{
        const xs=[],ys=[];for(const seg of shape[1])for(let i=1;i<seg.length;i+=2){xs.push(seg[i]+x);ys.push(seg[i+1]+y);}
        return {color:shape[2],b:[Math.min(...xs),Math.min(...ys),Math.max(...xs),Math.max(...ys)]};
       }).filter(t=>t.b[2]-t.b[0]===30&&t.b[3]-t.b[1]===30).sort((a,b)=>a.b[1]-b.b[1]||a.b[0]-b.b[0]);
       if(tiles.length!==49||tiles[0].color!==0x355762)throw Error('Actual default board absent');
       const b=tiles[0].b;x=(b[0]+b[2])/2;y=(b[1]+b[3])/2;
      }else{
       const h=ts.find(t=>t.text.trim()==='Module imports');
       const title=h&&ts.filter(t=>t.text.trim()==='Syntax tree / editable source'&&t.y>h.y).sort((a,b)=>a.y-b.y)[0];
       const glyph=kind==='expand'?'▸':'▾';
       const t=title&&ts.filter(t=>t.text.trim()===glyph&&Math.abs(t.y-title.y)<2&&t.x<title.x).sort((a,b)=>b.x-a.x)[0];
       if(!t)throw Error('Visible disclosure absent '+glyph);x=t.x+3;y=t.y-t.size/2;
      }
      if(x<0||y<0||x>=f.width||y>=f.height)throw Error('Target outside actual frame');
      return {x:r.left+x*r.width/cv.width,y:r.top+y*r.height/cv.height,frames:window.__switchEvidence.results.length};
    }""",kind)
    page.mouse.click(pos["x"],pos["y"])
    if kind in ("math","cad"):
        poll(page,"""async n=>{const q=await window.__switchEvidence.read(),at=q.frame?.inputAt;
         if(q.failed)return {ok:false,failed:q.failed};
         return window.__switchEvidence.results.length>n&&Array.isArray(at)&&at.length===2?{ok:true,value:at}:{ok:false,inputAt:at??null};
        }""",pos["frames"],20,"actual selected typing anchor")

def typed(page,kind,text):
    hit(page,kind);page.keyboard.press("Control+a");page.keyboard.type(text);page.keyboard.press("Enter")

def undo(page):
    page.locator("#cv").focus();page.keyboard.press("Control+z")

def switch_to(page,slug,gen,need,dialogs,discard=None):
    t=page.evaluate("performance.now()")
    if discard is not None:
        def confirm(d):
            assert d.type=="confirm" and "Discard edits in this document?" in d.message
            dialogs.append({"accepted":discard,"text":d.message})
            d.accept() if discard else d.dismiss()
        page.once("dialog",confirm)
    page.locator("#document").select_option(slug)
    if discard is False:return None
    r=wait_fixture(page,slug,gen,need)
    resets=page.evaluate("window.__switchEvidence.resets")
    assert resets[-1]["fixture"]==slug and resets[-1]["generation"]==gen
    return {"firstResetMs":round(resets[-1]["ms"]-t,1),"settledMs":round(r["ms"]-t,1),"frame":r}

def runtime_requests():
    field_paths={"/wasm-v1/"+v["path"] for v in manifest["fieldAssets"].values() if isinstance(v,dict) and "path" in v}
    return [x for x in audit if x.startswith("/wasm-v1/runtime/") and "/fixture-" not in x and x not in field_paths]

results={"verified":False,"releaseVersion":manifest["version"],"switches":[],"dialogs":[]}
try:
 with sync_playwright() as pw:
    browser=pw.chromium.launch(executable_path=os.getenv("CHROMIUM",pw.chromium.executable_path),headless=True,args=["--no-sandbox","--disable-dev-shm-usage"])
    page=browser.new_page(viewport={"width":1440,"height":1900},device_scale_factor=1,accept_downloads=True)
    errors=[];page.on("pageerror",lambda e:errors.append(str(e)))
    page.add_init_script("("+OBSERVE+")()")
    try:
        page.goto(origin+"/wasm-v1/browser-spike/editor.html#odd-squares")
        assert page.evaluate("crossOriginIsolated&&typeof SharedArrayBuffer==='function'&&!window.editor")
        initial=wait_fixture(page,"odd-squares",1,["165"]);results["coldSettledMs"]=initial["ms"];origin_time=initial["timeOrigin"]
        events=page.evaluate("window.__switchEvidence.events")
        results["coldRuntimeReadyMs"]=next(e["ms"] for e in events if e["type"]=="ready" and e["liveSwitch"])
        original_runtime=runtime_requests()
        _,math=export(page);typed(page,"math","14");wait_fixture(page,"odd-squares",1,["455"],True)
        _,changed=export(page);assert changed!=math and b"0x0e00000000000000" in changed
        # Decline real dirty guard, preserve old canonical document and session.
        switch_to(page,"nonogram",2,[],results["dialogs"],False)
        wait_fixture(page,"odd-squares",1,["455"],True);assert export(page)[1]==changed
        # The accepted dirty discard must open a fresh model, not carry undo.
        results["switches"].append(switch_to(page,"nonogram",2,["Complete lines: 1 / 14","Contradictions: 0"],results["dialogs"],True))
        _,ng=export(page);undo(page);wait_fixture(page,"nonogram",2,["Contradictions: 0"]);assert export(page)[1]==ng
        hit(page,"nonogram");wait_fixture(page,"nonogram",2,["Complete lines: 0 / 14","Contradictions: 1"],True);assert export(page)[1]!=ng
        page.screenshot(path=str(out/"nonogram-edited.png"));undo(page);wait_fixture(page,"nonogram",2,["Contradictions: 0"]);assert export(page)[1]==ng
        results["switches"].append(switch_to(page,"editor-source",3,["Module imports","Syntax tree / editable source"],results["dialogs"]))
        assert page.locator("#source-note").is_visible() and page.locator("#export-lean").is_visible()
        _,sg=export(page);wait_fixture(page,"editor-source",3,["Module imports"],absent=["Lean.Parser.Module.header"])
        hit(page,"expand");wait_fixture(page,"editor-source",3,["Lean.Parser.Module.header"]);page.screenshot(path=str(out/"source-open.png"))
        hit(page,"collapse");wait_fixture(page,"editor-source",3,["Module imports"],absent=["Lean.Parser.Module.header"]);assert export(page)[1]==sg
        name,lean=export(page,True);assert name=="Toolpaths.lean" and len(lean)==4787
        assert hashlib.sha1(b"blob "+str(len(lean)).encode()+b"\0"+lean).hexdigest()=="a4c678fa67a75296bba980d3bfe15b0cbe60b38f"
        results["switches"].append(switch_to(page,"fidget-cube",4,["18 diagonal passes","knurl density","Exact F64 · browser kernel"],results["dialogs"]))
        assert page.locator("#renderer").input_value()=="exact-f64" and page.locator("#renderer").is_visible()
        assert not page.locator("#source-note").is_visible() and not page.locator("#export-lean").is_visible()
        _,cad=export(page);typed(page,"cad","8");wait_fixture(page,"fidget-cube",4,["30 diagonal passes","Exact F64 · browser kernel"],True,timeout=180);assert export(page)[1]!=cad
        page.screenshot(path=str(out/"cad-edited.png"));undo(page);wait_fixture(page,"fidget-cube",4,["18 diagonal passes","Exact F64 · browser kernel"],timeout=180);assert export(page)[1]==cad
        results["switches"].append(switch_to(page,"woven-orb",5,["Pure Lean fallback"],results["dialogs"]))
        assert page.locator("#renderer").input_value()=="exact-f64" and page.locator("#renderer-note").inner_text()=="Exact Lean fallback for this field"
        page.screenshot(path=str(out/"orb-fallback.png"))
        results["switches"].append(switch_to(page,"odd-squares",6,["165"],results["dialogs"]))
        assert not page.locator("#renderer").is_visible()
        assert export(page)[1]==math,"Discarded math leaked across documents"
        undo(page);wait_fixture(page,"odd-squares",6,["165"]);assert export(page)[1]==math,"Old undo history leaked"
        observer=page.evaluate("""()=>({workers:window.__switchEvidence.workers,resets:window.__switchEvidence.resets,events:window.__switchEvidence.events,timeOrigin:performance.timeOrigin})""")
        assert observer["workers"]==1 and observer["timeOrigin"]==origin_time,observer
        assert [r["fixture"] for r in observer["resets"]]==["odd-squares","nonogram","editor-source","fidget-cube","woven-orb","odd-squares"],observer
        assert len([e for e in observer["events"] if e["type"]=="ready"])==1,observer
        assert runtime_requests()==original_runtime,"Runtime assets downloaded again across idle switches"
        sessions=[initial["field"]["session"]]+[v["frame"]["field"]["session"] for v in results["switches"]]
        assert len(set(sessions))==len(sessions),("Mailbox session leaked across documents",sessions)
        results["freshFieldSessions"]=sessions
        assert [d["accepted"] for d in results["dialogs"]]==[False,True],results
        assert not errors,errors
        results.update(verified=True,oneWorker=True,oneRuntimeReady=True,noRuntimeRedownload=True,exactFreshMath=True,sourceBytes=len(lean),observer=observer)
    finally:
        browser.close()
except Exception:
    results["error"]=traceback.format_exc();raise
finally:
    results["serverPaths"]=audit
    (out/"switch-evidence.json").write_text(json.dumps(results,indent=2))
    print(json.dumps(results,indent=2),flush=True)
    server.shutdown();server.server_close()
