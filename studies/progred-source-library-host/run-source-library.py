#!/usr/bin/env python3
"""Harness-free acceptance of optional actual source snapshots.
The passive observer records real Worker requests/replies, never posts a test
operation. All document switches, navigation, exports and edits use DOM input.
"""
import argparse,hashlib,json,time,traceback
from pathlib import Path
from http.server import SimpleHTTPRequestHandler,ThreadingHTTPServer
from threading import Thread
from urllib.parse import urlsplit
from playwright.sync_api import sync_playwright
p=argparse.ArgumentParser();p.add_argument("dist",type=Path);p.add_argument("out",type=Path);p.add_argument("--engine",choices=("chromium","webkit"),default="chromium");a=p.parse_args()
root=a.dist.resolve();out=a.out.resolve();out.mkdir(parents=True,exist_ok=False)
manifest=json.loads(next((root/"wasm-v1/runtime").glob("manifest-*.json")).read_bytes())
assert manifest["ciHarness"] is False and manifest["liveSwitch"] and manifest["sourceLibrary"]["gidLayout"]=="compact"
modules={r["id"]:r for r in manifest["sourceLibrary"]["modules"]}
assert len(modules)==3
paths={f["id"]:"/wasm-v1/"+f["path"] for f in manifest["fixtures"]}
column_path="/wasm-v1/"+manifest["columnAsset"]["path"] if manifest.get("columnPreview") else None
lazy_paths={"/wasm-v1/"+d["path"] for d in manifest.get("fieldAssets",{}).values()}
if manifest.get("idealAsset"):lazy_paths.add("/wasm-v1/"+manifest["idealAsset"]["path"])
if column_path:lazy_paths.add(column_path)
def runtime_downloads():return [x for x in requests if "/runtime/" in x and x not in paths.values() and x not in lazy_paths]
requests=[]
class H(SimpleHTTPRequestHandler):
 def __init__(self,*args,**kwargs):super().__init__(*args,directory=str(root),**kwargs)
 def do_GET(self):requests.append(urlsplit(self.path).path);super().do_GET()
 def end_headers(self):
  self.send_header("Cross-Origin-Opener-Policy","same-origin");self.send_header("Cross-Origin-Embedder-Policy","require-corp");self.send_header("Cross-Origin-Resource-Policy","same-origin");self.send_header("Cache-Control","no-store");super().end_headers()
 def log_message(self,*args):pass
server=ThreadingHTTPServer(("127.0.0.1",0),H);Thread(target=server.serve_forever,daemon=True).start()
origin=f"http://127.0.0.1:{server.server_port}"
OBSERVE="""() => {
 const Native=window.Worker,q={token:crypto.randomUUID(),workers:0,results:[],frame:null,outline:null,fixture:null,generation:0,error:null};
 window.Worker=class extends Native {
  constructor(...args){super(...args);q.workers++;this.pending=new Map();this.addEventListener('message',({data:m})=>{
   if(m.type==='error'||m.type==='result'&&!m.success)q.error=m;
   if(m.type!=='result'||!m.success)return;
   const sent=this.pending.get(m.id)||{};this.pending.delete(m.id);const op=sent.op;
   const r=m.packets?.at(-1); if(!r)return;
   q.results.push({op,wordCount:sent.wordCount||0,id:m.id,fixture:m.fixture,generation:m.documentGeneration,packet:r.packet?.[0]});
   if(r.packet){q.frame=r;q.fixture=m.fixture;q.generation=m.documentGeneration;}
   if(op==='sourceOutline')q.outline={fixture:m.fixture,generation:m.documentGeneration,state:r};
  });}
  postMessage(m,...rest){let op=m.op,wordCount=0;if(op==='step')try{const j=JSON.parse(m.arg);op=j.op;wordCount=j.words?.length||0}catch{};this.pending.set(m.id,{op,wordCount});return super.postMessage(m,...rest);}
 };
 window.__sourceEvidence=q;
}"""
def sha(raw):return hashlib.sha256(raw).hexdigest()
def poll(page,expr,arg=None,label="state",timeout=300):
 end=time.monotonic()+timeout;last=None
 while time.monotonic()<end:
  last=page.evaluate(expr,arg)
  if last.get("ok"):return last["value"]
  if last.get("failed"):raise RuntimeError(str(last))
  page.wait_for_timeout(100)
 raise AssertionError(f"{label}: {last}")
def wait(page,slug,generation,focus=None,trail=None):
 return poll(page,"""({slug,generation,focus,trail})=>{
  const q=window.__sourceEvidence,f=q?.frame,cv=document.querySelector('#cv'),stage=document.querySelector('#stage'),bounds=stage.getBoundingClientRect(),sel=document.querySelector('#source-outline'),note=document.querySelector('#source-library-note'),status=document.querySelector('#status').textContent,s=q?.outline?.state;
  if(q?.error||status==='Failed')return {ok:false,failed:q?.error||document.querySelector('#overlay').textContent};
  const snapshot={token:q?.token,workers:q?.workers,fixture:q?.fixture,generation:q?.generation,busy:f?.busy,dirty:f?.dirty,status,stage:stage.dataset.resizing,width:f?.width,height:f?.height,bounds:[bounds.width,bounds.height],focus:s?.focusCell,trail:s?.trailCount,outline:q?.outline?.fixture,selected:sel.value,note:note.textContent,field:f?.field,ideal:f?.idealSweep,columns:f?.columns};
  if(!f||q.fixture!==slug||q.generation!==generation||f.busy||f.dirty||!f.slim||status!=='Ready'||stage.dataset.resizing!=='false'||cv.width!==f.width||cv.height!==f.height||Math.round(bounds.width)!==f.width||Math.round(bounds.height)!==f.height||document.querySelector('#document').disabled)return {ok:false,snapshot};
  if(slug==='odd-squares')return {ok:true,value:snapshot};
  if(q.outline?.fixture!==slug||q.outline.generation!==generation||!s||s.dirty||s.undoCount||s.redoCount||sel.disabled||sel.hidden||!note.textContent.startsWith('Read-only imported snapshot')||(focus!==null&&s.focusCell!==focus)||(trail!==null&&s.trailCount!==trail))return {ok:false,snapshot};
  return {ok:true,value:{...snapshot,state:s,options:Array.from(sel.options).slice(1).map(e=>({id:e.value,label:e.textContent})),refs:Array.from(document.querySelector('#source-reference').options).slice(1).map(e=>e.value)}};
 }""",{"slug":slug,"generation":generation,"focus":focus,"trail":trail},label=slug)
def export(page,selector):
 with page.expect_download(timeout=120000) as d:page.locator(selector).click()
 return d.value.suggested_filename,d.value.path().read_bytes()
def canonical(obj):return json.dumps(obj,sort_keys=True,separators=(",",":"),ensure_ascii=False).encode()
def exact_exports(page,slug,row,tag):
 name,b=export(page,"#export");assert name==slug+".gid" and len(b)==row["gidBytes"] and sha(b)==row["gidSha256"],(slug,tag,"GID identity",len(b),sha(b))
 name,b=export(page,"#export-lean");assert name==Path(row["file"]).name and len(b)==row["sourceBytes"] and sha(b)==row["sourceSha256"],(slug,tag,"source identity",len(b),sha(b))
 return {"gidSha256":row["gidSha256"],"sourceSha256":sha(b)}
evidence={}
try:
 with sync_playwright() as pw:
  browser=getattr(pw,a.engine).launch()
  context=browser.new_context(viewport={"width":1200,"height":850},device_scale_factor=1,accept_downloads=True)
  context.add_init_script("("+OBSERVE+")()")
  page=context.new_page();page.goto(origin+"/wasm-v1/browser-spike/editor.html#odd-squares",wait_until="domcontentloaded",timeout=120000)
  setup=page.evaluate("()=>{const q=window.__sourceEvidence;return q?{token:q.token,workers:q.workers,fixture:q.fixture,results:Array.isArray(q.results)}:null;}")
  assert setup and isinstance(setup["token"],str) and setup["token"] and setup["workers"] in (0,1) and setup["fixture"] in (None,"odd-squares") and setup["results"],("Passive source-library Worker observer setup",setup)
  initial=wait(page,"odd-squares",1);assert initial["workers"]==1
  assert not set(paths[s] for s in modules)&set(requests),"Optional source GID fetched during unrelated initial boot"
  initial_runtime=runtime_downloads()
  if column_path:assert column_path not in requests,"Cold column Worker fetched for odd-squares"
  visited=[];prior=initial
  for generation,slug in enumerate(("editor-source-display","editor-source-lean-data","editor-source-projection-fields"),2):
   row=modules[slug];beg=time.monotonic()
   page.locator("#document").select_option(slug)
   state=wait(page,slug,generation,trail=0)
   assert state["token"]==initial["token"] and state["workers"]==1 and state["field"]["session"]!=prior["field"]["session"] and state["ideal"]["session"]!=prior["ideal"]["session"],state
   if manifest.get("columnPreview"):
    assert state["columns"]["enabled"] is True and state["columns"]["session"]!=prior["columns"]["session"],state
    assert all(state["columns"][k]==0 for k in ("requested","accepted","failed","stale")),state
   assert state["field"]["requested"]==0 and state["ideal"]["requested"]==0,state
   visited.append(slug)
   assert set(x for x in requests if x in {paths[s] for s in modules})=={paths[s] for s in visited}
   assert runtime_downloads()==initial_runtime,"Runtime fetched again after live switch"
   if column_path:assert column_path not in requests,"Cold column Worker fetched for source snapshot"
   o=state["state"]["outline"];assert sha(canonical(o))==row["outlineSha256"] and o["proofChecked"] is False
   assert [e["id"] for e in state["options"]]==[e["id"] for e in o["entries"]]
   assert exact_exports(page,slug,row,"initial")
   start=state["state"]["focusCell"]
   entry=next(e for e in o["entries"] if e["id"]!=start and any(r!=e["id"] for r in e["references"]))
   page.locator("#source-outline").select_option(entry["id"])
   f=wait(page,slug,generation,entry["id"],1)
   assert f["refs"]==entry["references"]
   target=next(r for r in entry["references"] if r!=entry["id"])
   page.locator("#source-reference").select_option(target)
   ref=wait(page,slug,generation,target,2)
   page.screenshot(path=str(out/(slug+"-reference.png")))
   page.locator("#source-back").click();wait(page,slug,generation,entry["id"],1)
   page.locator("#source-back").click();back=wait(page,slug,generation,trail=0)
   assert back["state"]["focusCell"]==start
   # Physical native input: verify source snapshot stays exactly unchanged.
   # Explicitly focus a genuine declaration before trying mutation.
   page.locator("#source-outline").select_option(entry["id"]);wait(page,slug,generation,entry["id"],1)
   page.locator("#cv").focus();before_events=page.evaluate("window.__sourceEvidence.results.filter(e=>e.op==='events'&&e.wordCount>0).length")
   page.keyboard.press("Delete");page.keyboard.type("zz")
   poll(page,"""n=>{const q=window.__sourceEvidence,c=q.results.filter(e=>e.op==='events'&&e.wordCount>0).length;return {ok:c>n,value:c,failed:q.error}}""",before_events,label="Actual physical event delivery")
   after=wait(page,slug,generation)
   if manifest.get("columnPreview"):assert all(after["columns"][k]==0 for k in ("requested","accepted","failed","stale")),after
   hashes=exact_exports(page,slug,row,"after navigation and attempted edits")
   prior=state
   evidence[slug]={"initial":state,"reference":ref,"back":back,"switchAndNavigationMs":round((time.monotonic()-beg)*1000),"exactExports":hashes}
  page.locator("#document").select_option("odd-squares")
  final=wait(page,"odd-squares",5)
  assert final["token"]==initial["token"] and final["workers"]==1 and not page.locator("#source-outline").is_visible()
  assert runtime_downloads()==initial_runtime
  if column_path:assert column_path not in requests,"Cold column Worker fetched for source-only path"
  assert not page.evaluate("!!window.editor"),"Production test API present"
  evidence["verified"]=True;evidence["requests"]=requests
  browser.close()
except Exception:
 evidence["verified"]=False;evidence["traceback"]=traceback.format_exc();evidence["requests"]=requests
 raise
finally:
 (out/"source-library.json").write_text(json.dumps(evidence,indent=2),encoding="utf-8");server.shutdown()
