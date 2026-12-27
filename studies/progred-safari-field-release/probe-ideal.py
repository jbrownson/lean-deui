#!/usr/bin/env python3
"""Exact released SWEEP1 browser test on WebKit; reuse the actual production
scene/packet checks, no test/model commands. 96→160→math→96 live switch.
"""
import argparse,hashlib,json,os,time,traceback
from pathlib import Path
from threading import Thread
from playwright.sync_api import sync_playwright
from probe import AuditServer,audit_all_blobs
p=argparse.ArgumentParser()
p.add_argument("--browser",choices=("webkit","chromium"),required=True)
p.add_argument("--release",type=Path,required=True)
p.add_argument("--out",type=Path,required=True)
a=p.parse_args();root=a.release.resolve();out=a.out.resolve();out.mkdir(parents=True,exist_ok=False)
manifest=json.loads(next((root/"wasm-v1/runtime").glob("manifest-*.json")).read_text())
assert manifest["ciHarness"] is False and manifest["liveSwitch"] is True and manifest["idealSweep"] is True
SLUG="fidget-cube-ideal";HI="fidget-cube-ideal-160"
# Independently checked SWEEP1 expected raster digests from actual typed reference.
DEFAULT="9c5ee6bf9c5b596487928bdee823a0dcfd7214918bdc6c773b018800b6e07623"
HIGH="d67ee6644c8d294e418f3084fd60f9d2ab7eafac2e5260c6034864a997e17a97"
CANONICAL_IDEAL={
    SLUG:(65495,"314a557821031e8a11f9a64be89fb8c7874eed8ae399b95ff59a02a7fedbef59"),
    HI:(65495,"91fe257206ce70da7645465c71b743e2d69cf5c52e4a8ec6279ce64eca06dce6"),
}
OBSERVE="""() => {
 const Native=window.Worker,q={pageToken:crypto.randomUUID(),workerTokens:[],workers:0,results:[],events:[],idealEvents:[],next:0,frame:null,held:null,gen:0,fixture:null,resets:[],failure:null};
 window.Worker=class extends Native{
  constructor(...args){
   super(...args);q.workers++;q.workerTokens.push(crypto.randomUUID());
   this.addEventListener('message',({data:m})=>{
    if(m.type==='error'||m.type==='result'&&!m.success){q.failure=m.data||m.error;}
    if(m.type==='idealReady')q.idealEvents.push(m.event);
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
  return {frame:q.frame,fixture:q.fixture,generation:q.gen,texts:ts,shapes,failed:q.failure,idealEvents:q.idealEvents};
 };
 window.__switchEvidence=q;
}"""

def poll(page,predicate,arg=None,label='state',timeout=1200):
    deadline=time.monotonic()+timeout;last=None
    while time.monotonic()<deadline:
        last=page.evaluate(predicate,arg)
        if last.get('failed'):raise RuntimeError(str(last))
        if last.get('ok'):return last['value']
        page.wait_for_timeout(150)
    raise RuntimeError(label+': '+str(last)[:3000])

def wait(page,slug,gen,mode,expected,dirty=False,corrupt=False):
    return poll(page,"""async ({slug,gen,mode,expected,dirty,corrupt})=>{
      const q=await window.__switchEvidence.read(),f=q.frame,cv=document.querySelector('#cv'),stage=document.querySelector('#stage'),rect=stage.getBoundingClientRect();
      if(q.failed)return {ok:false,failed:q.failed};
      if(window.editor)return {ok:false,failed:'Production test API leaked'};
      const status=document.querySelector('#status').textContent;
      if(status==='Failed')return {ok:false,failed:document.querySelector('#overlay').textContent};
      const snapshot={fixture:q.fixture,generation:q.generation,busy:f?.busy,dirty:f?.dirty,width:f?.width,height:f?.height,status,
        ms:performance.now(),timeOrigin:performance.timeOrigin,field:f?.field,ideal:f?.idealSweep,columns:f?.columns,workers:window.__switchEvidence.workers,
        pageToken:window.__switchEvidence.pageToken,workerTokens:[...window.__switchEvidence.workerTokens]};
      if(!f||q.fixture!==slug||q.generation!==gen||f.busy||f.dirty!==dirty||!f.slim||stage.dataset.resizing!=='false'||status!==(dirty?'Modified':'Ready'))return {ok:false,snapshot};
      const fragment='#'+slug+(mode==='exact-f64'?'':'~'+mode);
      if(document.querySelector('#document').value!==slug||document.querySelector('#document').disabled||location.hash!==fragment)return {ok:false,snapshot};
      if(f.densityPixels/f.densityPer!==1||f.width!==Math.round(rect.width)||f.height!==Math.round(rect.height)||cv.width!==f.width||cv.height!==f.height)return {ok:false,snapshot};
      if(!f.field||f.field.backend!==mode||!f.idealSweep||!f.columns||f.columns.enabled!==true||f.columns.request!==null||(f.progressive||[]).length)return {ok:false,snapshot};
      if(slug==='odd-squares'){
       if(!q.texts.some(t=>t.text.includes('165'))||f.idealSweep.requested!==0||f.columns.requested!==0||!document.querySelector('#ideal-note').hidden)return {ok:false,snapshot};
       return {ok:true,value:snapshot};
      }
      if(mode==='lean'&&f.field.accepted!==0||mode!=='lean'&&f.field.accepted<=0)return {ok:false,snapshot};
      if(corrupt?f.idealSweep.accepted!==0||f.idealSweep.failed<=0:f.idealSweep.accepted<=0||f.idealSweep.failed!==0)return {ok:false,snapshot};
      const label=corrupt?'Ideal sweep · exact Lean fallback':'Ideal sweep · exact F64 worker',n=slug.endsWith('-160')?160:96;
      const labels=q.texts.filter(t=>t.text.includes(label));
      const near=q.shapes.filter(({shape:s,x,y})=>s[0]==='raster'&&s[5]===n&&s[6]===n&&labels.some(t=>t.x>=x+s[1]&&t.x<=x+s[1]+s[3]&&t.y>=y+s[2]&&t.y<=y+s[2]+s[4]));
      if(near.length!==1)return {ok:false,snapshot,reason:'ideal labelled raster absent',labels:labels.map(t=>t.text)};
      const h=near[0].shape[7],bytes=new Uint8Array(h.length/2);
      if(h.length!==n*n*8)return {ok:false,failed:'Invalid ideal raster length'};
      for(let i=0;i<bytes.length;i++)bytes[i]=parseInt(h.slice(2*i,2*i+2),16);
      const hash=Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',bytes)),b=>b.toString(16).padStart(2,'0')).join('');
      if(hash!==expected)return {ok:false,snapshot,reason:'wrong ideal hash',hash,expected};
      const analyticLabel=mode==='fidget'?'Fidget · browser Wasm':mode==='exact-f64'?'Exact F64 · browser kernel':'Pure Lean fallback';
      if(!q.texts.some(t=>t.text.includes(analyticLabel)))return {ok:false,snapshot,reason:'independent analytic backend label absent'};
      const e=q.idealEvents.findLast(e=>e.session===f.idealSweep.session&&BigInt(e.generation)<=BigInt(f.idealSweep.generation)&&!e.stale&&e.ok===!corrupt);
      if(!e)return {ok:false,snapshot,reason:'current independent ideal worker event missing'};
      if(corrupt&&!e.error.includes('SHA-256'))return {ok:false,failed:'Wrong corrupt fallback reason'};
      return {ok:true,value:{...snapshot,hash,label,event:e}};
    }""",{'slug':slug,'gen':gen,'mode':mode,'expected':expected,'dirty':dirty,'corrupt':corrupt},f'{slug}/{gen}/{mode}/{dirty}')

def export_gid(page,slug):
    with page.expect_download(timeout=90000) as d:page.locator('#export').click()
    assert d.value.suggested_filename==slug+'.gid'
    return d.value.path().read_bytes()


def same_page_worker(base,current):
    # A token created by this document's init script and a token from the
    # actual main Worker constructor are stricter identity evidence than
    # floating-point timestamps (which WebKit can expose at variable precision).
    assert current["workers"]==base["workers"]==1,("Main Worker count",base,current)
    assert current["pageToken"]==base["pageToken"],("Document reloaded",base,current)
    assert len(base["workerTokens"])==1 and current["workerTokens"]==base["workerTokens"],("Main Worker changed",base,current)

def runtime_paths(s):
    excluded={'/wasm-v1/'+d['path'] for d in manifest['fieldAssets'].values()}
    excluded.add('/wasm-v1/'+manifest['idealAsset']['path']);excluded.add('/wasm-v1/'+manifest['columnAsset']['path'])
    return [x['path'] for x in s.audit if x['path'].startswith('/wasm-v1/runtime/') and '/fixture-' not in x['path'] and x['path'] not in excluded]

def check_canonical(page,slug):
    raw=export_gid(page,slug)
    expected=CANONICAL_IDEAL[slug]
    actual=(len(raw),hashlib.sha256(raw).hexdigest())
    assert actual==expected,(slug,actual,expected)
    return raw

result={"verified":False,"engine":a.browser,"releaseVersion":manifest["version"],"exact96":DEFAULT,"exact160":HIGH}
s=AuditServer(root);Thread(target=s.serve_forever,daemon=True).start()
origin=f"http://127.0.0.1:{s.server_port}"
requests=[];responses=[];errors=[];console=[];browser=None;page=None
try:
 with sync_playwright() as pw:
    browser=getattr(pw,a.browser).launch(headless=True)
    result["browserVersion"]=browser.version
    page=browser.new_page(viewport={"width":1440,"height":2550},device_scale_factor=1,accept_downloads=True)
    page.add_init_script("("+OBSERVE+")()")
    page.on("pageerror",lambda e:errors.append(str(e)))
    page.on("console",lambda m:console.append({"type":m.type,"text":m.text[:600]}))
    page.context.on("request",lambda r:requests.append({"event":"request","url":r.url,"resourceType":r.resource_type,"method":r.method}))
    def on_response(r):
        entry={"event":"response","url":r.url,"status":r.status}
        if r.url.startswith("blob:"):
            entry["headers"]=r.headers;responses.append(r)
        requests.append(entry)
    page.context.on("response",on_response)
    page.context.on("requestfailed",lambda r:requests.append({"event":"failed","url":r.url,"failure":r.failure,"resourceType":r.resource_type}))
    page.goto(origin+"/wasm-v1/browser-spike/editor.html#"+SLUG)
    assert page.evaluate("crossOriginIsolated&&typeof SharedArrayBuffer==='function'&&!window.editor")
    base=wait(page,SLUG,1,"exact-f64",DEFAULT);result["initial"]=base
    initial_runtime=runtime_paths(s)
    original=check_canonical(page,SLUG);page.screenshot(path=str(out/"ideal-96.png"))
    page.locator("#document").select_option(HI)
    high=wait(page,HI,2,"exact-f64",HIGH);result["high"]=high
    same_page_worker(base,high)
    assert high["ideal"]["session"]!=base["ideal"]["session"],("Ideal mailbox not refreshed",base,high)
    assert high["field"]["session"]!=base["field"]["session"],("Field mailbox not refreshed",base,high)
    assert check_canonical(page,HI)!=original
    page.screenshot(path=str(out/"ideal-160.png"))
    page.locator("#document").select_option("odd-squares")
    math=wait(page,"odd-squares",3,"exact-f64",None);result["math"]=math
    same_page_worker(base,math)
    assert math["ideal"]["session"]!=high["ideal"]["session"]
    fixture=next(f for f in manifest["fixtures"] if f["id"]=="odd-squares")
    assert export_gid(page,"odd-squares")== (root/"wasm-v1"/fixture["path"]).read_bytes()
    page.locator("#document").select_option(SLUG)
    back=wait(page,SLUG,4,"exact-f64",DEFAULT);result["back"]=back
    same_page_worker(base,back)
    assert check_canonical(page,SLUG)==original
    assert len({v["ideal"]["session"] for v in (base,high,math,back)})==4
    assert len({v["field"]["session"] for v in (base,high,math,back)})==4
    assert len({v["columns"]["session"] for v in (base,high,math,back)})==4
    assert runtime_paths(s)==initial_runtime,"Lean runtime assets fetched again across settled switches"
    assert sum(r["path"]=="/wasm-v1/browser-spike/editor.html" for r in s.audit)==1,"More than one actual document request"
    events=page.evaluate("window.__switchEvidence.events")
    phases=[e["phase"] for e in events if e["type"]=="phase"]
    expected=["checking-isolation","preparing-runtime","wasm-verified","browser-text-bootstrap","runtime-script-executing","runtime-initialized","loading-modules","initializing-lean","editor-ready"]
    assert all(x in phases for x in expected) and [phases.index(x) for x in expected]==sorted(phases.index(x) for x in expected),phases
    assert len([e for e in events if e["type"]=="ready"])==1
    assert [x["fixture"] for x in page.evaluate("window.__switchEvidence.resets")]==[SLUG,HI,"odd-squares",SLUG]
    assert all(r["url"].startswith((origin+"/","blob:","data:")) for r in requests)
    assert not any("verified-wasm-bytes-only.wasm" in r["url"] for r in requests)
    assert not any("verified-wasm-bytes-only.wasm" in r["path"] for r in s.audit)
    result["blobAudit"]=audit_all_blobs(root,manifest,origin,requests,responses,"ideal")
    for d in manifest["wasmGzip"]["parts"]+manifest["modules"]["parts"]+[manifest["fieldAssets"]["exact"],manifest["idealAsset"]]:
        path="/wasm-v1/"+d["path"]
        assert any(r["path"]==path and r.get("status")==200 and r.get("bytesServed")==d["bytes"] for r in s.audit),path
    assert not any("wasm streaming compile failed" in c["text"].lower() or "too much data buffered" in c["text"].lower() for c in console)
    assert not errors,errors
    result.update(verified=True,high=high,math=math,back=back,sameWorker=True,freshIdealSessions=True,noRuntimeRefetch=True,verifiedByteNetworkAudit=True)
except Exception:
 result["error"]=traceback.format_exc()
 if page:
    try:page.screenshot(path=str(out/"failure.png"),timeout=5000)
    except Exception:pass
 raise
finally:
 if browser:
    try:browser.close()
    except Exception:pass
 s.shutdown();s.server_close()
 result.update(requests=requests,serverAudit=s.audit,console=console[-400:],pageErrors=errors)
 (out/"ideal-safari-evidence.json").write_text(json.dumps(result,indent=2))
 print(json.dumps({k:result[k] for k in ("verified","engine","releaseVersion","exact96","exact160","error") if k in result},indent=2),flush=True)
