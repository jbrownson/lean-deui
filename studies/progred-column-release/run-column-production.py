#!/usr/bin/env python3
"""Harness-free actual verified column Worker and triple settled switch.
Only passive packet observation, real DOM inputs and downloads. No raw/test
operation or generated graphics sent to the production Worker."""
import argparse,hashlib,json,os,time
from pathlib import Path
from threading import Thread
from http.server import SimpleHTTPRequestHandler,ThreadingHTTPServer
from urllib.parse import urlsplit
from playwright.sync_api import sync_playwright
from field_navigation import wait_controls

p=argparse.ArgumentParser();p.add_argument('dist',type=Path);p.add_argument('audit',type=Path);p.add_argument('out',type=Path);p.add_argument('--browser',choices=('chromium','webkit'),default='chromium');a=p.parse_args()
root=a.dist.resolve();out=a.out.resolve();out.mkdir(parents=True,exist_ok=False)
manifest=json.loads(next((root/'wasm-v1/runtime').glob('manifest-*.json')).read_text())
ref=json.loads(a.audit.read_text())
assert manifest['ciHarness'] is False and manifest['liveSwitch'] is True and manifest['idealSweep'] is True and manifest['columnPreview'] is True
assert len(manifest['sourceLibrary']['modules'])==3 and len(manifest['fixtures'])==12
assert ref['verified'] and ref['releaseVersion']==manifest['version']
SLUG='fidget-cube';SOURCE='editor-source-lean-data';mode='exact-f64'
audit=ref['results']['column-audit']
BASE=audit['baseEvidence'];TRIAL=next(t for t in audit['trials'] if t['edit']=='size')
DEFAULT={'images':BASE['images'],'labels':audit['base']['labels']}
EDITED={'images':TRIAL['images'],'labels':TRIAL['edited']['labels']}
COLUMN_PATH='/wasm-v1/'+manifest['columnAsset']['path']
class H(SimpleHTTPRequestHandler):
    def __init__(self,*a,**kw):super().__init__(*a,directory=str(root),**kw)
    def end_headers(self):
        self.send_header('Cross-Origin-Opener-Policy','same-origin')
        self.send_header('Cross-Origin-Embedder-Policy','require-corp')
        self.send_header('Cross-Origin-Resource-Policy','same-origin')
        self.send_header('Cache-Control','no-store');super().end_headers()
    def log_message(self,*args):pass
    def do_GET(self):
        target=urlsplit(self.path).path;self.server.requests.append(target)
        if self.server.corrupt and target=='/wasm-v1/'+manifest['columnAsset']['path']:
            raw=(root/target.lstrip('/')).read_bytes()
            assert hashlib.sha256(raw).hexdigest()==manifest['columnAsset']['sha256']
            data=raw[:-1]+bytes([raw[-1]^1])
            self.send_response(200);self.send_header('Content-Type','application/octet-stream')
            self.send_header('Content-Length',str(len(data)));self.end_headers()
            self.wfile.write(data);self.wfile.flush();self.server.corrupt_served=True
            return
        return super().do_GET()

def serve(corrupt=False):
    s=ThreadingHTTPServer(('127.0.0.1',0),H)
    s.requests=[];s.corrupt=corrupt;s.corrupt_served=False
    Thread(target=s.serve_forever,daemon=True).start()
    return s,'http://127.0.0.1:'+str(s.server_port)

OBSERVE="""() => {
 const Native=window.Worker,q={documentToken:crypto.randomUUID(),workerToken:null,workers:0,results:[],events:[],idealEvents:[],columnEvents:[],next:0,frame:null,held:null,gen:0,fixture:null,resets:[],failure:null};
 window.Worker=class extends Native{
  constructor(...args){
   super(...args);q.workers++;q.workerToken=crypto.randomUUID();
   this.addEventListener('message',({data:m})=>{
    if(m.type==='error'||m.type==='result'&&!m.success){q.failure=m.data||m.error;}
    if(m.type==='idealReady')q.idealEvents.push(m.event);
    if(m.type==='columnsReady')q.columnEvents.push(m.event);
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
  return {frame:q.frame,fixture:q.fixture,generation:q.gen,texts:ts,shapes,failed:q.failure,idealEvents:q.idealEvents,columnEvents:q.columnEvents};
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


def wait(page,slug,gen,expected=None,dirty=False,corrupt=False):
    return poll(page,"""async ({slug,gen,expected,dirty,corrupt})=>{
      const q=await window.__switchEvidence.read(),f=q.frame,cv=document.querySelector('#cv'),stage=document.querySelector('#stage'),rect=stage.getBoundingClientRect();
      if(q.failed)return {ok:false,failed:q.failed};
      if(window.editor)return {ok:false,failed:'Production test API leaked'};
      const status=document.querySelector('#status').textContent;
      if(status==='Failed')return {ok:false,failed:document.querySelector('#overlay').textContent};
      const state=window.__switchEvidence;
      const snapshot={fixture:q.fixture,generation:q.generation,busy:f?.busy,dirty:f?.dirty,width:f?.width,height:f?.height,status,
        ms:performance.now(),documentToken:state.documentToken,workerToken:state.workerToken,workers:state.workers,
        field:f?.field,ideal:f?.idealSweep,columns:f?.columns};
      if(!f||q.fixture!==slug||q.generation!==gen||f.busy||f.dirty!==dirty||!f.slim||stage.dataset.resizing!=='false'||status!==(dirty?'Modified':'Ready'))return {ok:false,snapshot};
      if(document.querySelector('#document').value!==slug||document.querySelector('#document').disabled||location.hash!=='#'+slug)return {ok:false,snapshot};
      if(f.densityPixels/f.densityPer!==1||f.width!==Math.round(rect.width)||f.height!==Math.round(rect.height)||cv.width!==f.width||cv.height!==f.height)return {ok:false,snapshot};
      if(!f.field||f.field.backend!=='exact-f64'||!f.idealSweep||!f.columns||f.columns.enabled!==true||f.columns.request!==null||(f.progressive||[]).length)return {ok:false,snapshot};
      if(slug!=='fidget-cube'){
       if(f.columns.requested!==0||f.columns.accepted!==0||f.columns.failed!==0||f.columns.stale!==0||f.field.requested!==0||f.idealSweep.requested!==0)return {ok:false,snapshot};
       if(q.columnEvents.some(e=>e.session===f.columns.session))return {ok:false,failed:'Idle source session requested actual columns'};
       return {ok:true,value:snapshot};
      }
      if(f.field.accepted<=0||f.idealSweep.requested!==0)return {ok:false,snapshot};
      if(corrupt?f.columns.accepted!==0||f.columns.failed<=0:f.columns.accepted<=0||f.columns.failed!==0)return {ok:false,snapshot};
      const xs=await Promise.all(q.shapes.filter(({shape:s})=>s[0]==='raster').map(async ({shape:s})=>({cols:s[5],rows:s[6],
        hash:Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',new TextEncoder().encode(s[7]))),b=>b.toString(16).padStart(2,'0')).join('')})));
      if(JSON.stringify(xs)!==JSON.stringify(expected.images))return {ok:false,snapshot,reason:'wrong full settled raster',xs};
      if(!expected.labels.every(label=>q.texts.some(t=>t.text===label)))return {ok:false,snapshot,reason:'actual sampled CAM caption missing'};
      const e=q.columnEvents.findLast(e=>e.session===f.columns.session&&BigInt(e.generation)<=BigInt(f.columns.generation)&&!e.stale&&e.ok===!corrupt);
      if(!e)return {ok:false,snapshot,reason:'actual independent column Worker event missing'};
      if(corrupt&&!e.error.includes('SHA-256'))return {ok:false,failed:'Wrong column corruption fallback'};
      return {ok:true,value:{...snapshot,images:xs,event:e}};
    }""",{'slug':slug,'gen':gen,'expected':expected,'dirty':dirty,'corrupt':corrupt},f'{slug}/{gen}/{dirty}')
def export_gid(page,slug):
    with page.expect_download(timeout=90000) as d:page.locator('#export').click()
    assert d.value.suggested_filename==slug+'.gid'
    return d.value.path().read_bytes()

def edit_size(page):
    pos=page.evaluate("""async ()=>{
      const q=await window.__switchEvidence.read(),f=q.frame,cv=document.querySelector('#cv'),r=cv.getBoundingClientRect();
      const name=q.texts.find(t=>t.text==='size · mm'&&t.y<f.height);
      const t=name&&q.texts.filter(t=>t.text==='30'&&t.x>=name.x&&Math.abs(t.y-name.y)<2).sort((a,b)=>a.x-b.x)[0];
      if(!t)throw Error('Actual size literal missing');
      return {x:r.left+(t.x+3)*r.width/cv.width,y:r.top+(t.y-t.size/2)*r.height/cv.height,frames:window.__switchEvidence.results.length};
    }""")
    page.mouse.click(pos['x'],pos['y'])
    poll(page,"""async before=>{const q=await window.__switchEvidence.read(),at=q.frame?.inputAt;
      if(q.failed)return {ok:false,failed:q.failed};
      return window.__switchEvidence.results.length>before&&Array.isArray(at)&&at.length===2?{ok:true,value:at}:{ok:false};
    }""",pos['frames'],'actual typing anchor',20)
    page.keyboard.press('Control+a');page.keyboard.type('36');page.keyboard.press('Enter')


def runtime_paths(s):
    excluded={'/wasm-v1/'+d['path'] for d in manifest['fieldAssets'].values()}
    excluded.add('/wasm-v1/'+manifest['idealAsset']['path']);excluded.add(COLUMN_PATH)
    return [x for x in s.requests if x.startswith('/wasm-v1/runtime/') and '/fixture-' not in x and x not in excluded]

def page_setup(browser):
    page=browser.new_page(viewport={'width':1440,'height':1900},device_scale_factor=1,accept_downloads=True)
    errors=[];requests=[]
    page.on('pageerror',lambda e:errors.append(str(e)))
    page.on('console',lambda m:print('column production',m.type,m.text[:200],flush=True))
    page.context.on('request',lambda r:requests.append(r.url))
    page.add_init_script('('+OBSERVE+')()');return page,errors,requests

def network(origin,requests,errors):
    assert not errors,errors
    assert all(u.startswith(origin+'/') or u.startswith('blob:') or u.startswith('data:') for u in requests),requests
    assert not any('/runtime/verified-wasm-bytes-only.wasm' in u for u in requests)

def same_owner(a,b):
    assert a['documentToken']==b['documentToken'] and a['workerToken']==b['workerToken'] and b['workers']==1

def fresh_sessions(a,b):
    for channel in ('field','ideal','columns'):assert a[channel]['session']!=b[channel]['session'],(channel,a[channel],b[channel])

result={'verified':False,'releaseVersion':manifest['version'],'browser':a.browser}
with sync_playwright() as pw:
    browser=(pw.webkit.launch(headless=True) if a.browser=='webkit' else
      pw.chromium.launch(executable_path=os.getenv('CHROMIUM',pw.chromium.executable_path),headless=True,args=['--no-sandbox','--disable-dev-shm-usage']))
    s,origin=serve();page,errors,requests=page_setup(browser)
    try:
        url=origin+'/wasm-v1/browser-spike/editor.html'
        page.goto(url+'#'+SLUG);wait_controls(page,SLUG,mode,False)
        assert page.evaluate('crossOriginIsolated&&typeof SharedArrayBuffer==="function"')
        base=wait(page,SLUG,1,DEFAULT)
        result['initial']=base;initial_runtime=runtime_paths(s)
        original=export_gid(page,SLUG);assert hashlib.sha256(original).hexdigest()==BASE['documentHash']
        assert s.requests.count(COLUMN_PATH)==1
        page.screenshot(path=str(out/'columns-before.png'))
        start=page.evaluate('performance.now()');edit_size(page)
        edited=wait(page,SLUG,1,EDITED,True);same_owner(base,edited)
        changed=export_gid(page,SLUG);assert changed!=original and hashlib.sha256(changed).hexdigest()==TRIAL['documentHash']
        assert edited['columns']['session']==base['columns']['session'] and edited['columns']['requested']==base['columns']['requested']+1 and edited['columns']['accepted']==base['columns']['accepted']+1
        assert s.requests.count(COLUMN_PATH)==1
        result['edited']={'fullSettledMs':edited['ms']-start,'frame':edited}
        page.screenshot(path=str(out/'columns-edited.png'))
        prompts=[]
        def decline(d):
            assert 'Discard edits in this document?' in d.message;prompts.append(d.message);d.dismiss()
        page.once('dialog',decline);page.locator('#document').select_option(SOURCE)
        denied=wait(page,SLUG,1,EDITED,True);same_owner(edited,denied)
        assert len(prompts)==1 and export_gid(page,SLUG)==changed
        for channel in ('field','ideal','columns'):assert denied[channel]['session']==edited[channel]['session']
        page.locator('#cv').focus();page.keyboard.press('Control+z')
        restored=wait(page,SLUG,1,DEFAULT);same_owner(base,restored)
        assert export_gid(page,SLUG)==original
        assert restored['columns']['requested']==edited['columns']['requested'] and restored['columns']['accepted']==edited['columns']['accepted']
        result['undo']=restored;result['dirtyGuard']=True
        # The optional read-only snapshot lazily loads only its own fixture,
        # but all three settled projection channels get fresh idle sessions.
        page.locator('#document').select_option(SOURCE)
        source=wait(page,SOURCE,2);same_owner(base,source);fresh_sessions(restored,source)
        assert s.requests.count(COLUMN_PATH)==1
        page.locator('#document').select_option(SLUG)
        back=wait(page,SLUG,3,DEFAULT);same_owner(base,back);fresh_sessions(source,back);fresh_sessions(base,back)
        assert export_gid(page,SLUG)==original and runtime_paths(s)==initial_runtime and s.requests.count(COLUMN_PATH)==2
        assert [x['fixture'] for x in page.evaluate('window.__switchEvidence.resets')]==[SLUG,SOURCE,SLUG]
        result['liveSwitch']={'source':source,'back':back,'sameWorker':True,'freshAllSessions':True,'idleSourceColumns':True,'noRuntimeRefetch':True}
        page.screenshot(path=str(out/'columns-restored.png'))
        network(origin,requests,errors)
    finally:
        page.context.close();s.shutdown();s.server_close()
    # Corrupt only this content-addressed worker, not the analytic/ideal
    # assets or the main/runtime bytes. Actual pure fallback must paint
    # exactly the independent static CI reference and canonical GID.
    bad,other=serve(True);page,errors,requests=page_setup(browser)
    try:
        page.goto(other+'/wasm-v1/browser-spike/editor.html#'+SLUG);wait_controls(page,SLUG,mode,False)
        fallback=wait(page,SLUG,1,DEFAULT,corrupt=True)
        assert bad.corrupt_served and fallback['field']['accepted']>0
        assert hashlib.sha256(export_gid(page,SLUG)).hexdigest()==BASE['documentHash']
        page.screenshot(path=str(out/'column-corrupt-exact-lean.png'))
        result['corruptFallback']=fallback
        network(other,requests,errors)
        result['verified']=True
    finally:
        page.context.close();bad.shutdown();bad.server_close();browser.close()
        (out/'column-production-evidence.json').write_text(json.dumps(result,indent=2))
