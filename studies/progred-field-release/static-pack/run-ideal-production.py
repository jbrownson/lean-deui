#!/usr/bin/env python3
"""Actual harness-free static ideal Worker, independent analytic mode and
live settled document switch. Passive packet observation; real DOM edits,
undo, selector, downloads. No test or model commands sent."""
import argparse,hashlib,json,os,time
from pathlib import Path
from threading import Thread
from http.server import SimpleHTTPRequestHandler,ThreadingHTTPServer
from urllib.parse import urlsplit
from playwright.sync_api import sync_playwright
from field_navigation import wait_controls,choose_reload

p=argparse.ArgumentParser();p.add_argument('dist',type=Path);p.add_argument('audit',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
root=a.dist.resolve();out=a.out.resolve();out.mkdir(parents=True,exist_ok=False)
manifest=json.loads(next((root/'wasm-v1/runtime').glob('manifest-*.json')).read_text())
ref=json.loads(a.audit.read_text())
assert manifest['ciHarness'] is False and manifest['liveSwitch'] is True and manifest['idealSweep'] is True
assert ref['verified'] and ref['releaseVersion']==manifest['version']
refs=ref['results']
SLUG='fidget-cube-ideal';HI='fidget-cube-ideal-160'
DEFAULT=refs[SLUG]['event']['hash'];HIGH=refs[HI]['event']['hash']
EDITED=next(x['event']['hash'] for x in refs[SLUG]['trials'] if x['edit']=='size36')
assert DEFAULT=='9c5ee6bf9c5b596487928bdee823a0dcfd7214918bdc6c773b018800b6e07623'
assert HIGH=='d67ee6644c8d294e418f3084fd60f9d2ab7eafac2e5260c6034864a997e17a97'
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
        if self.server.corrupt and target=='/wasm-v1/'+manifest['idealAsset']['path']:
            raw=(root/target.lstrip('/')).read_bytes()
            assert hashlib.sha256(raw).hexdigest()==manifest['idealAsset']['sha256']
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
 const Native=window.Worker,q={workers:0,results:[],events:[],idealEvents:[],next:0,frame:null,held:null,gen:0,fixture:null,resets:[],failure:null};
 window.Worker=class extends Native{
  constructor(...args){
   super(...args);q.workers++;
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
        ms:performance.now(),timeOrigin:performance.timeOrigin,field:f?.field,ideal:f?.idealSweep,workers:window.__switchEvidence.workers};
      if(!f||q.fixture!==slug||q.generation!==gen||f.busy||f.dirty!==dirty||!f.slim||stage.dataset.resizing!=='false'||status!==(dirty?'Modified':'Ready'))return {ok:false,snapshot};
      const fragment='#'+slug+(mode==='exact-f64'?'':'~'+mode);
      if(document.querySelector('#document').value!==slug||document.querySelector('#document').disabled||location.hash!==fragment)return {ok:false,snapshot};
      if(f.densityPixels/f.densityPer!==1||f.width!==Math.round(rect.width)||f.height!==Math.round(rect.height)||cv.width!==f.width||cv.height!==f.height)return {ok:false,snapshot};
      if(!f.field||f.field.backend!==mode||!f.idealSweep||(f.progressive||[]).length)return {ok:false,snapshot};
      if(slug==='odd-squares'){
       if(!q.texts.some(t=>t.text.includes('165'))||f.idealSweep.requested!==0||!document.querySelector('#ideal-note').hidden)return {ok:false,snapshot};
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
    excluded.add('/wasm-v1/'+manifest['idealAsset']['path'])
    return [x for x in s.requests if x.startswith('/wasm-v1/runtime/') and '/fixture-' not in x and x not in excluded]

def page_setup(browser):
    page=browser.new_page(viewport={'width':1440,'height':2550},device_scale_factor=1,accept_downloads=True)
    errors=[];requests=[]
    page.on('pageerror',lambda e:errors.append(str(e)))
    page.on('console',lambda m:print('ideal production',m.type,m.text[:160],flush=True))
    page.context.on('request',lambda r:requests.append(r.url))
    page.add_init_script('('+OBSERVE+')()');return page,errors,requests

def network(origin,requests,errors):
    assert not errors,errors
    assert all(u.startswith(origin+'/') or u.startswith('blob:') or u.startswith('data:') for u in requests),requests
    assert not any('/runtime/verified-wasm-bytes-only.wasm' in u for u in requests)

result={'verified':False,'releaseVersion':manifest['version'],'exact96':DEFAULT,'exact160':HIGH}
with sync_playwright() as pw:
    browser=pw.chromium.launch(executable_path=os.getenv('CHROMIUM',pw.chromium.executable_path),headless=True,args=['--no-sandbox','--disable-dev-shm-usage'])
    s,origin=serve();page,errors,requests=page_setup(browser)
    try:
        url=origin+'/wasm-v1/browser-spike/editor.html'
        page.goto(url+'#'+SLUG)
        wait_controls(page,SLUG,'exact-f64',False)
        base=wait(page,SLUG,1,'exact-f64',DEFAULT)
        result['initial']=base;initial_runtime=runtime_paths(s)
        original=export_gid(page,SLUG);page.screenshot(path=str(out/'ideal-96.png'))
        start=page.evaluate('performance.now()');edit_size(page)
        edited=wait(page,SLUG,1,'exact-f64',EDITED,True)
        changed=export_gid(page,SLUG);assert changed!=original
        result['edited']={'fullSettledMs':edited['ms']-start,'frame':edited}
        # Denied dirty discard cannot switch or retire the current session.
        prompts=[]
        def decline(d):
            assert 'Discard edits in this document?' in d.message;prompts.append(d.message);d.dismiss()
        page.once('dialog',decline)
        page.locator('#document').select_option(HI)
        wait(page,SLUG,1,'exact-f64',EDITED,True)
        assert len(prompts)==1 and export_gid(page,SLUG)==changed
        page.locator('#cv').focus();page.keyboard.press('Control+z')
        restored=wait(page,SLUG,1,'exact-f64',DEFAULT)
        assert export_gid(page,SLUG)==original
        result['undo']=restored;result['dirtyGuard']=True
        # Same settled main Worker and distinct fresh ideal session; no reload.
        page.locator('#document').select_option(HI)
        high=wait(page,HI,2,'exact-f64',HIGH)
        assert high['timeOrigin']==base['timeOrigin'] and high['workers']==1 and high['ideal']['session']!=base['ideal']['session']
        high_gid=export_gid(page,HI);assert high_gid!=original
        page.screenshot(path=str(out/'ideal-160.png'))
        page.locator('#document').select_option('odd-squares')
        math=wait(page,'odd-squares',3,'exact-f64',None)
        assert math['ideal']['session']!=high['ideal']['session']
        page.locator('#document').select_option(SLUG)
        back=wait(page,SLUG,4,'exact-f64',DEFAULT)
        assert export_gid(page,SLUG)==original and back['ideal']['session']!=high['ideal']['session'] and back['ideal']['session']!=base['ideal']['session']
        assert back['timeOrigin']==base['timeOrigin'] and back['workers']==1 and runtime_paths(s)==initial_runtime
        assert [x['fixture'] for x in page.evaluate('window.__switchEvidence.resets')]==[SLUG,HI,'odd-squares',SLUG]
        result['liveSwitch']={'high':high,'math':math,'back':back,'sameWorker':True,'freshIdealSession':True,'noRuntimeRefetch':True}
        # Analytic mode choice still deliberately reloads; it never changes
        # the typed ideal Worker or sampled stock kind.
        choose_reload(page,'#renderer','fidget',SLUG,'fidget',False)
        high_analytic=wait(page,SLUG,1,'fidget',DEFAULT)
        assert export_gid(page,SLUG)==original
        page.screenshot(path=str(out/'ideal-with-fidget-analytic.png'));result['fidgetModeIndependent']=high_analytic
        choose_reload(page,'#renderer','lean',SLUG,'lean',False)
        pure_analytic=wait(page,SLUG,1,'lean',DEFAULT)
        assert export_gid(page,SLUG)==original
        page.screenshot(path=str(out/'ideal-with-lean-analytic.png'));result['leanModeIndependent']=pure_analytic
        network(origin,requests,errors)
    finally:
        page.context.close();s.shutdown();s.server_close()
    # Production corruption test: one corrupted ideal worker byte must not
    # disable analytic exact worker or substitute sampled stock/Fidget.
    bad,other=serve(True);page,errors,requests=page_setup(browser)
    try:
        page.goto(other+'/wasm-v1/browser-spike/editor.html#'+SLUG)
        wait_controls(page,SLUG,'exact-f64',False)
        fallback=wait(page,SLUG,1,'exact-f64',DEFAULT,corrupt=True)
        assert bad.corrupt_served and fallback['field']['accepted']>0
        page.screenshot(path=str(out/'ideal-corrupt-exact-lean-fallback.png'))
        result['corruptFallback']=fallback
        network(other,requests,errors)
        result['verified']=True
    finally:
        page.context.close();bad.shutdown();bad.server_close();browser.close()
        (out/'ideal-production-evidence.json').write_text(json.dumps(result,indent=2))
