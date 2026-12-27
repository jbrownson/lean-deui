#!/usr/bin/env python3
"""Physical production editor renderer-choice, dirty guard, and parity test.
Passive Worker observer follows actual scene packets only; no test commands."""
import argparse,hashlib,json,os,time
from pathlib import Path
from threading import Thread
from http.server import SimpleHTTPRequestHandler,ThreadingHTTPServer
from playwright.sync_api import sync_playwright
from field_navigation import choose_reload,wait_controls

p=argparse.ArgumentParser();p.add_argument('dist',type=Path);p.add_argument('audit',type=Path);p.add_argument('out',type=Path);args=p.parse_args()
root=args.dist.resolve();out=args.out.resolve();out.mkdir(parents=True,exist_ok=False)
manifest=json.loads(next((root/'wasm-v1/runtime').glob('manifest-*.json')).read_text())
audit=json.loads(args.audit.read_text());ref=audit['results']
assert manifest['ciHarness'] is False and audit['verified'] and audit['releaseVersion']==manifest['version']
class H(SimpleHTTPRequestHandler):
    def __init__(self,*a,**kw):super().__init__(*a,directory=str(root),**kw)
    def end_headers(self):
        self.send_header('Cross-Origin-Opener-Policy','same-origin')
        self.send_header('Cross-Origin-Embedder-Policy','require-corp')
        self.send_header('Cross-Origin-Resource-Policy','same-origin')
        self.send_header('Cache-Control','no-store');super().end_headers()
    def log_message(self,*args):pass

server=ThreadingHTTPServer(('127.0.0.1',0),H);Thread(target=server.serve_forever,daemon=True).start()
origin='http://127.0.0.1:'+str(server.server_port)
OBSERVE="""(() => {
 const Native=window.Worker,q={frames:[],held:null,next:0,frame:null,failed:null,events:[],fixture:null,generation:0};
 window.Worker=class extends Native {
  constructor(...args){super(...args);this.addEventListener('message',({data:m})=>{
   if(m.type==='error')q.failed=m.data;
   if(m.type==='result'&&!m.success)q.failed=m.error||'Failed worker call';
   if(m.type==='result'&&m.success){const r=m.packets?.at(-1);if(r?.packet){q.frames.push(r);q.fixture=m.fixture;q.generation=m.documentGeneration;}}
   if(m.type==='fieldReady')q.events.push(m.event);
  });}
 };
 function shapes(s,x=0,y=0,out=[]){
  if(s[0]==='group'||s[0]==='clip')for(const c of s[3])shapes(c,x+s[1],y+s[2],out);
  else if(s[0]==='shape')out.push({s:s[1],x,y});
  return out;
 }
 q.read=async()=>{
  const {applyPacket}=await import(new URL('./scene.mjs',location.href));
  for(;q.next<q.frames.length;q.next++){q.frame=q.frames[q.next];q.held=applyPacket(q.held,q.frame.packet);}
  const items=q.held?shapes(q.held.scene):[];
  const texts=items.filter(t=>t.s[0]==='text').map(({s,x,y})=>({text:s[6],x:x+s[1],y:y+s[2],size:s[4]}));
  const rasters=items.filter(t=>t.s[0]==='raster');
  return {frame:q.frame,texts,rasters,failed:q.failed,events:q.events};
 };
 window.__fieldEvidence=q;
})()"""
LABEL={'exact-f64':'Exact F64 · browser kernel','fidget':'Fidget · browser Wasm','lean':'Pure Lean fallback'}
def wait(page,mode,actual,dirty=False,expected=None):
    deadline=time.monotonic()+1200;last={}
    while time.monotonic()<deadline:
        last=page.evaluate("""async ({mode,label,n,dirty,expected})=>{
          const q=await window.__fieldEvidence.read(),f=q.frame;
          if(q.failed)throw Error(q.failed);
          if(window.editor)throw Error('Production test API exposed');
          if(!f||f.busy||f.dirty!==dirty||f.field?.backend!==mode||document.querySelector('#stage').dataset.resizing!=='false')return {ok:false,busy:f?.busy,dirty:f?.dirty,field:f?.field,status:document.querySelector('#status').textContent};
          const labels=q.texts.filter(t=>t.text.includes(label));
          const near=q.rasters.filter(({s,x,y})=>s[5]===n&&s[6]===n&&labels.some(t=>t.x>=x+s[1]&&t.x<=x+s[1]+s[3]&&t.y>=y+s[2]&&t.y<=y+s[2]+s[4]));
          if(near.length!==1)return {ok:false,reason:'labelled raster absent',labels:labels.map(t=>t.text),rasterCount:near.length};
          const s=near[0].s,h=s[7],bytes=new Uint8Array(h.length/2);
          if(h.length!==n*n*8)throw Error('Bad raster payload');
          for(let i=0;i<bytes.length;i++)bytes[i]=parseInt(h.slice(i*2,i*2+2),16);
          const hash=Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',bytes)),b=>b.toString(16).padStart(2,'0')).join('');
          if(expected&&hash!==expected)return {ok:false,reason:'wrong final hash',hash,expected};
          if(mode==='exact-f64'&&label.includes('fallback')&&q.events.some(e=>e.ok))throw Error('Unexpected exact success for unsupported field');
          if(mode==='lean'&&(q.events.length||f.field.accepted!==0))throw Error('Explicit Lean mode reached browser analytic worker');
          if(n===96&&q.rasters.some(({s})=>s[5]===512&&s[6]===512))throw Error('Silent F32 substitution');
          if((f.progressive||[]).length)return {ok:false,reason:'provisional raster'};
          return {ok:true,hash,status:document.querySelector('#status').textContent,generation:f.field.generation,
            width:f.width,height:f.height,backend:f.field.backend,events:q.events,labels:labels.map(t=>t.text)};
        }""",{'mode':mode,'label':LABEL[actual],'n':512 if actual=='fidget' else 96,'dirty':dirty,'expected':expected})
        if last.get('ok'):return last
        page.wait_for_timeout(150)
    raise RuntimeError('production renderer timeout '+str(last)[:3000])

def export_gid(page,slug):
    with page.expect_download(timeout=90000) as d:page.locator('#export').click()
    assert d.value.suggested_filename==slug+'.gid'
    return d.value.path().read_bytes()

def hit(page,name,value):
    pos=page.evaluate("""async ({name,value})=>{
        const q=await window.__fieldEvidence.read(),f=q.frame,cv=document.querySelector('#cv'),r=cv.getBoundingClientRect();
        const a=q.texts.find(t=>t.text===name&&t.y<f.height);
        if(!a)throw Error('No genuine projected label '+name);
        const t=q.texts.filter(t=>t.text===value&&t.x>=a.x&&Math.abs(t.y-a.y)<2).sort((a,b)=>a.x-b.x)[0];
        if(!t)throw Error('No actual visible projected literal '+value);
        return {x:r.left+(t.x+3)*r.width/cv.width,y:r.top+(t.y-t.size/2)*r.height/cv.height};
    }""",{'name':name,'value':value})
    page.mouse.click(pos['x'],pos['y'])
    page.keyboard.press('Control+a');page.keyboard.type('36');page.keyboard.press('Enter')

def choose(page,sel,val):
    slug=val if sel=='#document' else page.locator('#document').input_value()
    mode=val if sel=='#renderer' else page.locator('#renderer').input_value()
    if sel=='#document' and manifest.get('liveSwitch'):
        prior=page.evaluate("()=>({origin:performance.timeOrigin,generation:window.__fieldEvidence.generation})")
        page.locator(sel).select_option(val)
        page.wait_for_function("""({prior,slug,mode})=>{
          const q=window.__fieldEvidence,expected='#'+slug+(mode==='exact-f64'?'':'~'+mode);
          return performance.timeOrigin===prior.origin&&q?.generation===prior.generation+1&&q.fixture===slug&&
             location.hash===expected&&!location.search&&document.querySelector('#document').value===slug&&
             !document.querySelector('#document').disabled&&document.querySelector('#renderer').value===mode;
        }""",arg={"prior":prior,"slug":slug,"mode":mode},timeout=120000)
    else:
        choose_reload(page,sel,val,slug,mode,False)
    assert page.locator(sel).input_value()==val
    assert not page.evaluate('location.search')
    assert page.evaluate('!window.editor')

result={'verified':False,'releaseVersion':manifest['version']}
with sync_playwright() as pw:
    b=pw.chromium.launch(executable_path=os.getenv('CHROMIUM',pw.chromium.executable_path),headless=True,args=['--no-sandbox','--disable-dev-shm-usage'])
    page=b.new_page(viewport={'width':1440,'height':1900},accept_downloads=True)
    requests=[];errors=[];dialogs=[]
    page.on('pageerror',lambda e:errors.append(str(e)))
    page.on('console',lambda m:print('production',m.type,m.text[:200],flush=True))
    page.context.on('request',lambda r:requests.append(r.url))
    page.on('dialog',lambda d:(dialogs.append(d.message),d.dismiss()))
    page.add_init_script(OBSERVE)
    try:
        page.goto(origin+'/wasm-v1/browser-spike/editor.html?fieldBackend=fidget&exactDelay=1800#fidget-cube')
        wait_controls(page,'fidget-cube','exact-f64',False,require_clean_query=False)
        assert page.locator('#renderer').input_value()=='exact-f64' # ignored raw CI query
        assert page.locator('#renderer option').evaluate_all('(xs)=>xs.map(x=>x.value)')==['exact-f64','fidget','lean']
        cube=ref['fidget-cube-exact-f64'];base=wait(page,'exact-f64','exact-f64',expected=cube['base']['hash'])
        original=export_gid(page,'fidget-cube')
        page.screenshot(path=str(out/'exact-cube-before.png'))
        page.locator('#cv').focus();hit(page,'size · mm','30')
        edited=wait(page,'exact-f64','exact-f64',True,cube['other']['hash'])
        changed=export_gid(page,'fidget-cube');assert changed!=original
        # Cancellation of the real dirty-discard dialog must not reload or change bytes.
        page.locator('#renderer').select_option('fidget')
        assert page.locator('#renderer').input_value()=='exact-f64' and len(dialogs)==1 and 'Discard edits' in dialogs[0]
        assert export_gid(page,'fidget-cube')==changed
        page.locator('#cv').focus();page.keyboard.press('Control+z')
        restored=wait(page,'exact-f64','exact-f64',False,cube['base']['hash'])
        assert export_gid(page,'fidget-cube')==original
        page.screenshot(path=str(out/'exact-cube-undo.png'))
        result['exactCube']={'base':base,'edited':edited,'restored':restored,'exactGidUndo':True,'dirtyGuard':True}
        choose(page,'#renderer','fidget')
        assert page.evaluate('location.hash')=='#fidget-cube~fidget'
        fc=wait(page,'fidget','fidget',False,ref['fidget-cube-fidget']['base']['hash'])
        assert export_gid(page,'fidget-cube')==original
        page.screenshot(path=str(out/'fidget-cube.png'));result['fidgetCube']=fc
        choose(page,'#document','woven-orb')
        fo=wait(page,'fidget','fidget',False,ref['woven-orb-fidget']['base']['hash'])
        page.screenshot(path=str(out/'fidget-orb.png'));result['fidgetOrb']=fo
        choose(page,'#renderer','exact-f64')
        eo=wait(page,'exact-f64','lean',False,ref['woven-orb-exact-f64']['base']['hash'])
        assert page.locator('#renderer-note').inner_text()=='Exact Lean fallback for this field'
        page.screenshot(path=str(out/'exact-orb-fallback.png'));result['exactOrbFallback']=eo
        choose(page,'#renderer','lean')
        lo=wait(page,'lean','lean',False,ref['woven-orb-exact-f64']['base']['hash'])
        page.screenshot(path=str(out/'lean-orb.png'));result['explicitLean']=lo
        assert not errors,errors
        assert all(u.startswith(origin+'/') or u.startswith('blob:') or u.startswith('data:') for u in requests),requests
        assert not any('/runtime/verified-wasm-bytes-only.wasm' in u for u in requests)
        result['verified']=True;result['allRequestsSameOrigin']=True
    finally:
        b.close();server.shutdown();server.server_close()
        (out/'field-production-evidence.json').write_text(json.dumps(result,indent=2))
