#!/usr/bin/env python3
"""Actual production UI, passive Worker packet observation, real DOM events only.
No model mutation API, native service, source import or arbitrary document upload.
These exact new donor acceptance assertions are pending their first CI execution.
"""
import argparse, hashlib, json, time
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from threading import Thread
from urllib.parse import urlparse
from playwright.sync_api import sync_playwright

OBSERVE = r"""() => {
 const Native=window.Worker,q={frames:[],held:null,next:0,frame:null,failed:null,requests:new Map(),acks:[],copies:[]};
 window.Worker=class extends Native {constructor(...args){super(...args);this.addEventListener('message',({data:m})=>{
   if(m.type==='error')q.failed={message:m.data,code:m.code,path:m.path};
   if(m.type==='result'&&!m.success)q.failed={message:m.error||'failed worker call'};
   if(m.type==='result'&&m.success){const r=m.packets?.at(-1);if(r?.packet){q.frames.push(r);q.acks.push({frame:q.frames.length,op:q.requests.get(m.id)||'start'});if(r.copy)q.copies.push({frame:q.frames.length,...r.copy});}q.requests.delete(m.id);}
 });}
 postMessage(m,...rest){if(m?.op==='step'&&typeof m.arg==='string'){const a=JSON.parse(m.arg);q.requests.set(m.id,a.op||'events');}return super.postMessage(m,...rest);}};
 function walk(s,x=0,y=0,texts=[],rasters=[]){
   if(s[0]==='group'||s[0]==='clip')for(const c of s[3])walk(c,x+s[1],y+s[2],texts,rasters);
   else if(s[0]==='shape'){const t=s[1];if(t[0]==='text')texts.push({text:t[6],x:x+t[1],y:y+t[2],size:t[4]});
   if(t[0]==='raster')rasters.push(t[7]);}
 }
 q.read=async()=>{const {applyPacket}=await import(new URL('./scene.mjs',location.href));
   for(;q.next<q.frames.length;q.next++){q.frame=q.frames[q.next];q.held=applyPacket(q.held,q.frame.packet);}
   const texts=[],rasters=[];if(q.held)walk(q.held.scene,0,0,texts,rasters);
   const rasterHash=rasters.length?Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',new TextEncoder().encode(rasters.join('|')))),x=>x.toString(16).padStart(2,'0')).join(''):null;
   return {frame:q.frame?{width:q.frame.width,height:q.frame.height,d:q.frame.densityPixels/q.frame.densityPer,busy:q.frame.busy,dirty:q.frame.dirty,inputAt:q.frame.inputAt}:null,texts,rasterHash,failed:q.failed,count:q.frames.length,acks:q.acks,copies:q.copies};};
 window.__coreQA=q;
}"""

def serve(root, corrupt=None):
    class H(SimpleHTTPRequestHandler):
        def __init__(self,*args,**kw):super().__init__(*args,directory=str(root),**kw)
        def end_headers(self):
            for k,v in [('Cross-Origin-Opener-Policy','same-origin'),('Cross-Origin-Embedder-Policy','require-corp'),('Cross-Origin-Resource-Policy','same-origin'),('Cache-Control','no-store')]:self.send_header(k,v)
            super().end_headers()
        def log_message(self,*args):pass
        def do_GET(self):
            if corrupt and urlparse(self.path).path==corrupt:
                path=root/corrupt.lstrip('/');raw=path.read_bytes();assert raw
                bad=bytes([raw[0]^1])+raw[1:];self.send_response(200);self.send_header('Content-Length',str(len(bad)));self.end_headers();self.wfile.write(bad);self.wfile.flush();self.server.served=True;return
            super().do_GET()
    s=ThreadingHTTPServer(('127.0.0.1',0),H);s.served=False;Thread(target=s.serve_forever,daemon=True).start()
    return s,f'http://127.0.0.1:{s.server_port}/wasm-v1/browser-spike/editor.html'

# This suite opens ordinary non-capture pages, at layout scale 1 with no
# virtual keyboard. Capture-mode framing is tested separately.
def canvas_matches_frame(geometry,f):
    return (geometry['resizing']=='false' and geometry['canvas']==[f['width'],f['height']]
            and all(abs(x-y)<=1 for x,y in zip(geometry['css'],geometry['stage']))
            and f['d']==min(2,geometry['dpr'])
            and abs(f['width']-geometry['css'][0]*f['d'])<=1
            and abs(f['height']-geometry['css'][1]*f['d'])<=1)

def stage_fills_viewport(geometry):
    w,h,x,y=geometry['stage']
    _,header_h,_,header_y=geometry['header']
    vw,vh=geometry['layoutViewport']
    # Measure the wrapped header; the usable viewport starts immediately
    # below it, not at an assumed fixed toolbar height.
    return (not geometry['capture'] and w>0 and h>0 and header_h>0
            and abs(x)<=1 and abs(y-(header_y+header_h))<=1
            and abs(x+w-vw)<=1 and abs(y+h-vh)<=1)

def viewport_predicate_check():
    # A self-consistent centered canvas previously passed every DPR/Worker
    # check despite wasting most of the normal browser window.
    centered=dict(canvas=[500,400],css=[500,400,350,64],stage=[500,400,350,64],
                  header=[1200,64,0,0],layoutViewport=[1200,850],dpr=1,
                  resizing='false',capture=False)
    assert canvas_matches_frame(centered,dict(width=500,height=400,d=1))
    assert not stage_fills_viewport(centered)
    # Positive control includes a wrapped mobile-width header, not a fixed
    # desktop header, and a matching DPR2 backing store.
    full=dict(canvas=[780,1480],css=[390,740,0,104],stage=[390,740,0,104],
              header=[390,104,0,0],layoutViewport=[390,844],dpr=2,
              resizing='false',capture=False)
    assert canvas_matches_frame(full,dict(width=780,height=1480,d=2))
    assert stage_fills_viewport(full)
    assert not stage_fills_viewport(dict(full,capture=True))
    print('PASS viewport predicate rejects centered stage despite exact Worker/canvas/DPR match',flush=True)

def wait(page,contains=(),dirty=None,after=0,timeout=240,require_raster=False,condition=None):
    end=time.monotonic()+timeout;last=None;last_geometry=None
    while time.monotonic()<end:
        q=page.evaluate('async()=>window.__coreQA.read()');f=q['frame'];last={**{k:q[k] for k in ('frame','failed','count')},'copies':len(q['copies']),'acks':q['acks'][-5:],'texts':[t['text'][:100] for t in q['texts'][:40]]}
        if q['failed']:raise AssertionError(q['failed'])
        status=page.locator('#status').inner_text()
        if status=='Failed':raise AssertionError(page.locator('#overlay').inner_text())
        texts=[t['text'] for t in q['texts']]
        if f and not f['busy'] and q['count']>after and (dirty is None or f['dirty']==dirty) and all(any(x in t for t in texts) for x in contains) and (not require_raster or q['rasterHash']) and (condition is None or condition(q)):
            geometry=page.evaluate('''()=>{const c=document.querySelector('#cv'),s=document.querySelector('#stage'),r=c.getBoundingClientRect(),t=s.getBoundingClientRect(),h=document.querySelector('header').getBoundingClientRect(),root=document.documentElement;return {canvas:[c.width,c.height],css:[r.width,r.height,r.left,r.top],stage:[t.width,t.height,t.left,t.top],viewport:[innerWidth,innerHeight],layoutViewport:[root.clientWidth,root.clientHeight],header:[h.width,h.height,h.left,h.top],capture:document.body.classList.contains('capture'),dpr:devicePixelRatio,resizing:s.dataset.resizing}}''')
            last_geometry=geometry
            if canvas_matches_frame(geometry,f) and stage_fills_viewport(geometry):
                assert not page.evaluate('!!window.editor');q['geometry']=geometry;return q
        page.wait_for_timeout(200)
    raise AssertionError(f'timed out waiting {contains}; {last}; geometry={last_geometry}')

def export(page,slug):
    with page.expect_download(timeout=90000) as d:page.locator('#export').click()
    assert d.value.suggested_filename==slug+'.gid';return d.value.path().read_bytes()

def hit(page,q,value,label=None):
    ts=q['texts'];names=[t for t in ts if t['text']==label] if label else []
    candidates=[t for t in ts if t['text']==value and (not label or any(abs(t['y']-n['y'])<2 and t['x']>=n['x'] for n in names))]
    f=q['frame'];candidates=[t for t in candidates if 0<=t['x']<f['width']-5 and t['size']/2<=t['y']<f['height']]
    assert candidates,('actual projected field not visible',label,value)
    t=candidates[0];r=page.locator('#cv').bounding_box();page.mouse.click(r['x']+(t['x']+3)*r['width']/f['width'],r['y']+(t['y']-t['size']/2)*r['height']/f['height'])

def edit(page,value):
    page.keyboard.press('Control+a');page.keyboard.type(value);page.keyboard.press('Enter')

def key(page,k):page.keyboard.press(k)
def text(page,s):page.keyboard.type(s)

def new_page(browser,url,slug,width,height,dpr=1,via_landing=False):
    page=browser.new_page(viewport={'width':width,'height':height},device_scale_factor=dpr,accept_downloads=True)
    page.add_init_script('('+OBSERVE+')()')
    if via_landing:
        path='wasm-v1/browser-spike/editor.html#'+slug
        landing=url.split('/wasm-v1/browser-spike/editor.html',1)[0]+'/'
        attempts=[]
        def block_runtime(route):
            attempts.append(route.request.url);route.abort()
        page.route('**/wasm-v1/**',block_runtime)
        response=page.goto(landing,wait_until='domcontentloaded')
        assert response and response.ok,response
        page.wait_for_function("document.querySelector('.hero-figure img').complete&&document.querySelector('.hero-figure img').naturalWidth>0")
        assert '5 → 8' in page.locator('.hero-copy').inner_text()
        assert '18 to 30' in page.locator('.hero-copy').inner_text()
        assert not attempts,attempts
        link=page.locator('a[href="'+path+'"]:visible').first
        assert link.get_attribute('href')==path
        page.unroute('**/wasm-v1/**',block_runtime)
        link.click()
        page.wait_for_url(url+'#'+slug,wait_until='domcontentloaded')
        print('PASS actual landing CTA navigated to',slug,flush=True)
    else:
        page.goto(url+'#'+slug)
    assert page.evaluate("crossOriginIsolated && typeof SharedArrayBuffer==='function'")
    return page

def report_coverage(label,q):
    print('PASS full normal layout viewport',label,json.dumps(q['geometry'],sort_keys=True),flush=True)

def math(browser,url,evidence=None,via_landing=False):
    p=new_page(browser,url,'odd-squares',1200,850,via_landing=via_landing)
    try:
        before=wait(p,('10','165'),False);report_coverage('desktop',before);initial=export(p,'odd-squares')
        hit(p,before,'10');edit(p,'14');changed=wait(p,('14','455'),True,after=before['count']);assert export(p,'odd-squares')!=initial
        p.locator('#cv').focus();key(p,'Control+z');restored=wait(p,('10','165'),False,after=changed['count']);assert export(p,'odd-squares')==initial
        if evidence is not None:evidence['math-notebook.png']=p.screenshot(type='png',full_page=False)
        p.set_viewport_size({'width':390,'height':844});q=wait(p,('10','165'),False,after=restored['count']);report_coverage('portrait resize',q);assert export(p,'odd-squares')==initial
        p.set_viewport_size({'width':844,'height':390});landscape=wait(p,('10','165'),False,after=q['count']);report_coverage('landscape resize',landscape);assert export(p,'odd-squares')==initial
        print('PASS math physical edit/eval exact GID undo and same live viewport resize',hashlib.sha256(initial).hexdigest(),flush=True)
    finally:p.context.close()
    p=new_page(browser,url,'odd-squares',390,844,2)
    try:q=wait(p,('10','165'),False);report_coverage('fresh portrait DPR2',q);assert export(p,'odd-squares')==initial;print('PASS fresh DPR2 viewport identity',flush=True)
    finally:p.context.close()

def occurrences(q,value):
    return sum(value in t['text'] for t in q['texts'])

def copy_ack(page,q,shortcut):
    baseline=len(q['copies'])
    pcount=q['count']
    key(page,shortcut)
    result=wait(page,after=pcount,condition=lambda r:len(r['copies'])>baseline)
    a=result['copies'][-1]
    assert len(result['copies'])==baseline+1 and a['kind']=='gid' and a['bytes']>0 and a['text'],a
    assert 'Creek crossing' in a['text'] and 'Tripod' in a['text'] and 'Tape' in a['text'],a
    return result,a

def open_peer_slot(page,q,count):
    assert q['frame']['inputAt'] is None,('expected selected whole record',q['frame'])
    key(page,'Enter')
    return wait(page,('Creek crossing','minutes:'),after=q['count'],
                condition=lambda r:r['frame']['inputAt'] is not None and occurrences(r,'Creek crossing')==count)

def external_dom_paste(page,q,value):
    # A synthetic browser DOM ClipboardEvent supplies actual text/plain data
    # to the production handler, not a model API or a Worker mutation.
    page.locator('#cv').evaluate('''(canvas,text)=>{const data=new DataTransfer();data.setData('text/plain',text);canvas.dispatchEvent(new ClipboardEvent('paste',{clipboardData:data,bubbles:true,cancelable:true}));}''',value)
    return wait(page,after=q['count'],condition=lambda r:any(
        a['frame']>q['count'] and a['op']=='pasteText' for a in r['acks']))

def kind(browser,url):
    p=new_page(browser,url,'odd-squares',1200,940)
    try:
        q=wait(p,('10','165'),False);p.locator('#cv').focus();key(p,'Control+n');q=wait(p,('Tab',),after=q['count'])
        # Exact normal keyboard authoring sequence of native kind-test, not a fixture script or model API.
        for a in ['Tab','Enter']:key(p,a)
        text(p,'"Trail survey');key(p,'Enter');key(p,'Enter');text(p,'{');text(p,'stop');key(p,'Enter');text(p,'"Creek crossing');key(p,'Enter');key(p,'Enter');text(p,'minutes');key(p,'Enter');text(p,'30');key(p,'Enter');key(p,'Enter');text(p,'gear');key(p,'Enter');text(p,'[');text(p,'"Tripod');key(p,'Enter');key(p,'Enter');text(p,'"Tape');key(p,'Enter');key(p,'Control+u');key(p,'Control+u')
        q=wait(p,('Creek crossing','30','Tripod','Tape'));plain=export(p,'odd-squares');p.locator('#cv').focus();key(p,'Control+Shift+d');text(p,'Stop');key(p,'Enter');q=wait(p,('Creek crossing','30'),after=q['count']);kinded=export(p,'odd-squares');assert kinded!=plain
        p.locator('#cv').focus();key(p,'Control+Shift+r');q=wait(p,('gear:','minutes:','stop:','Creek crossing'),after=q['count']);projected=export(p,'odd-squares');assert projected!=kinded
        p.locator('#cv').focus();key(p,'Control+z');q=wait(p,('Creek crossing','30'),after=q['count']);assert export(p,'odd-squares')==kinded
        p.locator('#cv').focus();key(p,'Control+Shift+z');q=wait(p,('gear:','minutes:','stop:'),after=q['count']);assert export(p,'odd-squares')==projected
        # Copy/cut is acknowledged by the actual browser host, not inferred
        # from a frame that still happens to show the original record.
        p.locator('#cv').focus();q,copied=copy_ack(p,q,'Control+c')
        q=open_peer_slot(p,q,1);before_paste=q['count']
        key(p,'Control+v');q=wait(p,('Creek crossing','minutes:'),after=before_paste,
                                 condition=lambda r:occurrences(r,'Creek crossing')>=2)
        assert not any(a['frame']>before_paste and a['op']=='pasteText' for a in q['acks']),q['acks'][-6:]
        peer=export(p,'odd-squares');assert peer!=projected and peer.count(b'Creek crossing')>=2
        print('PASS acknowledged internal tagged copy and actual peer paste, no external text route',flush=True)

        # Cut the selected new peer; the real graph and its projection undo
        # history must remain exactly the ordinary native editor's.
        p.locator('#cv').focus();q,cut=copy_ack(p,q,'Control+x')
        q=wait(p,('Creek crossing','minutes:'),after=before_paste,
               condition=lambda r:occurrences(r,'Creek crossing')==1)
        assert cut['text']==copied['text'] and export(p,'odd-squares')==projected
        p.locator('#cv').focus();key(p,'Control+z');q=wait(p,after=q['count'],
            condition=lambda r:occurrences(r,'Creek crossing')>=2);assert export(p,'odd-squares')==peer
        p.locator('#cv').focus();key(p,'Control+z');q=wait(p,after=q['count'],
            condition=lambda r:occurrences(r,'Creek crossing')==1);assert export(p,'odd-squares')==projected
        p.locator('#cv').focus();key(p,'Control+Shift+z');q=wait(p,after=q['count'],
            condition=lambda r:occurrences(r,'Creek crossing')>=2);assert export(p,'odd-squares')==peer
        print('PASS acknowledged cut and exact graph Undo/Redo',flush=True)

        # Even an identical GID serialization arriving from an explicit DOM
        # paste is literal external text, never a tagged structure. Empty
        # external paste first clears preference without inserting anything.
        p.locator('#cv').focus();q,held=copy_ack(p,q,'Control+c');q=open_peer_slot(p,q,2)
        q=external_dom_paste(p,q,'');assert export(p,'odd-squares')==peer
        p.locator('#cv').focus();q=external_dom_paste(p,q,held['text'])
        literal=export(p,'odd-squares')
        assert literal!=peer and json.dumps(held['text'],ensure_ascii=False).encode() in literal,('external clipboard was not preserved as exact plain text',hashlib.sha256(literal).hexdigest())
        p.locator('#cv').focus();key(p,'Control+z');q=wait(p,after=q['count'],
            condition=lambda r:occurrences(r,'Creek crossing')>=2);assert export(p,'odd-squares')==peer
        print('PASS explicit empty external paste no-op, exact plain GID-looking external text and Undo',flush=True)
        print('PASS actual blank record, shared kind and projection, exact projection undo/redo, peer record',flush=True)
    finally:p.context.close()

def cad(browser,url,evidence=None,via_landing=False):
    p=new_page(browser,url,'fidget-cube',1440,1800,via_landing=via_landing)
    try:
        q=wait(p,('knurl density','18 diagonal passes'),False,require_raster=True,timeout=420);initial=export(p,'fidget-cube');old=q['rasterHash'];hit(p,q,'5','knurl density');edit(p,'8');r=wait(p,('30 diagonal passes',),True,after=q['count'],require_raster=True,timeout=420);assert r['rasterHash']!=old and export(p,'fidget-cube')!=initial
        if evidence is not None:evidence['cad-density-8.png']=p.screenshot(type='png',full_page=False)
        p.locator('#cv').focus();key(p,'Control+z');s=wait(p,('18 diagonal passes',),False,after=r['count'],require_raster=True,timeout=420);assert s['rasterHash']==old and export(p,'fidget-cube')==initial
        print('PASS real CNC parameter 5→8, 18→30 paths, changed raster and exact GID/raster undo',flush=True)
    finally:p.context.close()

def fault(browser,root,path):
    server,url=serve(root,path);p=new_page(browser,url,'odd-squares',1200,850)
    try:
        end=time.monotonic()+180;failure=None
        while time.monotonic()<end:
            q=p.evaluate('()=>({failed:window.__coreQA.failed,count:window.__coreQA.frames.length})')
            if q['failed']:failure=q['failed'];assert q['count']==0;break
            p.wait_for_timeout(200)
        assert server.served and failure is not None and 'SHA-256' in str(failure),(path,server.served,failure)
        print('PASS rejected corrupted exact asset',path,flush=True)
    finally:p.context.close();server.shutdown();server.server_close()

def main():
    viewport_predicate_check()
    a=argparse.ArgumentParser();a.add_argument('--browser',choices=['chromium','webkit'],required=True);a.add_argument('--dist',type=Path,required=True);a.add_argument('--evidence-dir',type=Path,help='Optional successful actual viewport PNGs only');a.add_argument('--landing',action='store_true');args=a.parse_args();root=args.dist.resolve();man=next((root/'wasm-v1/runtime').glob('manifest-*.json'));m=json.loads(man.read_text());assert m['profile']=='current-native-core' and not m['ciHarness'] and not m['sourceReader'] and m['wasmInput']=='verified-bytes'
    evidence={} if args.evidence_dir is not None else None
    server,url=serve(root)
    try:
        with sync_playwright() as pw:
            b=getattr(pw,args.browser).launch(headless=True)
            try:
                math(b,url,evidence,via_landing=args.landing);kind(b,url);cad(b,url,evidence,via_landing=args.landing)
                paths=['/'+str(man.relative_to(root)),*['/wasm-v1/'+p for p in [m['wasmGzip']['parts'][0]['path'],m['modules']['parts'][0]['path'],m['fonts'][0]['path'],m['fixtures'][0]['path']]]]
                for path in paths:fault(b,root,path)
                p=new_page(b,url,'odd-squares',1200,850)
                try:wait(p,('10','165'),False)
                finally:p.context.close()
                print('PASS fresh valid runtime after corrupted isolated sessions',args.browser,flush=True)
            finally:b.close()
    finally:server.shutdown();server.server_close()
    # Keep only real passing UI screenshots, no graph exports or executable
    # data. Capture bytes stay private/in-memory until all tests have passed.
    if evidence is not None:
        assert set(evidence)=={'math-notebook.png','cad-density-8.png'}
        assert all(data.startswith(b'\x89PNG\r\n\x1a\n') for data in evidence.values())
        args.evidence_dir.mkdir(parents=True,exist_ok=True)
        for name,data in evidence.items():
            file=args.evidence_dir/(args.browser+'-'+name)
            with file.open('xb') as output:output.write(data)
            print('PASS actual viewport evidence',file.name,len(data),hashlib.sha256(data).hexdigest(),flush=True)
if __name__=='__main__':main()
