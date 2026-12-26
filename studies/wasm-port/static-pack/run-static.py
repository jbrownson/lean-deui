#!/usr/bin/env python3
"""CI only: actual static AOT editor math and optional current CNC regression.
Use dist built with --ci-harness, a new evidence directory and existing CHROMIUM.
No network upload/deployment or changes to any source tree.
"""
from http.server import SimpleHTTPRequestHandler,ThreadingHTTPServer
from threading import Thread
from pathlib import Path
from urllib.parse import urlparse
from playwright.sync_api import sync_playwright
import argparse,json,os,time

p=argparse.ArgumentParser();p.add_argument('dist',type=Path);p.add_argument('out',type=Path);args=p.parse_args()
root=args.dist.resolve();out=args.out.resolve();out.mkdir(parents=True,exist_ok=False)
manifest_file=next((root/'wasm-v1/runtime').glob('manifest-*.json'));manifest=json.loads(manifest_file.read_text())
profile=manifest['profile'];fixture_ids=[f['id'] for f in manifest['fixtures']]
expected=['odd-squares','fidget-cube'] if profile=='current' else ['odd-squares']
assert profile in ('baseline','current') and fixture_ids==expected and manifest['ciHarness'] is True,'Wrong CI profile or production build'
class H(SimpleHTTPRequestHandler):
    protocol_version='HTTP/1.1'
    def __init__(self,*a,**kw):super().__init__(*a,directory=str(root),**kw)
    def end_headers(self):
        if urlparse(self.path).path.startswith('/wasm-v1'):
            self.send_header('Cross-Origin-Opener-Policy','same-origin')
            self.send_header('Cross-Origin-Embedder-Policy','require-corp')
            self.send_header('Cross-Origin-Resource-Policy','same-origin')
        self.send_header('Cache-Control','no-store');super().end_headers()
    def log_message(self,*args):pass
    def do_GET(self):
        target=urlparse(self.path).path
        if target==getattr(self.server,'tamper',None):
            original=(root/target.lstrip('/')).read_bytes();bad=bytes([original[0]^1])+original[1:]
            self.send_response(200);self.send_header('Content-Type','application/octet-stream');self.send_header('Content-Length',str(len(bad)));self.end_headers();self.wfile.write(bad);return
        return super().do_GET()
s=ThreadingHTTPServer(('127.0.0.1',0),H);Thread(target=s.serve_forever,daemon=True).start()
base=f'http://127.0.0.1:{s.server_port}';page_path='/wasm-v1/browser-spike/editor.html'
errors=[];requests=[];results={}

def open_page(browser,log=True):
    page=browser.new_page(viewport={'width':1440,'height':1900} if profile=='current' else {'width':1200,'height':850})
    if log:
        page.on('console',lambda m:print('console',m.type,m.text[:200],flush=True))
        page.on('pageerror',lambda e:errors.append(str(e)))
    page.context.on('request',lambda req:requests.append(req.url))
    # New pins ignore all old query overrides, including profile and arbitrary document.
    page.goto(base+page_path+'?assetBase=https%3A%2F%2Finvalid.example%2F&bundle=https%3A%2F%2Finvalid.example%2Farchive&aot=0&forward=0&document=https%3A%2F%2Finvalid.example%2Fgid#invalid-fixture')
    if not page.evaluate('crossOriginIsolated && typeof SharedArrayBuffer === "function"'):raise RuntimeError('Cross-origin isolation required')
    return page

def probe(page,slug):
    prefix='editor-cnc' if slug=='fidget-cube' else 'editor'
    deadline=time.monotonic()+(1200 if slug=='fidget-cube' else 360);old=''
    while time.monotonic()<deadline:
        stat=page.locator('#status').inner_text();st=page.evaluate('({ready:window.editor?.ready,busy:window.editor?.frame?.busy,failed:window.editor?.failed})')
        if stat!=old:print(slug,'status',stat,flush=True);old=stat
        if errors:raise RuntimeError(errors[-1])
        if st.get('failed'):raise RuntimeError(st['failed'])
        if st.get('ready') and not st.get('busy'):break
        page.wait_for_timeout(200)
    else:raise RuntimeError(slug+' startup timeout')
    if profile=='current':
        selector=page.locator('#document')
        assert selector.is_visible()
        assert selector.locator('option').evaluate_all('(xs)=>xs.map(x=>x.value)')==fixture_ids
        assert selector.input_value()==slug
    elif page.locator('#document').count():
        assert not page.locator('#document').is_visible()
    page.screenshot(path=str(out/(prefix+'-before.png')))
    page.evaluate('''() => {window.editor.harnessPause=true;window.probeResult=null;window.editor.probe().then(r=>window.probeResult=r,e=>window.probeResult={verified:false,error:String(e)});}''')
    deadline=time.monotonic()+(1200 if slug=='fidget-cube' else 240);r=None
    while time.monotonic()<deadline:
        st=page.evaluate('({stage:window.editor.testStage,result:window.probeResult})')
        if st.get('stage')=='after-edit':
            page.screenshot(path=str(out/(prefix+'-after-edit.png')));page.evaluate('()=>{window.editor.testStage=null;window.editor.resumeProbe()}')
        if st.get('result') is not None:r=st['result'];break
        if errors:raise RuntimeError(errors[-1])
        page.wait_for_timeout(100)
    if not r or not r.get('verified'):raise RuntimeError(slug+' edit/undo regression failed: '+str(r))
    if slug=='fidget-cube':
        assert r['initialCnc']['verified'] and r['initialCnc']['paths']==18 and r['initialCnc']['pointsPerPass']==73
        assert r['editedCnc']['verified'] and r['editedCnc']['paths']==30 and r['editedCnc']['pointsPerPass']==73
        assert r['initialImages']==r['undoImages'] and r['initialImages']!=r['editedImages']
    assert r['initial']==r['restored'] and r['initial']!=r['changed'] and r['dirtyAfter'] and not r['dirtyUndo']
    page.screenshot(path=str(out/(prefix+'-undo.png')))
    (out/(prefix+'-evidence.json')).write_text(json.dumps(r,indent=2));results[slug]={'verified':True,'timing':r['timing']}

try:
  with sync_playwright() as pw:
    exe=os.getenv('CHROMIUM',pw.chromium.executable_path)
    b=pw.chromium.launch(executable_path=exe,headless=True,args=['--no-sandbox','--disable-dev-shm-usage'])
    try:
      page=open_page(b);probe(page,'odd-squares')
      if profile=='current':
        # Use the actual dropdown to activate the real second fixture.
        with page.expect_navigation(wait_until='domcontentloaded',timeout=30000):
            page.locator('#document').select_option('fidget-cube')
        assert urlparse(page.url).fragment=='fidget-cube' and not urlparse(page.url).query
        probe(page,'fidget-cube')
      page.close()
      if errors:raise RuntimeError(errors[-1])
      # Corrupt first Wasm chunk in a fresh context; must fail closed before init.
      s.tamper='/wasm-v1/'+manifest['wasmGzip']['parts'][0]['path'];bad=open_page(b,False)
      bad.wait_for_function("window.editor?.failed?.includes('SHA-256 mismatch')",timeout=30000);bad.close()
      if any(not (u.startswith(base+'/') or u.startswith('blob:') or u.startswith('data:')) for u in requests):raise RuntimeError('Unexpected network request '+str(requests))
      assert list(results)==expected
      result={'verified':True,'profile':profile,'fixtures':results,'corruptionRejected':True,'allRequestsSameOrigin':True,'releaseVersion':manifest['version']}
      (out/'static-pack-evidence.json').write_text(json.dumps(result,indent=2));print(json.dumps(result,indent=2))
    finally:b.close()
finally:s.shutdown();s.server_close()
