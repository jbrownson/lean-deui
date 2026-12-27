#!/usr/bin/env python3
"""Sequential static actual exact CAM-column audit, using the prior verified raw editor probe.
Separate CI harness only; never a deployment."""
import argparse,hashlib,json,os,time
from pathlib import Path
from threading import Thread
from urllib.parse import urlparse
from http.server import SimpleHTTPRequestHandler,ThreadingHTTPServer
from playwright.sync_api import sync_playwright
from field_navigation import wait_controls

p=argparse.ArgumentParser();p.add_argument('dist',type=Path);p.add_argument('out',type=Path);args=p.parse_args()
root=args.dist.resolve();out=args.out.resolve();out.mkdir(parents=True,exist_ok=False)
manifest=json.loads(next((root/'wasm-v1/runtime').glob('manifest-*.json')).read_text())
assert manifest['ciHarness'] is True and manifest['defaultRenderer']=='exact-f64' and manifest['idealSweep'] is True and manifest['columnPreview'] is True
class H(SimpleHTTPRequestHandler):
    def __init__(self,*a,**kw):super().__init__(*a,directory=str(root),**kw)
    def end_headers(self):
        self.send_header('Cross-Origin-Opener-Policy','same-origin')
        self.send_header('Cross-Origin-Embedder-Policy','require-corp')
        self.send_header('Cross-Origin-Resource-Policy','same-origin')
        self.send_header('Cache-Control','no-store');super().end_headers()
    def log_message(self,*args):pass
    def do_GET(self):
        target=urlparse(self.path).path
        if target==self.server.tamper:
            raw=(root/target.lstrip('/')).read_bytes()
            assert hashlib.sha256(raw).hexdigest()==self.server.expected
            data=raw[:-1]+bytes([raw[-1]^1])
            self.send_response(200);self.send_header('Content-Type','application/octet-stream')
            self.send_header('Content-Length',str(len(data)));self.end_headers()
            self.wfile.write(data);self.wfile.flush();self.server.corrupt_served=True
            return
        return super().do_GET()

def start(key=None):
    s=ThreadingHTTPServer(('127.0.0.1',0),H)
    d=manifest['columnAsset'] if key else None
    s.tamper='/wasm-v1/'+d['path'] if d else None
    s.expected=d['sha256'] if d else None;s.corrupt_served=False
    Thread(target=s.serve_forever,daemon=True).start()
    return s,'http://127.0.0.1:'+str(s.server_port)

def run(browser,doc,audit='column-audit',corrupt=None):
    mode='exact-f64'
    server,origin=start(corrupt)
    name=doc+'-'+mode+'-'+audit
    page=browser.new_page(viewport={'width':1440,'height':1900});errors=[];requests=[]
    page.add_init_script("sessionStorage.setItem('progred-ci-field-audit',"+json.dumps(audit)+")")
    page.on('pageerror',lambda e:errors.append(str(e)))
    page.on('console',lambda m:print(name,m.type,m.text[:200],flush=True))
    page.context.on('request',lambda r:requests.append(r.url))
    try:
        # Default exact mode uses no extra fragment. Fidget explicitly selected.
        page.goto(origin+'/wasm-v1/browser-spike/editor.html#'+doc+('~'+mode if mode!='exact-f64' else ''))
        assert page.evaluate('crossOriginIsolated&&typeof SharedArrayBuffer==="function"')
        wait_controls(page,doc,mode,True)
        assert page.locator('#renderer').input_value()==mode
        deadline=time.monotonic()+1200
        while time.monotonic()<deadline:
            st=page.evaluate('({ready:window.editor?.ready,busy:window.editor?.frame?.busy,failed:window.editor?.failed})')
            if st.get('failed') or errors:raise RuntimeError(str(st.get('failed') or errors))
            if st.get('ready') and not st.get('busy'):break
            page.wait_for_timeout(100)
        else:raise RuntimeError('analytic editor startup timeout')
        page.screenshot(path=str(out/(name+'-before.png')))
        page.evaluate('''() => {window.editor.harnessPause=true;window.probeResult=null;window.editor.probe().then(r=>window.probeResult=r,e=>window.probeResult={verified:false,error:String(e)});}''')
        deadline=time.monotonic()+1200
        while time.monotonic()<deadline:
            st=page.evaluate('({result:window.probeResult,stage:window.editor.testStage})')
            if st.get('stage')=='after-edit':
                page.screenshot(path=str(out/(name+'-edited.png')))
                page.evaluate('()=>{window.editor.testStage=null;window.editor.resumeProbe()}')
            if st.get('result') is not None:r=st['result'];break
            if errors:raise RuntimeError(str(errors))
            page.wait_for_timeout(100)
        else:raise RuntimeError('analytic probe timeout')
        (out/(name+'.json')).write_text(json.dumps(r,indent=2))
        assert r['verified'],r
        if audit=='column-stale':assert r['exactGidUndo'] and r['held']['held'] and any(e.get('stale') for e in r['dropped'])
        elif audit=='column-corrupt':assert r['fallbackExact'] and server.corrupt_served
        elif audit in ('column-echo','column-bracket'):assert r['fallbackExact']
        else:
            assert r['exactResolvedCam'] and r['exactTypedGcode'] and r['exactGidUndo']
            assert [t['edit'] for t in r['trials']]==(['size'] if audit=='column-pure' else ['size','density','material','face'])
        assert not errors,errors
        assert all(u.startswith(origin+'/') or u.startswith('blob:') or u.startswith('data:') for u in requests),requests
        assert not any('/runtime/verified-wasm-bytes-only.wasm' in u for u in requests)
        page.screenshot(path=str(out/(name+'-undo.png')))
        print(name,'VERIFIED',r.get('timing'),flush=True)
        return r
    finally:
        page.context.close();server.shutdown();server.server_close()

results={}
with sync_playwright() as pw:
    browser=pw.chromium.launch(executable_path=os.getenv('CHROMIUM',pw.chromium.executable_path),headless=True,args=['--no-sandbox','--disable-dev-shm-usage'])
    try:
        for audit in ('column-pure','column-audit','column-stale','column-echo','column-bracket','column-corrupt'):
            results[audit]=run(browser,'fidget-cube',audit,audit=='column-corrupt')
    finally:browser.close()
pure,fast=results['column-pure'],results['column-audit']
assert pure['baseEvidence']==fast['baseEvidence']
p0,f0=pure['trials'][0],fast['trials'][0]
for key in ('images','gcodeHash','camPolylineHash','documentHash'):
    assert p0[key]==f0[key],(key,'actual static pure/column parity')
summary={'verified':True,'releaseVersion':manifest['version'],'wholeRasterPolylineGcodeGidParity':True,'results':results,
 'pureSizeSettledMs':p0['settledMs'],'columnsSizeSettledMs':f0['settledMs']}
(out/'column-audit-evidence.json').write_text(json.dumps(summary,indent=2))
