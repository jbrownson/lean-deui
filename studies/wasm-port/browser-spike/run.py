"""Real Chromium regression; failed assertions/timeouts/JS errors fail CI."""
from http.server import SimpleHTTPRequestHandler,ThreadingHTTPServer
from threading import Thread
from pathlib import Path
from playwright.sync_api import sync_playwright
import os,json,time,sys
from urllib.parse import urlsplit,parse_qs
from pointer_probe import pointer_probe
from source_probe import source_probe
os.chdir(Path(__file__).resolve().parent.parent)
class H(SimpleHTTPRequestHandler):
    protocol_version='HTTP/1.1'
    def end_headers(self):
        self.send_header('Cross-Origin-Opener-Policy','same-origin')
        self.send_header('Cross-Origin-Embedder-Policy','require-corp')
        super().end_headers()
    def log_message(self,*args):pass
s=ThreadingHTTPServer(('127.0.0.1',0),H)
Thread(target=s.serve_forever,daemon=True).start()
verified=False
target=os.getenv('WASM_PAGE','probe.html')
# Historical fixture probes intentionally retain deterministic logical bounds.
if target.startswith('editor.html'):
    target+=('&' if '?' in target else '?')+'capture=1'
slug=parse_qs(urlsplit(target).query).get('document',['odd-squares'])[0]
cad=slug=='fidget-cube'
reader=slug=='editor-source'
domain=slug in ('nonogram','evidence','programmable-slice') or reader
text_backend='browser' if parse_qs(urlsplit(target).query).get('text')==['browser'] else 'fallback'
progressive=parse_qs(urlsplit(target).query).get('progressive')==['1']
stock_production=parse_qs(urlsplit(target).query).get('stockProduction')==['1']
prefix='editor-stock-production' if stock_production else 'editor-progressive' if progressive else ('editor-cnc' if cad else 'editor-'+slug if domain else 'editor')
with sync_playwright() as p:
    local=Path.cwd()/'browser-deb/root/usr/lib/chromium/chromium-headless-shell'
    exe=os.getenv('CHROMIUM',str(local) if local.exists() else p.chromium.executable_path)
    b=p.chromium.launch(executable_path=exe,headless=True,args=['--no-sandbox','--disable-dev-shm-usage'])
    page=b.new_page(viewport={'width':1440,'height':1900} if cad or domain else {'width':1200,'height':850});errors=[]
    page.on('console',lambda m:print('console',m.type,m.text[:700],flush=True))
    page.on('pageerror',lambda e:(errors.append(str(e)),print('pageerror',e,flush=True)))
    try:
        if target.startswith('editor.html'):
            page.add_init_script("""(() => {
                const c={browser:0,other:0};window.__actualTextDraws=c;
                const old=CanvasRenderingContext2D.prototype.fillText;
                CanvasRenderingContext2D.prototype.fillText=function(...a){
                    if(this.font.includes('Progred Browser'))c.browser++;else c.other++;
                    return old.apply(this,a);
                };
            })();""")
        page.goto(f'http://127.0.0.1:{s.server_port}/browser-spike/{target}')
        isolated=page.evaluate('crossOriginIsolated');print('isolated',isolated,flush=True)
        if not isolated:raise RuntimeError('SharedArrayBuffer requires cross-origin isolation')
        start=time.monotonic();old='';editor=target.startswith('editor.html')
        while time.monotonic()-start<1200:
            page.wait_for_timeout(1000);stat=page.locator('#status').inner_text()
            if stat!=old:print('status',stat,flush=True);old=stat
            if errors:raise RuntimeError(errors[-1])
            if editor:
                st=page.evaluate('({ready:window.editor?.ready,busy:window.editor?.frame?.busy,failed:window.editor?.failed})')
                if st.get('failed'):raise RuntimeError(st['failed'])
                if not st.get('ready') or st.get('busy'):continue
                label=page.locator('header em').inner_text()
                assert ('browser-native text' if text_backend=='browser' else 'unshaped') in label
                print('READY',time.monotonic()-start,flush=True);page.screenshot(path=f'browser-spike/{prefix}-before.png')
                page.evaluate('''() => {window.editor.harnessPause=true;window.probeResult=null;window.editor.probe().then(r=>window.probeResult=r,e=>window.probeResult={verified:false,error:String(e)});}''')
                deadline=time.monotonic()+(1200 if cad or slug in ('programmable-slice','editor-source') else 480)
                while time.monotonic()<deadline:
                    state=page.evaluate('({stage:window.editor.testStage,result:window.probeResult})')
                    if state.get('stage') in ('after-edit','browser-text','browser-newline','domain-plain','domain-delete','source-expanded','source-focused','proof-collapsed'):
                        stage=state['stage'];page.screenshot(path=f'browser-spike/{prefix}-{stage}.png')
                        page.evaluate('()=>{window.editor.testStage=null;window.editor.resumeProbe()}')
                    if state.get('result') is not None:r=state['result'];break
                    if errors:raise RuntimeError(errors[-1])
                    page.wait_for_timeout(150)
                else:r={'verified':False,'error':'edit/undo probe timeout'}
                if r.get('verified'):
                    draws=page.evaluate('window.__actualTextDraws')
                    assert (draws['browser']>0 and draws['other']==0) if text_backend=='browser' else (draws['other']>0 and draws['browser']==0),draws
                    r['actualTextDraws']=draws
                    assert r.get('textBackend')==text_backend,r
                    if text_backend=='browser' and not cad and not domain:assert r['browserText']['verified'],r
                    if domain and not reader:assert r['domain']==slug and r['initialCheck']['verified'] and r['editedCheck']['verified'] and r['undoCheck']['verified'],r
                    if reader:r['sourceExport']=source_probe(page,Path('browser-spike'),prefix,r)
                    if parse_qs(urlsplit(target).query).get('forward')==['1'] and slug=='odd-squares':
                        r['pointer']=pointer_probe(page,Path('browser-spike'),prefix)
                print(json.dumps(r),flush=True);verified=bool(r.get('verified'))
                Path(f'browser-spike/{prefix}-evidence.json').write_text(json.dumps(r,indent=2))
                page.screenshot(path=f'browser-spike/{prefix}-undo.png' if verified else f'browser-spike/{prefix}-probe-failed.png');break
            else:
                r=page.evaluate('window.testResult')
                if r is not None:
                    print(json.dumps(r),flush=True);verified=bool(r.get('verified'))
                    Path('browser-spike/probe-evidence.json').write_text(json.dumps(r,indent=2))
                    page.screenshot(path='browser-spike/probe-result.png');break
        else:raise RuntimeError('Startup timeout')
    except Exception as e:
        print('FAILED:',e,flush=True);page.screenshot(path=f'browser-spike/{prefix}-failed.png' if target.startswith('editor.html') else 'browser-spike/browser-failed.png')
    finally:b.close()
s.shutdown();s.server_close()
sys.exit(0 if verified and not errors else 1)
