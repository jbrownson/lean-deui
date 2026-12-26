from http.server import SimpleHTTPRequestHandler,ThreadingHTTPServer
from threading import Thread
from pathlib import Path
from playwright.sync_api import sync_playwright
import os,json,time
os.chdir(Path(__file__).resolve().parent.parent)
class H(SimpleHTTPRequestHandler):
 protocol_version='HTTP/1.1'
 def end_headers(self):
  self.send_header('Cross-Origin-Opener-Policy','same-origin');self.send_header('Cross-Origin-Embedder-Policy','require-corp');super().end_headers()
 def log_message(self,*args):pass
s=ThreadingHTTPServer(('127.0.0.1',0),H);Thread(target=s.serve_forever,daemon=True).start()
with sync_playwright() as p:
 exe=os.getenv('CHROMIUM',str(Path.cwd()/'browser-deb/root/usr/lib/chromium/chromium-headless-shell'))
 b=p.chromium.launch(executable_path=exe,headless=True,args=['--no-sandbox','--disable-dev-shm-usage'])
 page=b.new_page(viewport={'width':1200,'height':850});page.on('console',lambda m:print('console',m.type,m.text[:700],flush=True));page.on('pageerror',lambda e:print('pageerror',e,flush=True))
 target=os.getenv('WASM_PAGE','probe.html');page.goto(f'http://127.0.0.1:{s.server_port}/browser-spike/{target}');print('isolated',page.evaluate('crossOriginIsolated'),flush=True)
 start=time.monotonic();old='';editor=target.startswith('editor.html')
 while time.monotonic()-start<1200:
  page.wait_for_timeout(1000);stat=page.locator('#status').inner_text()
  if stat!=old:print('status',stat,flush=True);old=stat
  if editor:
   st=page.evaluate('({ready:window.editor?.ready,busy:window.editor?.frame?.busy,failed:window.editor?.failed})')
   if st.get('failed'):print('FAILED',st['failed'],flush=True);break
   if st.get('ready') and not st.get('busy'):
    print('READY',time.monotonic()-start,flush=True);page.screenshot(path='browser-spike/editor-before.png')
    try:r=page.evaluate('window.editor.probe()');print(json.dumps(r),flush=True);Path('browser-spike/editor-evidence.json').write_text(json.dumps(r,indent=2));page.screenshot(path='browser-spike/editor-undo.png')
    except Exception as e: print('PROBE_FAILED',e,flush=True);page.screenshot(path='browser-spike/editor-probe-failed.png')
    break
  else:
   r=page.evaluate('window.testResult')
   if r is not None:print(json.dumps(r),flush=True);page.screenshot(path='browser-spike/probe-result.png');break
 else:print('TIMEOUT',flush=True);page.screenshot(path='browser-spike/timeout.png')
 b.close()
