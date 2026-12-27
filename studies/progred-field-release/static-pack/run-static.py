#!/usr/bin/env python3
"""CI only: actual static AOT editor math and optional current CNC regression.
Use dist built with --ci-harness, a new evidence directory and existing CHROMIUM.
No network upload/deployment or changes to any source tree.
"""
from http.server import SimpleHTTPRequestHandler,ThreadingHTTPServer
from threading import Thread,Lock
from pathlib import Path
from urllib.parse import urlparse
from playwright.sync_api import sync_playwright
from field_navigation import choose_reload
import argparse,json,os,time,hashlib,sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'browser-spike'))
from pointer_probe import pointer_probe
from source_probe import source_probe

p=argparse.ArgumentParser();p.add_argument('dist',type=Path);p.add_argument('out',type=Path);args=p.parse_args()
root=args.dist.resolve();out=args.out.resolve();out.mkdir(parents=True,exist_ok=False)
manifest_file=next((root/'wasm-v1/runtime').glob('manifest-*.json'));manifest=json.loads(manifest_file.read_text())
profile=manifest['profile'];text_backend=manifest.get('textBackend','fallback');fixture_ids=[f['id'] for f in manifest['fixtures']]
assert manifest.get('wasmInput')=='verified-bytes','Expected direct verified Wasm input'
domains=manifest.get('domainFixtures',False)
source_reader=manifest.get('sourceReader',False)
assert source_reader and domains
expected=(['odd-squares','fidget-cube']+(['nonogram','evidence','programmable-slice'] if domains else [])+(['editor-source'] if source_reader else [])) if profile=='current' else ['odd-squares']
assert not domains or (profile=='current' and text_backend=='browser')
assert profile=='current' and fixture_ids==expected+['woven-orb','fidget-cube-ideal','fidget-cube-ideal-160'] and manifest['ciHarness'] is True,'Wrong CI profile or production build'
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
        rec={'path':target,'tampered':target==self.server.tamper}
        with self.server.audit_lock:self.server.audit.append(rec)
        if rec['tampered']:
            original=(root/target.lstrip('/')).read_bytes()
            original_sha=hashlib.sha256(original).hexdigest()
            assert original_sha==self.server.expected_sha,'server input chunk must be exact'
            bad=bytes([original[0]^1])+original[1:]
            rec.update(original_sha=original_sha,actual_sha=hashlib.sha256(bad).hexdigest(),bytes=len(bad),completed=False)
            self.send_response(200);self.send_header('Content-Type','application/octet-stream');self.send_header('Content-Length',str(len(bad)));self.end_headers()
            self.wfile.write(bad);self.wfile.flush();rec['completed']=True
            print('CORRUPTION SERVED',json.dumps(rec),flush=True);return
        return super().do_GET()

def start_server(tamper=None,expected_sha=None):
    s=ThreadingHTTPServer(('127.0.0.1',0),H)
    s.tamper=tamper;s.expected_sha=expected_sha;s.audit=[];s.audit_lock=Lock()
    Thread(target=s.serve_forever,daemon=True).start()
    return s,f'http://127.0.0.1:{s.server_port}'

s,base=start_server();page_path='/wasm-v1/browser-spike/editor.html'
errors=[];requests=[];results={}

def open_page(browser,log=True,origin=base,negative_console=None,negative_errors=None):
    page=browser.new_page(viewport={'width':1440,'height':1900} if profile=='current' else {'width':1200,'height':850})
    page.add_init_script("""(() => {
        const c={browser:0,other:0};window.__actualTextDraws=c;
        const old=CanvasRenderingContext2D.prototype.fillText;
        CanvasRenderingContext2D.prototype.fillText=function(...a){
            if(this.font.includes('Progred Browser'))c.browser++;else c.other++;
            return old.apply(this,a);
        };
    })();""")
    if log:
        page.on('console',lambda m:print('console',m.type,m.text[:200],flush=True))
        page.on('pageerror',lambda e:errors.append(str(e)))
    if negative_console is not None:
        page.on('console',lambda m:(negative_console.append({'type':m.type,'text':m.text[:500]}),print('negative console',m.type,m.text[:500],flush=True)))
        page.on('pageerror',lambda e:negative_errors.append(str(e)))
    page.context.on('request',lambda req:requests.append(req.url))
    # New pins ignore all old query overrides, including profile and arbitrary document.
    page.goto(origin+page_path+'?assetBase=https%3A%2F%2Finvalid.example%2F&bundle=https%3A%2F%2Finvalid.example%2Farchive&aot=0&forward=0&document=https%3A%2F%2Finvalid.example%2Fgid#invalid-fixture')
    if not page.evaluate('crossOriginIsolated && typeof SharedArrayBuffer === "function"'):raise RuntimeError('Cross-origin isolation required')
    return page

def probe(page,slug):
    prefix='editor-cnc' if slug=='fidget-cube' else 'editor' if slug=='odd-squares' else 'editor-'+slug
    deadline=time.monotonic()+(1200 if slug in ('fidget-cube','programmable-slice','editor-source') else 480 if domains else 360);old=''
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
    label=page.locator('header em').inner_text()
    assert ('browser-native text' if text_backend=='browser' else 'unshaped') in label,label
    page.screenshot(path=str(out/(prefix+'-before.png')))
    page.evaluate('''() => {window.editor.harnessPause=true;window.probeResult=null;window.editor.probe().then(r=>window.probeResult=r,e=>window.probeResult={verified:false,error:String(e)});}''')
    deadline=time.monotonic()+(1200 if slug in ('fidget-cube','programmable-slice','editor-source') else 480 if domains else 240);r=None
    while time.monotonic()<deadline:
        st=page.evaluate('({stage:window.editor.testStage,result:window.probeResult})')
        if st.get('stage') in ('after-edit','browser-text','browser-newline','domain-plain','domain-delete','source-expanded','source-focused','proof-collapsed'):
            page.screenshot(path=str(out/(prefix+'-'+st['stage']+'.png')));page.evaluate('()=>{window.editor.testStage=null;window.editor.resumeProbe()}')
        if st.get('result') is not None:r=st['result'];break
        if errors:raise RuntimeError(errors[-1])
        page.wait_for_timeout(100)
    if not r or not r.get('verified'):raise RuntimeError(slug+' edit/undo regression failed: '+str(r))
    if slug=='fidget-cube':
        assert r['initialCnc']['verified'] and r['initialCnc']['paths']==18 and r['initialCnc']['pointsPerPass']==73
        assert r['editedCnc']['verified'] and r['editedCnc']['paths']==30 and r['editedCnc']['pointsPerPass']==73
        assert r['initialImages']==r['undoImages'] and r['initialImages']!=r['editedImages']
    if slug=='editor-source':
        assert r['initial']==r['restored'] and not r['dirtyAfter'] and not r['dirtyUndo']
        assert r['theoremPartitions']==4
        hierarchy=r['theoremHierarchy']
        assert hierarchy['verified'] and hierarchy['name']=='mapPaths_rows' and hierarchy['refolded']
        assert hierarchy['statementY']<hierarchy['binderY']<hierarchy['conclusionY']<hierarchy['captionY']<hierarchy['proofY'] and hierarchy['indent']>0
        assert hierarchy['disclosureVerified'], 'Actual proof disclosure did not survive pointer, keyboard and undo checks'
        assert not r['proofChecked'], 'Source presentation is not a proof validation'
        r['sourceExport']=source_probe(page,out,prefix,r)
    else:
        assert r['initial']==r['restored'] and r['initial']!=r['changed'] and r['dirtyAfter'] and not r['dirtyUndo']
    assert r.get('textBackend','fallback')==text_backend
    if text_backend=='browser' and slug=='odd-squares':assert r['browserText']['verified']
    if slug in ('nonogram','evidence','programmable-slice'):
        assert r['domain']==slug and r['initialCheck']['verified'] and r['editedCheck']['verified'] and r['undoCheck']['verified']
        if slug=='nonogram':assert r['alternateProjectionVerified'] and r['initialCheck']['a1']==1 and r['editedCheck']['a1']==2
        if slug=='evidence':assert r['removedCheck']['challenges']==0 and r['initialEdges']!=r['editedEdges']
        if slug=='programmable-slice':assert r['editedCheck']['hatch']<r['initialCheck']['hatch'] and r['initialImages']==r['undoImages'] and r['initialImages']!=r['editedImages']
    draws=page.evaluate('window.__actualTextDraws')
    assert (draws['browser']>0 and draws['other']==0) if text_backend=='browser' else (draws['other']>0 and draws['browser']==0),draws
    r['actualTextDraws']=draws
    if profile=='current' and slug=='odd-squares':
        r['pointer']=pointer_probe(page,out,prefix)
    page.screenshot(path=str(out/(prefix+'-undo.png')))
    (out/(prefix+'-evidence.json')).write_text(json.dumps(r,indent=2));results[slug]={'verified':True,'timing':r['timing']}


def wait_cnc_renderer(page,mode):
    # The legacy six-domain probe asserts certified pure Lean reference geometry.
    # The production profile defaults to exact-f64; prove that it actually paints
    # before choosing the reference mode through the genuine renderer selector.
    deadline=time.monotonic()+1200;last={}
    while time.monotonic()<deadline:
        last=page.evaluate("""mode=>{
          const e=window.editor,f=e?.frame;
          if(e?.failed)return {failed:e.failed};
          if(!e?.ready||!f||f.busy||(f.progressive||[]).length)return {ok:false,busy:f?.busy,status:document.querySelector('#status')?.textContent};
          const ts=e.texts(),items=[];
          function visit(s,x=0,y=0){
            if(s[0]==='group'||s[0]==='clip')for(const c of s[3])visit(c,x+s[1],y+s[2]);
            else if(s[0]==='shape'&&s[1][0]==='raster')items.push({s:s[1],x,y});
          }
          visit(e.held.scene);
          const exact=ts.filter(t=>t.text.includes('Exact F64 · browser kernel'));
          const pure=ts.filter(t=>t.text.includes('Pure Lean fallback'));
          const labels=mode==='exact-f64'?exact:pure;
          const rasters=items.filter(({s,x,y})=>s[5]===96&&s[6]===96&&labels.some(t=>t.x>=x+s[1]&&t.x<=x+s[1]+s[3]&&t.y>=y+s[2]&&t.y<=y+s[2]+s[4]));
          const selected=document.querySelector('#renderer').value;
          const note=document.querySelector('#renderer-note').textContent;
          const ok=selected===mode&&f.field?.backend===mode&&rasters.length===1&&
            !items.some(({s})=>s[5]===512&&s[6]===512)&&
            (mode==='exact-f64'?exact.length>0&&!pure.length&&f.field.accepted>0&&note==='Exact F64 result':
              pure.length>0&&!exact.length&&f.field.accepted===0);
          return {ok,selected,note,field:f.field,labels:labels.map(t=>t.text),rasters:rasters.length};
        }""",mode)
        if last.get('failed') or errors:raise RuntimeError(str(last.get('failed') or errors[-1]))
        if last.get('ok'):return last
        page.wait_for_timeout(200)
    raise RuntimeError(f'{mode} CNC renderer failed verification: {last}')

def choose_cnc_renderer(page,mode):
    choose_reload(page,'#renderer',mode,'fidget-cube',mode,True)
    return wait_cnc_renderer(page,mode)

def corruption_probe(browser,part,label='corruption'):
    target='/wasm-v1/'+part['path']
    # A new origin/port and browser context rule out cache and stale-page state.
    negative,origin=start_server(target,part['sha256'])
    bad=None;state={};console=[];page_errors=[];evidence={}
    try:
        bad=open_page(browser,False,origin,console,page_errors)
        deadline=time.monotonic()+60;old=None
        while time.monotonic()<deadline:
            state=bad.evaluate("""() => ({ready:window.editor?.ready??false,hasFrame:!!window.editor?.frame,
              timing:window.editor?.timing??{},failed:window.editor?.failed??null,
              startup:window.editor?.startup??null,status:document.querySelector('#status')?.textContent,
              overlay:document.querySelector('#overlay')?.textContent})""")
            if state!=old:print('negative state',json.dumps(state),flush=True);old=state
            phases=(state.get('startup') or {}).get('phases',[])
            if state['ready'] or state['hasFrame'] or any(p in phases for p in ('wasm-verified','runtime-script-executing','runtime-initialized','editor-ready')):
                raise RuntimeError('Corrupt runtime asset reached runtime startup')
            if (state.get('startup') or {}).get('failure') or state.get('failed') or page_errors:break
            bad.wait_for_timeout(100)
        else:raise RuntimeError('Corruption test timeout; no structured failure')
        with negative.audit_lock:audit=list(negative.audit)
        served=[r for r in audit if r['path']==target and r.get('completed')]
        assert served,'no corrupted response was fully served'
        original_hash=part['sha256'];actual_hash=served[-1]['actual_sha']
        assert all(r['original_sha']==original_hash and r['actual_sha']==actual_hash and r['bytes']==part['bytes'] for r in served)
        assert actual_hash!=original_hash
        f=(state.get('startup') or {}).get('failure') or {}
        assert f.get('code')=='HASH_MISMATCH' and f.get('phase')=='preparing-runtime',f
        assert f.get('path')==part['path'] and f.get('expected')==original_hash and f.get('actual')==actual_hash,f
        assert 'SHA-256 mismatch' in f.get('data','') and state.get('failed'),state
        assert not state['ready'] and not state['hasFrame'] and 'runtimeReadyMs' not in state.get('timing',{})
        assert not any(r['path'].startswith('/wasm-v1/runtime/library-gzip-') or r['path'].startswith('/wasm-v1/runtime/fixture-') for r in audit),'corrupt runtime fetched modules or fixture'
        assert not page_errors,page_errors
        evidence['verified']=True
        return origin
    finally:
        with negative.audit_lock:audit=list(negative.audit)
        evidence.update(state=state,serverAudit=audit,console=console,pageErrors=page_errors,target=target)
        (out/(label+'-evidence.json')).write_text(json.dumps(evidence,indent=2))
        if bad:
            try:bad.screenshot(path=str(out/(label+'-result.png')))
            except Exception as e:print('negative screenshot unavailable',e,flush=True)
            try:bad.context.close()
            except Exception as e:print('negative context close',e,flush=True)
        negative.shutdown();negative.server_close()

try:
  with sync_playwright() as pw:
    exe=os.getenv('CHROMIUM',pw.chromium.executable_path)
    b=pw.chromium.launch(executable_path=exe,headless=True,args=['--no-sandbox','--disable-dev-shm-usage'])
    try:
      page=open_page(b);probe(page,'odd-squares')
      if profile=='current':
        # Every fixture is selected through the real pinned dropdown; no
        # arbitrary URL overrides or separate JavaScript domain application.
        for slug in expected[1:]:
            choose_reload(page,'#document',slug,slug,'exact-f64',True)
            assert urlparse(page.url).fragment==slug and not urlparse(page.url).query
            if slug=='fidget-cube':
                assert manifest['defaultRenderer']=='exact-f64'
                assert page.locator('#renderer').input_value()=='exact-f64'
                default=wait_cnc_renderer(page,'exact-f64')
                page.screenshot(path=str(out/'editor-cnc-default-f64.png'))
                reference=choose_cnc_renderer(page,'lean')
                probe(page,slug)  # unchanged typed CNC, raster, dirty and exact GID undo checks
                returned=choose_cnc_renderer(page,'exact-f64')
                results[slug]['defaultRenderer']=default
                results[slug]['explicitReference']=reference
                results[slug]['restoredDefault']=returned
            else:
                probe(page,slug)
      page.close()
      if errors:raise RuntimeError(errors[-1])
      # Corrupt first Wasm chunk in a fresh context; must fail closed before init.
      negative_origins=[corruption_probe(b,manifest['wasmGzip']['parts'][0])]
      text_corruption=False
      if text_backend=='browser':
          negative_origins.append(corruption_probe(b,manifest['textCore'],'text-core-corruption'))
          negative_origins.append(corruption_probe(b,manifest['fonts'][0],'text-font-corruption'))
          text_corruption=True
      if any(not (u.startswith(base+'/') or any(u.startswith(o+'/') for o in negative_origins) or u.startswith('blob:') or u.startswith('data:')) for u in requests):raise RuntimeError('Unexpected network request '+str(requests))
      assert not any('/runtime/verified-wasm-bytes-only.wasm' in u for u in requests),'Wasm input unexpectedly fetched raw URL'
      assert list(results)==expected
      result={'verified':True,'profile':profile,'textBackend':text_backend,'domainFixtures':domains,'sourceReader':source_reader,'textCorruptionRejected':text_corruption,'fixtures':results,'additionalAnalyticFixture':'woven-orb','corruptionRejected':True,'allRequestsSameOrigin':True,'verifiedByteInput':True,'releaseVersion':manifest['version']}
      (out/'static-pack-evidence.json').write_text(json.dumps(result,indent=2));print(json.dumps(result,indent=2))
    finally:b.close()
finally:s.shutdown();s.server_close()
