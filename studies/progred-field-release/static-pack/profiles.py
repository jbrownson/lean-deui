"""Strict frontend profiles for static package of verified baseline or current AOT ZIP."""
BASELINE_TREE='3061544a799a312d6b3274c4b9a0791cb6ce3a7d'
CURRENT_TREE='1851adfb481cc920e6ff5d1ddb30f2be663415c3'
PROFILES={'baseline':('odd-squares',),'current':('odd-squares','fidget-cube')}

def fixture_ids(profile,domains=False,source_reader=False):
    if domains and profile!='current':raise ValueError('domain fixtures require current profile')
    if source_reader and not domains:raise ValueError('source reader requires domain fixture profile')
    if not (profile=='current' and domains and source_reader):raise ValueError('analytic release requires current full domain profile')
    return ('odd-squares','fidget-cube','nonogram','evidence','programmable-slice','editor-source','woven-orb','fidget-cube-ideal','fidget-cube-ideal-160')

def validate_artifact_profile(z,profile,domains=False,source_reader=False):
    # Historical ZIP has neither marker. Current prepare-project writes both;
    # include them in future CI artifact upload. Explicit caller profile + exact
    # frontend + required fixture + actual runtime regression remain essential.
    names=set(z.namelist())
    if 'project/wasm-profile' in names and z.read('project/wasm-profile').decode().strip()!=profile:
        raise ValueError('artifact profile marker mismatch')
    tree=BASELINE_TREE if profile=='baseline' else CURRENT_TREE
    if 'project/wasm-source-tree' in names and z.read('project/wasm-source-tree').decode().strip()!=tree:
        raise ValueError('artifact source tree marker mismatch')
    for slug in fixture_ids(profile,domains,source_reader):
        if 'project/examples/'+slug+'.gid' not in names:raise ValueError('missing required fixture '+slug)

def replace_once(s,old,new):
    if s.count(old)!=1:raise ValueError('source drift: expected one match for '+old[:140])
    return s.replace(old,new,1)

def replace_region(s,start,end,new):
    if s.count(start)!=1 or s.count(end)!=1:raise ValueError('source drift in bounded frontend region '+start)
    a=s.index(start);b=s.index(end,a)
    return s[:a]+new+s[b:]

HEAD="""import './release-config.js';
import './chunk-stream.js';
const pin=globalThis.PROGRED_RELEASE;
const cv=document.querySelector('#cv'),status=document.querySelector('#status'),overlay=document.querySelector('#overlay');
if(!pin||!['baseline','current'].includes(pin.profile))throw Error('Unknown static runtime profile');
const forward=pin.profile==='current';
const textBackend=pin.textBackend||'fallback';
if(!['browser','fallback'].includes(textBackend))throw Error('Unknown static text backend');
const domainFixtures=pin.domainFixtures===true;
if(domainFixtures&&(!forward||textBackend!=='browser'))throw Error('Invalid domain fixture profile');
const sourceReader=pin.sourceReader===true;
if(sourceReader&&!domainFixtures)throw Error('Invalid source reader profile');
const allowed=['odd-squares','fidget-cube','nonogram','evidence','programmable-slice','editor-source','woven-orb','fidget-cube-ideal','fidget-cube-ideal-160'];
const isIdealFixture=name=>name==='fidget-cube-ideal'||name==='fidget-cube-ideal-160';
if(!forward||!domainFixtures||!sourceReader||textBackend!=='browser'||JSON.stringify(pin.rendererModes)!==JSON.stringify(['exact-f64','fidget','lean'])||pin.defaultRenderer!=='exact-f64'||pin.idealSweep!==true)throw Error('Invalid analytic release profile');
const fixtureTitles={'odd-squares':'Odd squares','fidget-cube':'CNC fidget cube',nonogram:'Logic notebook',evidence:'Evidence brief','programmable-slice':'Programmable slice','editor-source':'Lean source reader','woven-orb':'Woven orb','fidget-cube-ideal':'Ideal knurled surface (96)','fidget-cube-ideal-160':'Ideal knurled surface (160)'};
if(JSON.stringify(pin.fixtures)!==JSON.stringify(allowed))throw Error('Static fixture profile mismatch');
const [selected,selectedRenderer,...extraHash]=location.hash.slice(1).split('~');
let docName=allowed.includes(selected)?selected:'odd-squares';
const liveSwitchPin=pin.liveSwitch===true;
const renderer=!extraHash.length&&pin.rendererModes.includes(selectedRenderer)?selectedRenderer:pin.defaultRenderer;
const rendererSelect=document.querySelector('#renderer'),rendererNote=document.querySelector('#renderer-note'),idealNote=document.querySelector('#ideal-note');
let isAnalytic=docName==='fidget-cube'||docName==='woven-orb'||isIdealFixture(docName);
const rendererNames={'exact-f64':'Exact F64 (default)','fidget':'Fidget F32 (high-res preview)','lean':'Exact Lean (progressive)'};
if(!rendererSelect||!rendererNote||!idealNote)throw Error('Renderer controls missing');
rendererSelect.replaceChildren(...pin.rendererModes.map(id=>{const e=document.createElement('option');e.value=id;e.textContent=rendererNames[id];return e;}));
rendererSelect.value=renderer;
function updateRendererChrome(){isAnalytic=docName==='fidget-cube'||docName==='woven-orb'||isIdealFixture(docName);rendererSelect.hidden=rendererNote.hidden=!isAnalytic;rendererSelect.value=renderer;rendererNote.textContent=rendererNames[renderer]+' selected';idealNote.hidden=!isIdealFixture(docName);idealNote.textContent='Ideal sweep · exact F64 when supported';}
updateRendererChrome();rendererNote.title='Renderer applies to analytic previews only; ideal sweep, sampled stock, CAM and exports are unchanged. Changing renderer reopens this example.';
function reopen(next,mode){
 const u=new URL(location.href);u.search='';u.hash=next+(mode===pin.defaultRenderer?'':'~'+mode);history.replaceState(null,'',u);location.reload();
}
rendererSelect.onchange=()=>{
 const mode=rendererSelect.value;
 if(!pin.rendererModes.includes(mode)||mode===renderer||switching){rendererSelect.value=renderer;return;}
 if(frame?.dirty&&!confirm('Changing renderer reopens this example. Discard edits? Export first to keep them.')){rendererSelect.value=renderer;return;}
 reopen(docName,mode);
};
const documentSelect=document.querySelector('#document');
if(forward&&!documentSelect)throw Error('Current profile requires fixture selector');
if(documentSelect){
 documentSelect.hidden=!forward;
 documentSelect.replaceChildren(...allowed.map(id=>{const e=document.createElement('option');e.value=id;e.textContent=fixtureTitles[id];return e;}));
 documentSelect.value=docName;
 documentSelect.onchange=()=>{
  const next=documentSelect.value;
  if(!allowed.includes(next)||next===docName||switching){documentSelect.value=docName;return;}
  if(liveSwitch&&ready){switchFixture(next);return;}
  if(frame?.dirty&&!confirm('Discard edits in this document? Export it first to keep them.')){documentSelect.value=docName;return;}
  reopen(next,renderer);
 };
}
const started=performance.now(),timing={};
if(!crossOriginIsolated||typeof SharedArrayBuffer!=='function'){status.textContent='Unsupported context';overlay.textContent='Open the isolated editor directly in a top-level browser. SharedArrayBuffer is required.';throw Error('Cross-origin isolation required');}
const worker=new Worker(new URL('./worker.js',import.meta.url));
"""

BOOT="""async function boot(){try{
 if(textBackend==='browser'){
  const assets=await ProgredChunks.prepareText(new URL('../',location.href),pin);
  try{await import(assets.core);}catch(e){throw Error('TEXT_MAIN_IMPORT '+assets.core+': '+String(e?.message||e));}
  try{await ProgredBrowserText.loadFonts(assets.fonts);}catch(e){throw Error('FONT_MAIN_LOAD '+assets.fonts.map(f=>f.path).join(',')+': '+String(e?.message||e));}
 }else await document.fonts.ready;
 // Only a pinned named fixture crosses the worker start boundary; the worker
 // fetches and validates the actual GID before calling Lean _progred_start.
 accept(await call('start',JSON.stringify({id:docName,backend:renderer/* FIELD_AUDIT_ARG */})));ready=true;timing.firstFrameMs=performance.now()-started;
 if(docName==='fidget-cube')await send(E.resize(1440,1800));
 else if(docName==='programmable-slice')await send(E.resize(1440,1500));
 else if(docName==='nonogram'||docName==='evidence')await send(E.resize(1440,1200));
 else if(docName==='editor-source')await send(E.resize(1440,1500));
 cv.focus();setTimeout(poll,150)
}catch(e){error(e)}}
"""

def transform_editor(s,ci,profile,domains=False,source_reader=False,audit_script=''):
    # Match either exact historical shape or a1e3564's forward shape. New
    # frontend on baseline runtime is OK, but never pretend it has current CAD.
    forward_shape="const forward=qp.get('forward')==='1';" in s
    responsive_shape="async function startViewport()" in s
    if profile=='current' and not forward_shape:raise ValueError('current profile requires current frontend')
    if forward_shape:
        if not (("window.editor.probe=async()=>docName==='fidget-cube'?cncProbe():mathProbe();" in s or "const result=await (docName==='fidget-cube'?cncProbe():mathProbe());" in s or "const result=await (domainProbes[docName]?domainProbes[docName]():docName==='fidget-cube'?cncProbe():mathProbe());" in s) and "send([],'checkCncFixture')" in s):
            raise ValueError('current frontend missing typed CNC regression')
        s=replace_once(s,"a.download=name+'.gid';","a.download=name+'.gid';")
    else:
        if "a.download='odd-squares.gid';" not in s:raise ValueError('unknown historical frontend')
        s=replace_once(s,"a.download='odd-squares.gid';","a.download=docName+'.gid';")
    if domains and not all(("send([],'"+op+"')" in s for op in ('checkNonogramFixture','checkEvidenceFixture','checkSliceFixture'))):raise ValueError('domain frontend lacks actual typed regression')
    if source_reader and ("send([],'checkSourceFixture')" not in s or "send([],'exportLeanSource')" not in s):raise ValueError('source frontend lacks actual source operations')
    if "import './text-assets.js';" in s:s=replace_once(s,"import './text-assets.js';","")
    # Historical ZIP keeps its fixed frontend. New production pages
    # measure the viewport; only pinned ciHarness gives fixed captures.
    head=HEAD
    if responsive_shape:
        head=head.replace("const started=performance.now(),timing={};","const fixedCapture=pin.ciHarness===true;\nconst started=performance.now(),timing={};")
    s=replace_region(s,"const cv=document.querySelector('#cv')","let held=null,frame=null",head)
    s=replace_once(s,"worker.postMessage({id,op,arg,code:header+`#eval ProgredHost.${op} ${JSON.stringify(arg)}`,path:'wasm-editor.lean'});","worker.postMessage({id,op,arg});")
    boot=BOOT
    if responsive_shape:
        boot=replace_once(boot," accept(await call('start',JSON.stringify({id:docName,backend:renderer/* FIELD_AUDIT_ARG */})));ready=true;timing.firstFrameMs=performance.now()-started;\n if(docName==='fidget-cube')await send(E.resize(1440,1800));\n else if(docName==='programmable-slice')await send(E.resize(1440,1500));\n else if(docName==='nonogram'||docName==='evidence')await send(E.resize(1440,1200));\n else if(docName==='editor-source')await send(E.resize(1440,1500));\n cv.focus();setTimeout(poll,150)"," setStatus('Opening…','busy');overlay.textContent='Opening the structured document…';\n accept(await call('start',JSON.stringify({id:docName,backend:renderer/* FIELD_AUDIT_ARG */})));timing.firstFrameMs=performance.now()-started;\n await startViewport();\n ready=true;if(frame&&!frame.busy&&viewportReady)timing.firstSettledMs??=performance.now()-started;\n updateStatus();cv.focus({preventScroll:true});setEditorFocus(true);setTimeout(poll,150)")
    boot=replace_once(boot,"setTimeout(poll,150)","schedulePoll()")
    s=replace_region(s,'async function boot(){','function send(words=',boot)
    old_ready="case 'ready':timing.runtimeReadyMs=performance.now()-started;boot();break;"
    browser_ready="case 'ready':if(m.textBackend!==textBackend){error('Worker text backend mismatch');worker.terminate();break;}document.querySelector('header em').textContent=textBackend==='browser'?'experimental Wasm · browser-native text':'experimental Wasm · unshaped text metrics';timing.runtimeReadyMs=performance.now()-started;boot();break;"
    new_ready="case 'ready':if(m.version!==pin.version||m.profile!==pin.profile||JSON.stringify(m.fixtures)!==JSON.stringify(allowed)||m.textBackend!==textBackend||Boolean(m.domainFixtures)!==domainFixtures||Boolean(m.sourceReader)!==sourceReader||JSON.stringify(m.rendererModes)!==JSON.stringify(pin.rendererModes)||m.defaultRenderer!==pin.defaultRenderer||Boolean(m.liveSwitch)!==liveSwitchPin||m.idealSweep!==true){error('Worker fixture/version/text mismatch');worker.terminate();break;}liveSwitch=liveSwitchPin;document.querySelector('header em').textContent=textBackend==='browser'?'experimental Wasm · browser-native text':'experimental Wasm · unshaped text metrics';timing.runtimeReadyMs=performance.now()-started;boot();break;"
    s=replace_once(s,browser_ready if browser_ready in s else old_ready,new_ready)
    s=replace_once(s,"worker.onerror=e=>error(e.message);","let startupFailure=null;const startupPhases=[];worker.onerror=e=>{startupFailure={phase:'worker-error',code:'WORKER_ERROR',data:String(e.message||e)};error(e.message||e);};")
    s=replace_once(s,"case 'error':error(m.data);break;","case 'phase':startupPhases.push(m.phase);break;\ncase 'error':startupFailure={phase:m.phase,code:m.code,path:m.path,expected:m.expected,actual:m.actual,data:m.data};error(m.data);break;")
    if ci:
        head_audit="""const fieldAudit=sessionStorage.getItem('progred-ci-field-audit')||'domains';
const idealStudy=isIdealFixture(docName)&&fieldAudit.startsWith('ideal-');
const exactStudy=!isIdealFixture(docName)&&isAnalytic&&renderer==='exact-f64'&&fieldAudit!=='domains';
const fidgetStudy=!isIdealFixture(docName)&&isAnalytic&&renderer==='fidget'&&fieldAudit!=='domains';
const fidgetEvents=[],idealEvents=[];
const qp={get:k=>({'expectFallback':fieldAudit==='corrupt'?'1':'0','exactDelay':fieldAudit==='stale'?'1800':'0','fidgetVerify':'1','fidgetDelay':'0','expectIdealFallback':fieldAudit==='ideal-corrupt'?'1':'0','idealDelay':fieldAudit==='ideal-stale'?'1':'0'}[k]||null)};
"""
        s=replace_once(s,"const started=performance.now(),timing={};",head_audit+"const started=performance.now(),timing={};")
    s=replace_once(s,"/* FIELD_AUDIT_ARG */",",audit:fieldAudit" if ci else "")
    event="case 'fieldReady':\n"
    event+=("  fidgetEvents.push(m.event);if(fidgetEvents.length>64)fidgetEvents.shift();\n" if ci else "")
    event+="  if(!switching&&m.event.session===frame?.field?.session&&m.event.generation===frame?.field?.generation&&!m.event.stale&&typeof m.event.ok==='boolean'){rendererNote.textContent=m.event.ok?(m.event.backend==='fidget'?'Fidget F32 preview result':'Exact F64 result'):'Exact Lean fallback for this field';if(ready&&frame?.busy)void send().catch(error);}\n  break;\n"
    event+="case 'idealReady':\n"
    event+=("  idealEvents.push(m.event);if(idealEvents.length>64)idealEvents.shift();\n" if ci else "")
    event+="  if(!switching&&m.event.session===frame?.idealSweep?.session&&m.event.generation===frame?.idealSweep?.generation&&!m.event.stale&&typeof m.event.ok==='boolean'){idealNote.textContent=m.event.ok?'Ideal sweep · exact F64 result':'Ideal sweep · exact Lean fallback';if(ready&&frame?.busy)void send().catch(error);}\n  break;\n"
    s=replace_once(s,"case 'phase':",event+"case 'phase':")
    if "if(docName==='fidget-cube')await send(E.resize(1440,1800));" in s:
        s=replace_once(s,"if(docName==='fidget-cube')await send(E.resize(1440,1800));","if(isIdealFixture(docName))await send(E.resize(1440,2400));\n  else if(docName==='fidget-cube'||docName==='woven-orb')await send(E.resize(1440,1800));")
    if ci:
        s=replace_once(s,"  draw(cv,held,textBackend);frame=r;","  draw(cv,held,textBackend);frame=r;\n  if(fidgetStudy&&images().some(i=>i.cols===512&&i.rows===512))timing.firstFidgetPaintMs??=performance.now()-started;\n  if(exactStudy&&analyticRaster('Exact F64 · browser kernel'))timing.firstExactPaintMs??=performance.now()-started;\n  if(idealStudy&&idealRaster('Ideal sweep · exact F64 worker',docName==='fidget-cube-ideal-160'?160:96))timing.firstIdealPaintMs??=performance.now()-started;")
        s+="\n"+audit_script
        s=replace_once(s,"window.editor={get timing(){return {...timing}},get ready(){return ready},get held(){return held},get frame(){return frame},get failed(){return window.failure||null}};","window.editor={get timing(){return {...timing}},get ready(){return ready},get held(){return held},get frame(){return frame},get failed(){return window.failure||null},get startup(){return {phases:[...startupPhases],failure:startupFailure}}};")
    if not ci:
        marker='function texts(s,x=0,y=0,out=[]){'
        if s.count(marker)!=1:raise ValueError('unknown test harness marker')
        s=s.split(marker,1)[0]
        s=replace_once(s,"window.editor={get timing(){return {...timing}},get ready(){return ready},get held(){return held},get frame(){return frame},get failed(){return window.failure||null}};\n",'')
        s=replace_once(s,'const error=e=>','let failure=null;const error=e=>')
        s=s.replace('window.failure','failure')
        if 'let progressObserver=null;' in s:
            s=replace_once(s,'let progressObserver=null;\n','')
            s=replace_once(s,'  if(progressObserver)progressObserver(r);\n','')
        if 'window.editor' in s or 'checkCncFixture' in s or 'checkBrowserText' in s or 'checkProgressiveReference' in s or 'checkIdealReference' in s or 'fieldAudit' in s or 'progressObserver' in s or any(x in s for x in ('checkNonogramFixture','checkEvidenceFixture','checkSliceFixture','checkSourceFixture')):raise ValueError('production test API leaked')
    if 'URLSearchParams' in s or 'assetBase' in s or 'header+`#eval' in s:raise ValueError('runtime query override leaked')
    return s
