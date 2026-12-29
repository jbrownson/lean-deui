"""Extend ONLY a disposable exact donor tooling copy for current-native-core.
The real Canvas driver, verified byte loader and worker protocol are reused.
No legacy published pin or existing release is changed. No diagnostic API.
"""
from pathlib import Path
import json

def configure(base: Path, profile: dict):
    name=profile['profile'];commit=profile['donorCommit'];tree=profile['donorTree']
    assert name=='current-native-core' and not profile['sourceReader'] and not profile['domainFixtures']
    def edit(path, replacements):
        p=base/path;s=p.read_text()
        for old,new in replacements:
            if s.count(old)!=1:raise ValueError('Static tooling anchor drift: '+path+' '+old[:90])
            s=s.replace(old,new,1)
        p.write_text(s)
    # Only the disposable current-native-core AOT archive uses the measured level.
    edit('browser-spike/pack.py', [
      ('compresslevel=1,mtime=0', "compresslevel=6 if kind=='aot' else 1,mtime=0")])
    edit('static-pack/profiles.py', [
      ("PROFILES={'baseline':('odd-squares',),'current':('odd-squares','fidget-cube')}",
       f"NATIVE_CORE_REF={commit!r}\nNATIVE_CORE_TREE={tree!r}\nPROFILES={{'baseline':('odd-squares',),'current':('odd-squares','fidget-cube'),'current-native-core':('odd-squares','fidget-cube')}}"),
      ("    tree=BASELINE_TREE if profile=='baseline' else CURRENT_TREE",
       "    tree={'baseline':BASELINE_TREE,'current':CURRENT_TREE,'current-native-core':NATIVE_CORE_TREE}[profile]\n    if profile=='current-native-core':\n        for marker,wanted in [('wasm-profile',profile),('wasm-source-tree',NATIVE_CORE_TREE),('wasm-native-donor',NATIVE_CORE_REF),('wasm-text-backend','browser'),('wasm-domain-fixtures','0'),('wasm-source-reader','0')]:\n            if 'project/'+marker not in names or z.read('project/'+marker).decode().strip()!=wanted:\n                raise ValueError('native-core artifact marker mismatch: '+marker)"),
      ("if(!pin||!['baseline','current'].includes(pin.profile))", "if(!pin||!['baseline','current','current-native-core'].includes(pin.profile))"),
      ("const forward=pin.profile==='current';", "const forward=['current','current-native-core'].includes(pin.profile);"),
      ("    if profile=='current' and not forward_shape:", "    if profile=='current-native-core' and (ci or domains or source_reader):raise ValueError('native-core production-shaped host only; no old diagnostic or source profile')\n    if profile in ('current','current-native-core') and not forward_shape:"),
      ("    s=replace_region(s,'async function boot(){','function send(words=',boot)", "    send_start='// Exact tagged graph clipboard stays in Lean.' if profile=='current-native-core' else 'function send(words='\n    s=replace_region(s,'async function boot(){',send_start,boot)"),
      ('    return s\n', '    if profile==\'current-native-core\':\n        marker="const leanExport=document.querySelector(\'#export-lean\'),sourceNote=document.querySelector(\'#source-note\');"\n        if s.count(marker)!=1 or s.count(\'exportLeanSource\')!=1:raise ValueError(\'source export handler anchor drift\')\n        s=s.split(marker,1)[0]\n    return s\n')])
    edit('static-pack/create-archive.py', [
      ("if profile not in ('baseline','current'):","if profile not in ('baseline','current','current-native-core'):"),
      ("if profile=='current':files.append('project/examples/fidget-cube.gid')", "if profile in ('current','current-native-core'):files.append('project/examples/fidget-cube.gid')\nif profile=='current-native-core':files.append('project/wasm-native-donor')")])
    edit('static-pack/pack.py', [
      ("choices=('baseline','current'),default='baseline'", "choices=('baseline','current','current-native-core'),default='baseline'"),
      ("    if not re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9._-]{0,79}',args.version):", "    if args.profile=='current-native-core' and (args.ci_harness or args.text_backend!='browser'):raise ValueError('native-core requires production-shaped browser text')\n    if not re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9._-]{0,79}',args.version):"),
      ("        # Pin the exact version + hash in direct worker config.",f"        if args.profile=='current-native-core':desc['nativeDonor']={{'commit':{commit!r},'tree':{tree!r}}}\n        # Pin the exact version + hash in direct worker config."),
      ("        (root/'browser-spike/release-config.js').write_text", f"        if args.profile=='current-native-core':config['nativeDonor']={{'commit':{commit!r},'tree':{tree!r}}}\n        (root/'browser-spike/release-config.js').write_text")])
    edit('static-pack/chunk-stream.js', [
      (" const expected=m.profile==='baseline'?['odd-squares']:m.profile==='current'?", " const expected=m.profile==='baseline'?['odd-squares']:['current','current-native-core'].includes(m.profile)?"),
      (" const domains=m.domainFixtures===true;", f" if(m.profile==='current-native-core'){{const d={json.dumps({'commit':commit,'tree':tree},separators=(',',':'))};requireOk(!m.ciHarness&&m.textBackend==='browser'&&!m.domainFixtures&&!m.sourceReader&&m.nativeDonor?.commit===d.commit&&m.nativeDonor?.tree===d.tree&&release.nativeDonor?.commit===d.commit&&release.nativeDonor?.tree===d.tree,'native-core donor/capability mismatch');}}\n const domains=m.domainFixtures===true;")])
    edit('static-pack/worker.js', [
      ("   if(!['events','export','resetScene'].includes(op)&&!(runtime.ciHarness&&runtime.profile==='current'&&op==='checkCncFixture')&&!(runtime.textBackend==='browser'&&(op==='pasteText'||(runtime.ciHarness&&op==='checkBrowserText')))&&!(runtime.ciHarness&&runtime.domainFixtures&&['checkNonogramFixture','checkEvidenceFixture','checkSliceFixture'].includes(op))&&!(runtime.sourceReader&&activeFixture==='editor-source'&&(op==='exportLeanSource'||(runtime.ciHarness&&op==='checkSourceFixture'))))throw Error('Unknown editor step operation');", "   if(!['events','export','resetScene','pasteText'].includes(op))throw Error('Unknown native-core editor step operation');")])
    edit('static-pack/test-loader.mjs', [
      ("const expected=pin.profile==='current'?", "const expected=['current','current-native-core'].includes(pin.profile)?")])

    # Keep the exact donor untouched; adapt only the staged browser controller.
    edit('browser-spike/editor.mjs', [
      ("function send(words=[],op='events',extra={}){const p=chain.then(()=>call('step',JSON.stringify({op,words,...extra})).then(accept));chain=p.catch(error);return p}", "// Exact tagged graph clipboard stays in Lean. A browser write is optional\n// outward plain text, never a requirement for in-editor copy or cut.\nlet clipboardEpoch=0,clipboardOwned=false,clipboardPending=0,pasteKeyActive=false;\nfunction forgetClipboard(){clipboardEpoch++;clipboardOwned=false;clipboardPending=0;}\nfunction copiedToClipboard(copy,epoch){\n if(epoch!==clipboardEpoch||!editorFocused||!copy)return;\n clipboardOwned=true;\n if(typeof copy.text==='string'&&document.hasFocus())try{\n  const written=navigator.clipboard?.writeText(copy.text);\n  if(written)written.catch(()=>{}); // denied/unavailable system clipboard is nonblocking\n }catch{}\n}\nfunction send(words=[],op='events',extra={}){\n const epoch=clipboardEpoch;\n const p=chain.then(()=>call('step',JSON.stringify({op,words,...extra}))).then(r=>{\n  const accepted=accept(r);\n  if(op==='events'&&accepted.copy)copiedToClipboard(accepted.copy,epoch);\n  return accepted;\n });\n chain=p.catch(error);return p;\n}\nfunction sendKeyInput(e,words){\n const ownCopy=textBackend==='browser'&&(e.ctrlKey||e.metaKey)&&['c','x'].includes(e.key.toLowerCase());\n const epoch=clipboardEpoch;\n if(ownCopy)clipboardPending++;\n const p=send(words);\n if(ownCopy){\n  const done=()=>{if(epoch===clipboardEpoch)clipboardPending--;};\n  p.then(done,done);\n }\n return p;\n}\nconst pasteWords=()=>[...E.key(118,true,2),...E.key(118,false,2)];\nfunction routePasteKey(e){\n if(textBackend!=='browser'||!(e.ctrlKey||e.metaKey)||e.key.toLowerCase()!=='v')return false;\n pasteKeyActive=true;\n if(!clipboardOwned&&!clipboardPending)return true; // default browser paste event\n e.preventDefault();\n const epoch=clipboardEpoch;\n // Reserve the paste in the same serial queue, including an immediately\n // preceding pending copy. If that copy produced no acknowledgement, never\n // use stale data from a previous focus epoch.\n const p=chain.then(()=>{\n  if(epoch!==clipboardEpoch||!clipboardOwned)return null;\n  return call('step',JSON.stringify({op:'events',words:pasteWords()})).then(accept);\n });\n chain=p.catch(error);return true;\n}\nfunction pasteKeyRelease(e){\n if(!pasteKeyActive||e.key.toLowerCase()!=='v')return false;\n pasteKeyActive=false;return true; // each internal/external paste sends its own complete key pair\n}\nfunction externalPaste(e){\n if(!ready||textBackend!=='browser'||!e.clipboardData)return false;\n e.preventDefault();flushMotion();forgetClipboard();\n // An explicit DOM paste is plain, even if its text looks exactly like GID.\n send(pasteWords(),'pasteText',{text:e.clipboardData.getData('text/plain')});\n return true;\n}"),
      (" if(!focused)cancelPointer();", " if(!focused){forgetClipboard();cancelPointer();}"),
      ("window.addEventListener('blur',()=>setEditorFocus(false));", "window.addEventListener('blur',()=>{forgetClipboard();pasteKeyActive=false;setEditorFocus(false);});\ndocument.addEventListener('visibilitychange',()=>{if(document.hidden)forgetClipboard();});"),
      ("cv.addEventListener('keydown',e=>{if(!ready||e.isComposing)return;flushMotion();if(textBackend==='browser'&&(e.ctrlKey||e.metaKey)&&e.key.toLowerCase()==='v')return;const k=E.keyCode(e);if(k){e.preventDefault();const words=[...E.key(k,true,E.mods(e))];if(Array.from(e.key).length===1&&!e.ctrlKey&&!e.metaKey&&!e.altKey)words.push(...E.text(e.key));send(words)}});", "cv.addEventListener('keydown',e=>{if(!ready||e.isComposing)return;flushMotion();if(routePasteKey(e))return;const k=E.keyCode(e);if(k){e.preventDefault();const words=[...E.key(k,true,E.mods(e))];if(Array.from(e.key).length===1&&!e.ctrlKey&&!e.metaKey&&!e.altKey)words.push(...E.text(e.key));sendKeyInput(e,words)}});"),
      ("cv.addEventListener('paste',e=>{if(!ready||textBackend!=='browser'||!e.clipboardData)return;e.preventDefault();flushMotion();send([...E.key(118,true,2),...E.key(118,false,2)],'pasteText',{text:e.clipboardData.getData('text/plain')});});cv.addEventListener('keyup',e=>{if(ready&&E.keyCode(e)){flushMotion();send(E.key(E.keyCode(e),false,E.mods(e)))}});", "cv.addEventListener('paste',externalPaste);cv.addEventListener('keyup',e=>{if(pasteKeyRelease(e))return;if(ready&&E.keyCode(e)){flushMotion();send(E.key(E.keyCode(e),false,E.mods(e)))}});"),
      ("  if(textBackend==='browser'&&(e.ctrlKey||e.metaKey)&&e.key.toLowerCase()==='v')return;", "  if(routePasteKey(e))return;"),
      ("  send(E.key(k,true,E.mods(e)));", "  sendKeyInput(e,E.key(k,true,E.mods(e)));"),
      (" ime.addEventListener('keyup',e=>{const k=E.keyCode(e);if(ready&&k){flushMotion();send(E.key(k,false,E.mods(e)));}});", " ime.addEventListener('keyup',e=>{if(pasteKeyRelease(e))return;const k=E.keyCode(e);if(ready&&k){flushMotion();send(E.key(k,false,E.mods(e)));}});"),
      ("  if(!ready||textBackend!=='browser'||!e.clipboardData)return;\n  e.preventDefault();flushMotion();send([...E.key(118,true,2),...E.key(118,false,2)],'pasteText',{text:e.clipboardData.getData('text/plain')});clear();", "  if(externalPaste(e))clear();")])


    # Only the staged native-core packer learns this exact notice profile.
    # Legacy packers, shipped runtime bytes and the donor checkout are unchanged.
    edit('static-pack/create-archive.py', [
      ('from pathlib import Path\n', 'from pathlib import Path\nfrom compliance import compliance_inputs\n'),
      ('if args.root:\n    observed=', "if profile=='current-native-core':files.extend(compliance_inputs(root))\nif args.root:\n    observed=")])
    edit('static-pack/pack.py', [
      ('from profiles import fixture_ids, validate_artifact_profile, transform_editor\n',
       'from profiles import fixture_ids, validate_artifact_profile, transform_editor\nfrom compliance import pack_notices\n'),
      ('            modules=p.result()\n', "            modules=p.result()\n            compliance=pack_notices(z,root,raw,js,modules,fonts) if args.profile=='current-native-core' else None\n"),
      ('        # Pin the exact version + hash in direct worker config.',
       "        if compliance is not None:desc['compliance']=compliance\n        # Pin the exact version + hash in direct worker config."),
      ("        (out/'index.html').write_text(", "        notice_link=' <a href=\"wasm-v1/compliance/THIRD_PARTY_NOTICES.txt\">Third-party notices</a>' if compliance is not None else ''\n        (out/'index.html').write_text("),
      ("Open experimental editor</a>\\n',encoding=", "Open experimental editor</a>'+notice_link+'\\n',encoding=")])
