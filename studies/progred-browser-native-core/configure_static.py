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
    edit('static-pack/profiles.py', [
      ("PROFILES={'baseline':('odd-squares',),'current':('odd-squares','fidget-cube')}",
       f"NATIVE_CORE_REF={commit!r}\nNATIVE_CORE_TREE={tree!r}\nPROFILES={{'baseline':('odd-squares',),'current':('odd-squares','fidget-cube'),'current-native-core':('odd-squares','fidget-cube')}}"),
      ("    tree=BASELINE_TREE if profile=='baseline' else CURRENT_TREE",
       "    tree={'baseline':BASELINE_TREE,'current':CURRENT_TREE,'current-native-core':NATIVE_CORE_TREE}[profile]\n    if profile=='current-native-core':\n        for marker,wanted in [('wasm-profile',profile),('wasm-source-tree',NATIVE_CORE_TREE),('wasm-native-donor',NATIVE_CORE_REF),('wasm-text-backend','browser'),('wasm-domain-fixtures','0'),('wasm-source-reader','0')]:\n            if 'project/'+marker not in names or z.read('project/'+marker).decode().strip()!=wanted:\n                raise ValueError('native-core artifact marker mismatch: '+marker)"),
      ("if(!pin||!['baseline','current'].includes(pin.profile))", "if(!pin||!['baseline','current','current-native-core'].includes(pin.profile))"),
      ("const forward=pin.profile==='current';", "const forward=['current','current-native-core'].includes(pin.profile);"),
      ("    if profile=='current' and not forward_shape:", "    if profile=='current-native-core' and (ci or domains or source_reader):raise ValueError('native-core production-shaped host only; no old diagnostic or source profile')\n    if profile in ('current','current-native-core') and not forward_shape:"),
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
