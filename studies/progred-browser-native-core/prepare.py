#!/usr/bin/env python3
"""Materialize a new exact native-core Lean32 source project. No build/network.
Never invokes historical overlay preparation or edits the checkout. This is
an independent experimental profile, not an alias for a published release.
"""
import argparse
import hashlib
import json
import posixpath
import re
import subprocess
from configure_static import configure
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROFILE = json.loads((HERE / 'profile.json').read_text())
ROOTS = ('Progred.Outside', 'Progred.Prelude', 'Deui.Events', 'Deui.WebWire')
PREFIXES = ('Deui/', 'Progred/', 'Embedded/')
DENIED = {'Progred.Main', 'Progred.WebMain', 'Progred.NativeAuthoring',
          'Progred.NativeCheck', 'Progred.NativeEquationSwap',
          'Progred.NativeSourceWorkspace', 'Progred.LeanInsertion',
          'Progred.LeanAuthoritative', 'Progred.LeanCompile', 'Progred.LeanImport', 'Progred.LeanBuildMain',
          'Progred.NativeExport', 'Progred.LeanImportMain', 'Deui.Screen'}
IMPORTS = re.compile(r'^(?:(?:public|meta) )*import\s+(.+)$', re.M)
INCLUDE = re.compile(r'\binclude_str\s+"([^"\r\n]+)"')
NAMES = {'ite_eq_left':'if_pos','ite_eq_right':'if_neg',
         'dite_eq_left':'dif_pos','dite_eq_right':'dif_neg'}
NAMES_RE = re.compile(r'\b(' + '|'.join(NAMES) + r')\b')
ADAPTERS = ('WasmSession.lean', 'WasmExecutable.lean')

def sha(data):
    return hashlib.sha256(data).hexdigest()

def blob_id(data):
    return hashlib.sha1(f'blob {len(data)}\0'.encode()+data).hexdigest()

def field_wasm_abi(data):
    """Adapt the exact donor's fail-closed C functions to the generated Wasm ABI.

    The pinned Lean32/Wasm compiler erases the trailing IO world parameter.
    A signature mismatch at link time creates a trap before the catchable
    Lean IO error can reach the normal renderer fallback.
    """
    if len(data)!=28481 or sha(data)!='4ec0d4d664409fc0bff7496c3d9ba3337e950af107e07e5cd290dad8b6312bb1':
        raise SystemExit('Native field source ABI pin drift')
    text=data.decode()
    for old,new,count in [
        (',lean_obj_arg world','',4),
        (',\n    lean_obj_arg world','',2),
        ('  (void)world;\n','',5),
        (',world);',');',1),
    ]:
        if text.count(old)!=count: raise SystemExit('Native field Wasm ABI anchor drift')
        text=text.replace(old,new)
    result=text.encode()
    if re.search(r'\bworld\b',text) or len(result)!=28276 or sha(result)!='3e5a5271ec126b45bba8e2858c9fe22708606a00294254079130c731b737fe6b':
        raise SystemExit('Native field staged ABI pin drift')
    return result

def main():
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument('--repo', required=True, type=Path)
    a.add_argument('--out', required=True, type=Path,
                   help='New empty disposable directory, not inside repository')
    a.add_argument('--generated-root', required=True, type=Path,
                   help='Independent native authority export root (not normal Lake artifacts); verify exact GID and source pins')
    args = a.parse_args()
    repo, out = args.repo.resolve(), args.out.resolve()
    if out.is_relative_to(repo) or out.exists():
        raise SystemExit('Use a new disposable directory outside the source checkout')
    def git(*cmd):
        return subprocess.check_output(['git','-C',str(repo),*cmd])
    commit, tree = PROFILE['donorCommit'], PROFILE['donorTree']
    if git('rev-parse',commit+'^{commit}').decode().strip()!=commit or git('rev-parse',commit+'^{tree}').decode().strip()!=tree:
        raise SystemExit('Donor commit/tree mismatch')
    entries = {}
    for line in git('ls-tree','-r','-z',commit).split(b'\0'):
        if not line: continue
        meta,path = line.split(b'\t',1)
        mode,kind,oid=meta.decode().split()
        entries[path.decode()] = (mode,kind,oid)
    blobs = {}
    def read(path):
        if path not in blobs:
            mode,kind,oid=entries[path]
            if kind!='blob' or mode not in ('100644','100755'):
                raise SystemExit('Unsupported donor path: '+path)
            data=git('cat-file','blob',oid)
            if blob_id(data)!=oid: raise SystemExit('Donor object mismatch: '+path)
            blobs[path]=data
        return blobs[path]
    authorities = PROFILE['authoritySources']
    found = {path.removesuffix('.gid') for path in entries if path.startswith(PREFIXES) and path.endswith('.lean.gid')}
    if found != set(authorities):
        raise SystemExit('Donor authority inventory drift: '+str(sorted(found ^ set(authorities))))
    authority_inputs = []
    missing = [p for p,pin in authorities.items() if not pin.get('sourceSha256')]
    if missing: raise SystemExit('Fresh verified native authority digests required before staging: '+', '.join(missing))
    generated_root = args.generated_root.resolve()
    authority_bytes = {}
    for path, pin in authorities.items():
        graph = path+'.gid'
        if path in entries or entries[graph][2]!=pin['graphBlob']:
            raise SystemExit('Authoritative graph identity drift: '+path)
        graph_data=read(graph)
        if len(graph_data)!=pin['graphBytes'] or ('graphSha256' in pin and sha(graph_data)!=pin['graphSha256']):
            raise SystemExit('Authoritative graph byte pin drift: '+path)
        source=generated_root/path
        if source.is_symlink() or not source.is_file() or not source.resolve().is_relative_to(generated_root):
            raise SystemExit('Missing or unsafe native generated authority source: '+path)
        data=source.read_bytes()
        if sha(data)!=pin['sourceSha256'] or len(data)!=pin['expectedSourceBytes']:
            raise SystemExit('Native generated authority source mismatch: '+path)
        if 'priorTextCommit' in pin:
            oid=git('rev-parse',pin['priorTextCommit']+':'+path).decode().strip()
            if oid!=pin['priorTextBlob'] or git('cat-file','blob',oid)!=data:
                raise SystemExit('Graph authority changed prior text source: '+path)
        authority_bytes[path]=data
        authority_inputs.append({'path':path,'graphBlob':pin['graphBlob'],'graphSha256':sha(graph_data),
                                 'graphBytes':len(graph_data),'sourceSha256':sha(data),'sourceBytes':len(data),
                                 'priorTextParity':'priorTextCommit' in pin})
    def source_bytes(path):
        return authority_bytes[path] if path in authority_bytes else read(path)
    modules = {p.removesuffix('.lean').replace('/','.'):p for p in entries
               if p.endswith('.lean') and p.startswith(PREFIXES)}
    modules.update({p.removesuffix('.lean').replace('/','.'):p for p in authorities})
    selected = set()
    def visit(m, selected):
        if m in DENIED: raise SystemExit('Native host/compiler dependency entered browser closure: '+m)
        if m in selected: return
        if m not in modules:
            if m.startswith(('Progred.','Deui.','Embedded.')):
                raise SystemExit('Missing local module: '+m)
            return # pinned Init/Std/Lean toolchain modules
        selected.add(m)
        for line in IMPORTS.findall(source_bytes(modules[m]).decode()):
            for dep in line.split(): visit(dep, selected)
    for m in ROOTS: visit(m, selected)
    for item in authority_inputs:
        item['runtimeSelected']=item['path'].removesuffix('.lean').replace('/','.') in selected
    proof_selected=set(selected)
    for m in PROFILE['nativeProofTargets']: visit(m, proof_selected)
    native_only=proof_selected-selected
    if native_only != set(PROFILE['nativeProofOnlyModules']):
        raise SystemExit('Native-only proof closure drift: '+str(sorted(native_only)))
    assert {'Progred.Editing','Progred.Window','Progred.KindAuthoring',
            'Progred.Graph','Progred.Outside','Progred.CAD','Progred.Prelude'} <= selected
    paths = {modules[m] for m in selected}
    for p in tuple(paths):
        for name in INCLUDE.findall(source_bytes(p).decode()):
            path=posixpath.normpath(posixpath.join(posixpath.dirname(p),name))
            if path.startswith(('../','/')) or path not in entries:
                raise SystemExit('Unexpected included source: '+path)
            paths.add(path)
    paths.update('examples/'+s+'.gid' for s in PROFILE['fixtureIds'])
    paths.update(('assets/NotoSans-Regular.ttf','assets/NotoSansMono-Regular.ttf',
                  'assets/NotoSans-SemiBold.ttf','assets/NotoSans-LICENSE.txt','native/field.c'))
    # The previous tested Lean32 spelling migration is exact and bound to
    # this donor. Each compatibility anchor must still exist exactly once. No proof
    # deletion or sorry/axiom insertion is permitted.
    compat = {
      'Deui/Under.lean': [('  change _ = (mapUnderAtU g idle quiet key adj mask targets).f (cc.apply dc c, patch (runs ca) es xs)\n  rw [mapUnderAtU_f]\n', '')],
      'Progred/Gid.lean': [('  withPtrEq a b (fun _ => decide (a = b)) (by intro h; simp [h])','  decide (a = b)')],
      'Progred/Moves.lean': [('/-- The selection after a press at a point.', '/-- Lean32 signed coordinate conversion. -/\nprivate def signedCoordinate (n : Int) : Float :=\n  if n < 0 then -n.natAbs.toFloat else n.natAbs.toFloat\n\n/-- The selection after a press at a point.'), ('⟨p.x.count.toFloat, p.y.count.toFloat⟩','⟨signedCoordinate p.x.count, signedCoordinate p.y.count⟩')],
      'Progred/Window.lean': [('def viewPress (w : Window)', 'private def signedViewCoordinate (n : Int) : Float :=\n  if n < 0 then -n.natAbs.toFloat else n.natAbs.toFloat\n\ndef viewPress (w : Window)'), ('ViewDrag.seek key total (x-(localPoint.x-at_.x).count.toFloat)', 'ViewDrag.seek key total (x-signedViewCoordinate (localPoint.x-at_.x).count)'), ('ViewDrag.seekRange key total first last rev (x-(localPoint.x-at_.x).count.toFloat)', 'ViewDrag.seekRange key total first last rev (x-signedViewCoordinate (localPoint.x-at_.x).count)')],
      'Progred/Laws.lean': [('by simp [String.foldl]','by exact String.foldl_eq_foldl_toList')],
      'Progred/ActionLaws.lean': [('        simp [ByteArray.get!, hlt]\n','        simp [ByteArray.get!, hlt] <;> rfl\n')],
    }
    if not set(compat) <= paths: raise SystemExit('Missing compatibility input')
    generated = {}
    for path in sorted(paths):
        original = data = source_bytes(path)
        if path.endswith('.lean'):
            text = NAMES_RE.sub(lambda m:NAMES[m.group()], data.decode())
            for old,new in compat.get(path,[]):
                if text.count(old)!=1: raise SystemExit('Compatibility anchor drift: '+path)
                text=text.replace(old,new,1)
            data=text.encode()
            if re.findall(r'\b(?:sorry|admit|sorryAx)\b',text)!=re.findall(r'\b(?:sorry|admit|sorryAx)\b',original.decode()):
                raise SystemExit('Proof marker changed: '+path)

        if path=='native/field.c': data=field_wasm_abi(data)
        generated[path] = data
    # Stage only verified source, not built modules or opaque old overlay data.
    base=out/'studies/wasm-port'
    project=base/'project'
    project.mkdir(parents=True)
    records=[]
    for path,data in generated.items():
        target=project/path;target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(data)
        records.append({'path':path,
                        **({'authorityGraphBlob':authorities[path]['graphBlob']} if path in authorities else {'blob':entries[path][2]}),
                        'sourceSha256':sha(source_bytes(path)),
                        'stagedSha256':sha(data),'bytes':len(data),'compatibilityChanged':data!=source_bytes(path)})
    for name in ADAPTERS:
        data=(HERE/name).read_bytes();path='Progred/'+name
        (project/path).write_bytes(data)
        records.append({'path':path,'adapter':True,'stagedSha256':sha(data),'bytes':len(data)})
    for key,value in {'wasm-profile':PROFILE['profile'],'wasm-source-tree':tree,
                       'wasm-native-donor':commit,'wasm-text-backend':'browser',
                       'wasm-domain-fixtures':'0','wasm-source-reader':'0'}.items():
        (project/key).write_text(value+'\n')
    # Exact existing compiler/renderer/asset tooling is reusable, but its old
    # historical-source prepare-project and profile overlays must never run.
    tool_paths=[p for p in entries if (p.startswith(('studies/browser-text/',
                'studies/wasm-port/aot-spike/','studies/wasm-port/browser-spike/',
                'studies/wasm-port/static-pack/')) or p in (
                'studies/wasm-port/build32.py','studies/wasm-port/lean32'))]
    recovery=('fetch-toolchains.sh','fetch-i386.sh','fetch-emsdk.sh','verify-i386-runtime.sh',
              'fix-runtime.sh','build-libuv.sh','relink-fixed-shell.sh','link-aot-app.sh',
              'verify-wasm-runtime.sh','browser-text-assets.py','check-link-symbols.py',
              'measured.py','fetch-chromium.sh','probe-lean32.py')
    tool_paths.extend('studies/wasm-port/recovery/'+p for p in recovery)
    for p in sorted(tool_paths):
        data=read(p);target=out/p;target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(data)
        if entries[p][0]=='100755':target.chmod(0o755)
    # Keep the legacy builder unchanged in the repository. Surface the exact
    # exit/signal, missing output, timeout or sorry-warning on failure only.
    builder=base/'build32.py';s=builder.read_text()
    changes=(
        ("    try:\n        with log.open('w') as f:\n",
         "    reason = None\n    try:\n        with log.open('w') as f:\n"),
        ("        ok=r.returncode==0 and all(p.exists() for p in required(m))\n"
         "        if re.search(r'warning:.*declaration uses .sorry.',log.read_text(),re.I):ok=False\n"
         "    except (subprocess.TimeoutExpired,OSError):ok=False\n",
         "        missing = [p.name for p in required(m) if not p.exists()]\n"
         "        uses_sorry = bool(re.search(r'warning:.*declaration uses .sorry.',log.read_text(),re.I))\n"
         "        ok = r.returncode == 0 and not missing and not uses_sorry\n"
         "        reason = {'returncode':r.returncode,'missingOutputs':missing,'sorryWarning':uses_sorry}\n"
         "    except subprocess.TimeoutExpired:\n        ok=False; reason={'timeoutSeconds':1800}\n"
         "    except OSError as e:\n        ok=False; reason={'osError':type(e).__name__,'errno':e.errno}\n"),
        ("    else:\n        if log.exists():print(log.read_text()[-4000:],flush=True)\n",
         "    else:\n"
         "        print('COMPILER FAILURE',m,json.dumps(reason,sort_keys=True),'logBytes',log.stat().st_size if log.exists() else 0,flush=True)\n"
         "        if log.exists():print(log.read_text()[-4000:],flush=True)\n"),
    )
    for old,new in changes:
        if s.count(old)!=1:raise SystemExit('Compiler diagnostic anchor drift')
        s=s.replace(old,new,1)
    builder.write_text(s)
    # The exact donor's native/field.c contains __EMSCRIPTEN__ fail-closed
    # implementations of its optional native raster/evaluator/tile symbols.
    # Link those actual C fallbacks, not made-up raster responses.
    link=base/'recovery/link-aot-app.sh';s=link.read_text()
    anchor='"$cpp" --no-entry aot-spike/obj/*.o aot-spike/save-stub.o '
    if s.count(anchor)!=1:raise SystemExit('Link anchor drift')
    compile_field='"$cc" -I "$PWD/toolchain-wasm/include" -DLEAN_EMSCRIPTEN -pthread -fwasm-exceptions -O2 -c project/native/field.c -o aot-spike/native-field-browser.o\n'
    s=s.replace(anchor,compile_field+anchor+'aot-spike/native-field-browser.o ',1)
    map_anchor=' -Wl,--start-group '
    if s.count(map_anchor)!=1:raise SystemExit('Native-core actual link-map anchor drift')
    link.write_text(s.replace(map_anchor,' -Wl,--trace -Wl,-Map,aot-spike/app/native-core-link.map -Wl,--start-group ',1))
    # One-color wordmark; the old static pack remains untouched in the repo.
    page=base/'browser-spike/editor.html';s=page.read_text()
    anchor='<strong>prog<span>red</span></strong>'
    if s.count(anchor)!=1:raise SystemExit('Brand anchor drift')
    s=s.replace(anchor,'<strong>Progred</strong>',1)
    for marker in ('<button id="export-lean" type="button" hidden disabled>Export .lean</button>',
                   '<span id="source-note" hidden title="Imported syntax snapshot; this browser view does not re-elaborate source or check proofs.">Imported snapshot · not rechecked</span>'):
        if s.count(marker)!=1:raise SystemExit('Unexpected native-core source UI anchor drift')
        s=s.replace(marker,'',1)
    page.write_text(s)
    configure(base,PROFILE)
    compliance=(HERE/'compliance.py').read_bytes()
    (base/'static-pack/compliance.py').write_bytes(compliance)
    project_license=(HERE.parents[1]/'LICENSE').read_bytes()
    license_blob=hashlib.sha1(b'blob '+str(len(project_license)).encode()+b'\0'+project_license).hexdigest()
    if license_blob!='4701c3b8f12265888907cc6d8e0ffd57389b66da':raise SystemExit('Project MIT license pin drift')
    (base/'project-LICENSE.txt').write_bytes(project_license)
    summary={'projectLicense':{'spdx':'MIT','gitBlob':license_blob,'sourceRevision':'46b3d7ad3ff2c625585ab790ba63eb1913a43e28','sha256':sha(project_license),'bytes':len(project_license)},'profile':PROFILE,'authorityInputs':authority_inputs,'sourceFiles':records,'modules':sorted(selected),
             'runtimeModules':sorted(selected|{'Progred.'+name.removesuffix('.lean') for name in ADAPTERS}),
             'nativeProofOnlySources':[{'module':m,'path':modules[m],'blob':entries[modules[m]][2],
                 'sourceSha256':sha(source_bytes(modules[m]))} for m in sorted(native_only)],
             'toolFiles':[{ 'path':p,'blob':entries[p][2],'sourceSha256':sha(read(p)),
                 'stagedSha256':sha((out/p).read_bytes())} for p in sorted(tool_paths)],
             'complianceTool':{'path':'studies/progred-browser-native-core/compliance.py','sourceSha256':sha(compliance)},
             'verifiedRuntime':False,'publicationReady':False}
    (base/'native-core-source-manifest.json').write_text(json.dumps(summary,indent=2,sort_keys=True)+'\n')
    print(json.dumps({'profile':PROFILE['profile'],'donor':commit,'tree':tree,
          'sharedModules':len(selected),'sourceFiles':len(records),'nativeProofOnlyModules':len(native_only),
          'compatibilityChanged':sum(r.get('compatibilityChanged',False) for r in records),
          'toolFiles':len(tool_paths),'verifiedRuntime':False},sort_keys=True))

if __name__=='__main__':main()
