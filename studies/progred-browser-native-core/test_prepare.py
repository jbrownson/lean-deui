#!/usr/bin/env python3
"""Source-only profile regression. It does NOT run Lean, Wasm or a browser."""
import argparse, ast, hashlib, io, json, pathlib, shutil, subprocess, sys, tempfile, zipfile
HERE=pathlib.Path(__file__).resolve().parent

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repo',required=True,type=pathlib.Path)
    p.add_argument('--generated-root',required=True,type=pathlib.Path)
    p.add_argument('--scratch',required=True,type=pathlib.Path)
    a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix='native-core-source-',dir=a.scratch) as tmp:
        dest=pathlib.Path(tmp)/'positive'
        cmd=[sys.executable,'-B',str(HERE/'prepare.py'),'--repo',str(a.repo.resolve())]
        subprocess.run(cmd+['--out',str(dest),'--generated-root',str(a.generated_root.resolve())],check=True)
        base=dest/'studies/wasm-port'
        m=json.loads((base/'native-core-source-manifest.json').read_text());profile=m['profile']
        assert not m['verifiedRuntime'] and not m['publicationReady']
        assert len(m['authorityInputs'])==9 and {i['path'] for i in m['authorityInputs']}==set(profile['authoritySources'])
        for i in m['authorityInputs']:
            pin=profile['authoritySources'][i['path']]
            assert i['graphBlob']==pin['graphBlob'] and i['graphBytes']==pin['graphBytes']
            assert i['sourceSha256']==pin['sourceSha256'] and i['sourceBytes']==pin['expectedSourceBytes']
        for name in ('KindAuthoring','ProjectionStarter'):
            i=next(i for i in m['authorityInputs'] if i['path']==f'Progred/{name}.lean')
            assert i['priorTextParity'] and i['runtimeSelected']
            assert (base/'project'/i['path']).read_bytes()==(a.generated_root/i['path']).read_bytes()
        assert set(profile['nativeProofTargets'])=={'Progred.Axioms','Progred.Laws','Progred.ActionLaws','Progred.ViewLaws','Progred.SlimChecks','Progred.ExamplesCheck'}
        assert set(profile['nativeProofTargets'])<=set(m['modules'])|set(profile['nativeProofOnlyModules'])
        assert set(profile['nativeProofOnlyModules'])=={f['module'] for f in m['nativeProofOnlySources']}
        subprocess.run([sys.executable,'-B',str(HERE/'verify_runtime_closure.py'),'--base',str(base)],check=True)
        assert len({f['path'] for f in m['sourceFiles']})==len(m['sourceFiles'])
        for f in m['sourceFiles']:
            assert hashlib.sha256((base/'project'/f['path']).read_bytes()).hexdigest()==f['stagedSha256']
            if f.get('adapter'):
                assert (base/'project'/f['path']).read_bytes()==(HERE/pathlib.Path(f['path']).name).read_bytes()
            elif 'authorityGraphBlob' in f:
                assert hashlib.sha256((a.generated_root/f['path']).read_bytes()).hexdigest()==f['sourceSha256']
            else:
                raw=subprocess.check_output(['git','-C',str(a.repo),'cat-file','blob',f['blob']])
                assert hashlib.sha256(raw).hexdigest()==f['sourceSha256']

        # Every browser native-field function must match the generated old
        # compiler ABI exactly, including the C lattice wrapper's own call.
        field=next(f for f in m['sourceFiles'] if f['path']=='native/field.c')
        original=subprocess.check_output(['git','-C',str(a.repo),'cat-file','blob',field['blob']])
        assert field['blob']=='892fa9e9b78178bcd833d26196bd5d057c22bf37'
        assert len(original)==28481 and hashlib.sha256(original).hexdigest()==field['sourceSha256']=='4ec0d4d664409fc0bff7496c3d9ba3337e950af107e07e5cd290dad8b6312bb1'
        expected=original
        for old,new,count in [(b',lean_obj_arg world',b'',4),(b',\n    lean_obj_arg world',b'',2),(b'  (void)world;\n',b'',5),(b',world);',b');',1)]:
            assert expected.count(old)==count
            expected=expected.replace(old,new)
        staged=(base/'project/native/field.c').read_bytes()
        assert staged==expected and len(staged)==field['bytes']==28276
        assert hashlib.sha256(staged).hexdigest()==field['stagedSha256']=='3e5a5271ec126b45bba8e2858c9fe22708606a00294254079130c731b737fe6b'
        assert field['compatibilityChanged']
        from prepare import field_wasm_abi
        try: field_wasm_abi(original+b'\n')
        except SystemExit as err: assert 'ABI pin drift' in str(err)
        else: raise AssertionError('Modified field source bypassed ABI pin')

        for f in m['toolFiles']:
            assert hashlib.sha256((dest/f['path']).read_bytes()).hexdigest()==f['stagedSha256']
        assert not (base/'project/Progred/Main.lean').exists()
        assert not (base/'project/Progred/NativeSourceWorkspace.lean').exists()
        assert not (base/'recovery/prepare-project.sh').exists()
        under = (base/'project/Deui/Under.lean').read_text().split('theorem mapUnderAtU_ok',1)[1]
        assert under.count('simp only [mapUnderAtU_f]') == 1
        assert 'change _ = (mapUnderAtU g idle quiet key adj mask targets).f' not in under
        assert 'rw [mapUnderAtU_f]' not in under
        assert ('  refine Prod.ext ((congrArg (patch (runs cb) _) hr_out).trans l4)\n'
                '    (Prod.ext rfl (Prod.ext hks_final (Prod.ext hbad_final hblk_final)))') in under
        window=(base/'project/Progred/Window.lean').read_text()
        assert 'private def signedViewCoordinate (n : Int) : Float :=\n  if n < 0 then -n.natAbs.toFloat else n.natAbs.toFloat' in window
        assert window.count('x-signedViewCoordinate (localPoint.x-at_.x).count')==2
        assert '(localPoint.x-at_.x).count.toFloat' not in window
        # Check the unmodified exact donor source for each native-only proof,
        # not a staged/reworded/suppressed browser test.
        native_proof={}
        for f in m['nativeProofOnlySources']:
            assert not (base/'project'/f['path']).exists()
            original=subprocess.check_output(['git','-C',str(a.repo),'cat-file','blob',f['blob']])
            assert hashlib.sha256(original).hexdigest()==f['sourceSha256']
            native_proof[f['module']]=original.decode()
        assert native_proof['Progred.StaticLibraryCheck'].count('\n#guard ')==13
        # Exact updated proof reader is real product source. Browser does not
        # expose native source import; it compiles both shared modules.
        changed={'Progred/LeanSequence.lean':'798a0c5e0ac974c326c56306e588125f6068dd07',
                 'Progred/Prelude.lean':'2d9630cf04d67002a4f6a61d216e9204951d63e6'}
        for path,oid in changed.items():
            record=next(f for f in m['sourceFiles'] if f['path']==path)
            assert record['blob']==oid
            assert not record['compatibilityChanged']
        assert 'theorem proofTactic_exact' in (base/'project/Progred/LeanSequence.lean').read_text()
        assert 'theorem proofBody_exact' in (base/'project/Progred/LeanSequence.lean').read_text()
        assert 'private def proofReading' in (base/'project/Progred/Prelude.lean').read_text()
        assert 'proofReading proof' in (base/'project/Progred/Prelude.lean').read_text()
        assert 'LeanSequence.proofTacticPlan? proofInductionFixture' in native_proof['Progred.SlimChecks']
        assert 'Progred.LeanCompile' not in m['runtimeModules']
        assert not (base/'project/Progred/LeanCompile.lean').exists()
        assert 'import Progred.StaticLibraryCheck' in native_proof['Progred.Axioms']
        assert 'private theorem registeredRecord_eq (' in native_proof['Progred.Projection']
        assert 'set_option maxHeartbeats 1600000 in' not in native_proof['Progred.Projection']
        # Negative runtime graph test: a native-only import cannot silently
        # enter the runtime closure, nor may the checker accept extra source.
        adapter=base/'project/Progred/WasmSession.lean'
        saved=adapter.read_bytes()
        try:
            adapter.write_bytes(b'import Progred.StaticLibraryCheck\n'+saved)
            r=subprocess.run([sys.executable,'-B',str(HERE/'verify_runtime_closure.py'),'--base',str(base)],capture_output=True,text=True)
            assert r.returncode!=0 and 'Unstaged local runtime import' in r.stderr
        finally:adapter.write_bytes(saved)

        builder=(base/'build32.py').read_text()
        ast.parse(builder)
        assert all(x in builder for x in ["'COMPILER FAILURE'","'returncode':r.returncode","'missingOutputs':missing","'sorryWarning':uses_sorry","'timeoutSeconds':1800","'errno':e.errno","ok = r.returncode == 0 and not missing and not uses_sorry"])
        actual=(base/'project/Progred/WasmSession.lean').read_text()
        assert 'preset := .all' in actual and 'Outside.Files.inMemory' in actual and 'Outside.Files.onDisk' not in actual
        for flag in ['nativeAppend','nativeEquationSwap','nativeCheck','nativeSource','nativeLibraries','nativeExport']:
            assert flag+' := false' in actual
        assert (base/'static-pack/compliance.py').read_bytes()==(HERE/'compliance.py').read_bytes()
        assert m['complianceTool']['sourceSha256']==hashlib.sha256((HERE/'compliance.py').read_bytes()).hexdigest()
        assert '-Wl,--trace -Wl,-Map,aot-spike/app/native-core-link.map' in (base/'recovery/link-aot-app.sh').read_text()
        assert 'compliance_inputs(root)' in (base/'static-pack/create-archive.py').read_text()
        assert 'pack_notices(z,root,raw,js,modules,fonts)' in (base/'static-pack/pack.py').read_text()
        # AOT compression is scoped to the staged donor tooling. Other pack
        # kinds keep level 1, and the pinned original source stays untouched.
        archive_pack=subprocess.check_output(['git','-C',str(a.repo),'cat-file','blob','42514fd2000ef60227cfeef3038e3b8e2e8f25f2'])
        old=b'compresslevel=1,mtime=0'
        assert archive_pack.count(old)==1
        packed=(base/'browser-spike/pack.py').read_bytes()
        assert packed==archive_pack.replace(old,b"compresslevel=6 if kind=='aot' else 1,mtime=0",1)
        ast.parse(packed)
        project_license=(HERE.parents[1]/'LICENSE').read_bytes()
        assert (base/'project-LICENSE.txt').read_bytes()==project_license
        assert hashlib.sha1(b'blob '+str(len(project_license)).encode()+b'\0'+project_license).hexdigest()=='4701c3b8f12265888907cc6d8e0ffd57389b66da'
        for f in ['profiles.py','pack.py','create-archive.py','compliance.py']:
            ast.parse((base/'static-pack'/f).read_text())
        sys.path.insert(0,str(base/'static-pack'))
        from profiles import transform_editor,validate_artifact_profile,fixture_ids
        name=profile['profile']
        front=transform_editor((base/'browser-spike/editor.mjs').read_text(),False,name,False,False)
        assert all(x not in front for x in ['window.editor','checkCncFixture','checkSourceFixture','URLSearchParams','exportLeanSource'])
        assert 'startViewport' in front and name in front
        # The production pack replaces the old boot region. Check the actual
        # transformed controller, not only the staged pre-transform source.
        clipboard_marker='// Exact tagged graph clipboard stays in Lean.'
        binding='let clipboardEpoch=0,clipboardOwned=false,clipboardPending=0,pasteKeyActive=false;'
        for token in [clipboard_marker,binding,'function forgetClipboard(){','function copiedToClipboard(copy,epoch){',
                      'function sendKeyInput(e,words){','function routePasteKey(e){','function pasteKeyRelease(e){',
                      'function externalPaste(e){',"cv.addEventListener('paste',externalPaste)",
                      'sendKeyInput(e,words)','sendKeyInput(e,E.key(k,true,E.mods(e)))',
                      'if(externalPaste(e))clear();']:
            assert front.count(token)==(2 if token=='sendKeyInput(e,words)' else 1),token
        assert front.index(clipboard_marker)<front.index(binding)<front.index('function send(words=')
        # Execute the actual production block with minimal mocked dependencies,
        # without pretending to run the browser or the real Lean clipboard.
        block=front[front.index(clipboard_marker):front.index('async function poll(){')]
        smoke=r"""
import assert from 'node:assert/strict';
let chain=Promise.resolve(),editorFocused=true,ready=true;
const textBackend='browser',requests=[],writes=[];
const document={hasFocus:()=>true};
const navigator={clipboard:{writeText:t=>{writes.push(t);return Promise.reject(Error('denied'));}}};
const E={key:(k,down,mods)=>[k,Number(down),mods]};
const error=e=>{throw e},accept=r=>r,flushMotion=()=>{};
async function call(op,arg){
 const p=JSON.parse(arg);requests.push(p);
 if(p.words[0]===99||p.words[0]===120)return {copy:{kind:'gid',text:'actual tagged copy'}};
 return {};
}
const key=k=>({key:k,ctrlKey:true,prevented:false,preventDefault(){this.prevented=true;}});
""" + block + r"""
sendKeyInput(key('c'),[99]);const paste=key('v');
assert(routePasteKey(paste)&&paste.prevented);
assert(pasteKeyRelease(key('v')));await chain;
assert.deepEqual(requests.map(p=>p.words),[[99],pasteWords()]);
assert.deepEqual(writes,['actual tagged copy']);assert(clipboardOwned&&!clipboardPending);
sendKeyInput(key('x'),[120]);await chain;
assert.equal(writes.length,2);
const external={clipboardData:{getData:k=>{assert.equal(k,'text/plain');return 'plain';}},preventDefault(){}};
assert(externalPaste(external));await chain;
assert.equal(requests.at(-1).op,'pasteText');assert.equal(requests.at(-1).text,'plain');
const after=key('v');assert(routePasteKey(after)&&!after.prevented);
assert(pasteKeyRelease(key('v')));const count=requests.length;
sendKeyInput(key('c'),[99]);forgetClipboard();await chain;
assert(!clipboardOwned&&!clipboardPending);assert.equal(requests.length,count+1);
assert.equal(writes.length,2);const stale=key('v');
assert(routePasteKey(stale)&&!stale.prevented);
console.log('Production clipboard block lexical/queued-copy/external/reset smoke PASS');
"""
        subprocess.run(['node','--input-type=module'],input=smoke,text=True,check=True)
        try:transform_editor((base/'browser-spike/editor.mjs').read_text().replace(clipboard_marker,'// Missing clipboard anchor'),False,name,False,False)
        except ValueError as e:assert 'source drift in bounded frontend region' in str(e)
        else:raise AssertionError('Production transform accepted a missing clipboard anchor')
        page=(base/'browser-spike/editor.html').read_text()
        assert '<strong>Progred</strong>' in page and 'id="export-lean"' not in page and 'id="source-note"' not in page
        worker=(base/'static-pack/worker.js').read_text()
        assert not any(op in worker for op in ['checkCncFixture','checkSourceFixture','exportLeanSource','checkBrowserText'])
        generated=base/'native-core-production-editor.mjs';generated.write_text(front)
        for file in [generated,base/'static-pack/chunk-stream.js',base/'static-pack/worker.js',base/'static-pack/test-loader.mjs']:
            subprocess.run(['node','--check',str(file)],check=True)
        subprocess.run(['bash','-n',str(base/'recovery/link-aot-app.sh')],check=True)
        keys=['wasm-profile','wasm-source-tree','wasm-native-donor','wasm-domain-fixtures','wasm-source-reader','wasm-text-backend']
        items={f'project/{k}':(base/'project'/k).read_bytes() for k in keys}
        # Empty fixture entries intentionally test metadata controls only, not real loading.
        items.update({f'project/examples/{x}.gid':b'' for x in fixture_ids(name)})
        def check(entries,ok):
            b=io.BytesIO()
            with zipfile.ZipFile(b,'w') as z:
                for path,data in entries.items():z.writestr(path,data)
            with zipfile.ZipFile(b) as z:
                try:validate_artifact_profile(z,name)
                except ValueError:assert not ok
                else:assert ok
        check(items,True)
        for k in keys:
            missing=items.copy();missing.pop('project/'+k);check(missing,False)
            wrong=items.copy();wrong['project/'+k]=b'wrong';check(wrong,False)
        for slug in fixture_ids(name):
            wrong=items.copy();wrong.pop(f'project/examples/{slug}.gid');check(wrong,False)
        try:transform_editor((base/'browser-spike/editor.mjs').read_text(),True,name,False,False)
        except ValueError:pass
        else:raise AssertionError('New profile cannot expose old diagnostic API')
        # Negative authority source: tamper only a temporary copy, never the generated original.
        bad=pathlib.Path(tmp)/'bad-authority';bad.mkdir()
        for path in profile['authoritySources']:
            out=bad/path;out.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(a.generated_root/path,out)
        with (bad/'Progred/Scrub.lean').open('ab') as f:f.write(b'\n')
        r=subprocess.run(cmd+['--out',str(pathlib.Path(tmp)/'negative'),'--generated-root',str(bad)],capture_output=True,text=True)
        assert r.returncode!=0 and 'Native generated authority source mismatch' in r.stderr
        assert not (pathlib.Path(tmp)/'negative').exists()
        shutil.copyfile(a.generated_root/'Progred/Scrub.lean',bad/'Progred/Scrub.lean')
        with (bad/'Progred/ProjectionStarter.lean').open('ab') as f:f.write(b'\n')
        r=subprocess.run(cmd+['--out',str(pathlib.Path(tmp)/'negative-authoring'),'--generated-root',str(bad)],capture_output=True,text=True)
        assert r.returncode!=0 and 'Native generated authority source mismatch' in r.stderr
        assert not (pathlib.Path(tmp)/'negative-authoring').exists()
        print('Native-core source staging, exact hash/authority guards, 14 negative profile metadata checks, real frontend transform, no old diagnostic/source export, JS/shell syntax PASS; no compiler or runtime claim')
if __name__=='__main__':main()
