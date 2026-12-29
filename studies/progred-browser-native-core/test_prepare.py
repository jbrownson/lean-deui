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
        for f in ['profiles.py','pack.py','create-archive.py']:
            ast.parse((base/'static-pack'/f).read_text())
        sys.path.insert(0,str(base/'static-pack'))
        from profiles import transform_editor,validate_artifact_profile,fixture_ids
        name=profile['profile']
        front=transform_editor((base/'browser-spike/editor.mjs').read_text(),False,name,False,False)
        assert all(x not in front for x in ['window.editor','checkCncFixture','checkSourceFixture','URLSearchParams','exportLeanSource'])
        assert 'startViewport' in front and name in front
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
        print('Native-core source staging, exact hash/authority guards, 14 negative profile metadata checks, real frontend transform, no old diagnostic/source export, JS/shell syntax PASS; no compiler or runtime claim')
if __name__=='__main__':main()
