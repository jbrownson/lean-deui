#!/usr/bin/env python3
"""Apply opt-in renderer and static release overlays only to disposable d58fe55 checkout."""
import hashlib,json,pathlib,shutil,subprocess,sys
here=pathlib.Path(__file__).resolve().parent
mode=sys.argv[1];root=pathlib.Path(sys.argv[2]).resolve()
host=root.parent.parent
SOURCE="1c30609006e8c4f6db0e87a42b276d66f58c4ec5"
STUDY="96da084d69b4d822ac5fc940bee0a2edbee5f55e"
def git(*args):return subprocess.check_output(["git","-C",str(host),*args])
assert root==host/"studies/wasm-port" and git("rev-parse","HEAD").decode().strip()==SOURCE
study=host/"studies/fidget-editor"
IDEAL_STUDY="1e3349dbad29e2c9725bf12b955bd8276a454173"
def checked_bytes(rev,name,expected):
    raw=git("show",rev+":"+name)
    assert hashlib.sha1(f"blob {len(raw)}\0".encode()+raw).hexdigest()==expected,(rev,name)
    return raw
def ideal_bytes(name,expected):
    return checked_bytes(IDEAL_STUDY,"studies/progred-ideal-sweep-web/"+name,expected)
def replace(path,before,after):
    text=path.read_text()
    assert text.count(before)==1,(path,before)
    path.write_text(text.replace(before,after,1))
if mode=="overlay":
    mapping=json.loads((here/"live-host-overlay.json").read_text())
    for filename,entry in mapping.items():
        assert filename.startswith("studies/wasm-port/") and ".." not in pathlib.PurePosixPath(filename).parts
        path=host/filename
        raw=path.read_bytes()
        assert hashlib.sha1(f"blob {len(raw)}\0".encode()+raw).hexdigest()==entry["baseBlob"],filename
        for old,new in entry["transforms"]:
            old,new=old.encode(),new.encode()
            assert raw.count(old)==1,(filename,old[:120])
            raw=raw.replace(old,new,1)
        path.write_bytes(raw)
elif mode=="lean":
    # Pinned tested source, not the changing branch HEAD. git archive confines all files.
    data=git("archive",STUDY,"studies/fidget-editor")
    subprocess.run(["tar","-xf","-","-C",str(host)],input=data,check=True)
    replace(study/"apply.py",'host in ("434ed95392d424e78f3434c80c2785277b564865","4d62c0a9edb17eb30c3af712b672e0b625ef86ef")','host in ("'+SOURCE+'",)')
    replace(study/"verify-assets.py",'host in ("434ed95392d424e78f3434c80c2785277b564865","4d62c0a9edb17eb30c3af712b672e0b625ef86ef")','host in ("'+SOURCE+'",)')
    subprocess.run([sys.executable,str(study/"apply.py"),"lean",str(root)],check=True)
    replace(root/"project/Progred/NativeField.lean",'"Fidget · browser Wasm"','"Fidget · browser Wasm (F32 preview)"')
    # Outside now dispatches through the retained pure-light memo boundary.
    # Keep the authored request/key for fallback; only the accelerated image
    # may use the exact F64 resolution cap. Native success never populates memo.
    nf=root/"project/Progred/NativeField.lean"
    replace(nf,"""def fulfillCachedWith (render : Renderer) (r : Prelude.AnalyticFieldRequest)
    (memo : AnalyticLightMemo) (progress : Option Progress) :
    IO (Option (List Graphic × AnalyticLightMemo)) := do""","""def fulfillCachedWith (render : Renderer) (r : Prelude.AnalyticFieldRequest)
    (memo : AnalyticLightMemo) (progress : Option Progress)
    (nativeResolution : Option Nat := none) (backendLabel : List Graphic := []) :
    IO (Option (List Graphic × AnalyticLightMemo)) := do""")
    replace(nf,"""  try
    let gs ← nativeImage render r
    if ← p.isCurrent then return some (gs,memo) else return none""","""  let effective := {r with resolution := nativeResolution.getD r.resolution}
  try
    let gs ← nativeImage render effective
    if ← p.isCurrent then return some (gs ++ backendLabel,memo) else return none""")
    replace(nf,"""def fulfillCached (r : Prelude.AnalyticFieldRequest) (memo : AnalyticLightMemo)
    (progress : Option Progress) : IO (Option (List Graphic × AnalyticLightMemo)) :=
  fulfillCachedWith renderNative r memo progress""","""def fulfillCached (r : Prelude.AnalyticFieldRequest) (memo : AnalyticLightMemo)
    (progress : Option Progress) : IO (Option (List Graphic × AnalyticLightMemo)) := do
  let p := progress.getD ⟨0,pure true,fun _ _ _ => pure ()⟩
  if !(← p.isCurrent) then return none
  if !valid r then return some (invalid,memo)
  let backend ← BrowserField.mode
  if backend == "exact-f64" then
    fulfillCachedWith (BrowserField.render p.generation p.isCurrent backend
      r.resolution.toUInt32 r.size r.material) r memo (some p) (some (min r.resolution 96))
      [.label (8*16) (345*16) "Exact F64 · browser kernel" 12 0xd4e6f0]
  else if backend == "fidget" then
    fulfillCachedWith (BrowserField.render p.generation p.isCurrent backend
      r.resolution.toUInt32 r.size r.material) r memo (some p) none
      [.label (8*16) (345*16) "Fidget · browser Wasm (F32 preview)" 12 0xd4e6f0]
  else fulfillCachedWith renderNative r memo progress""")
    replace(root/"project/Progred/WasmExecutable.lean",'@[export progred_step]',"""@[export progred_switch_with_backend]
unsafe def progredSwitchWithBackend (source : String) (discardDirty mode : UInt32) : IO Unit := do
  if mode > 2 then throw (IO.userError "Invalid analytic renderer")
  Progred.WasmSession.switchDocument source (discardDirty != 0) do
    Progred.BrowserField.configure mode
    Progred.IdealBrowser.configure 1

@[export progred_step]""")
    assert (root/"project/examples/woven-orb.gid").exists()
    # Add the separately verified SWEEP1 raw browser channel only after the
    # analytic memo/live host transforms. Native ideal/stock/field untouched.
    p=root/"project/Progred"
    for name,sha in (("IdealField.lean","acfd31bd1d9680da7b0ce58ac2c72f8699f96c3b"),
                     ("IdealSweep.lean","c58ea125d0d14fab2e6cca4ba6cd17636657a192")):
        raw=(p/name).read_bytes()
        assert hashlib.sha1(f"blob {len(raw)}\0".encode()+raw).hexdigest()==sha,name
    for name,sha in (("IdealBrowser.lean","1b42f910268032e10e9fe4fc3b69df15853db392"),
                     ("IdealWebChecks.lean","3bee5505a1fcaa7a87bc22175d857563307501ef")):
        assert not (p/name).exists()
        (p/name).write_bytes(ideal_bytes(name,sha))
    fixture=checked_bytes(SOURCE,"examples/fidget-cube-ideal.gid","cca11a80e02183f8cd15cf5439d2849c3630b4ed")
    assert len(fixture)==59797
    examples=root/"project/examples"
    (examples/"fidget-cube-ideal.gid").write_bytes(fixture)
    before=b"ideal_sweep_preview_resolution: {isa: u64, bytes: 0x6000000000000000}"
    after=b"ideal_sweep_preview_resolution: {isa: u64, bytes: 0xa000000000000000}"
    assert fixture.count(before)==1
    (examples/"fidget-cube-ideal-160.gid").write_bytes(fixture.replace(before,after,1))
    f=p/"Outside.lean"
    replace(f,"import Progred.IdealField\n","import Progred.IdealField\nimport Progred.IdealBrowser\n")
    replace(f,"IdealField.fulfillProgressive request p","IdealBrowser.fulfillProgressive request p")
    f=p/"WasmSession.lean"
    replace(f,"import Progred.BrowserField\n","import Progred.BrowserField\nimport Progred.IdealBrowser\nimport Progred.IdealWebChecks\n")
    replace(f,'private def frame (w : Boxed.Window) (busy : Bool) (packet : Json) (field : Json) : Json := Json.mkObj\n  [("field",field),("packet", packet),',
              'private def frame (w : Boxed.Window) (busy : Bool) (packet : Json) (field idealSweep : Json) : Json := Json.mkObj\n  [("idealSweep",idealSweep),("field",field),("packet", packet),')
    replace(f,"emit (frame w (← a.busy) packet (← BrowserField.take (← a.generation.atomically get)))",
              "emit (frame w (← a.busy) packet (← BrowserField.take (← a.generation.atomically get)) (← IdealBrowser.take (← a.generation.atomically get)))")
    replace(f,"emit (frame w (← s.async.busy) patch (← BrowserField.take (← s.async.generation.atomically get)))",
              "emit (frame w (← s.async.busy) patch (← BrowserField.take (← s.async.generation.atomically get)) (← IdealBrowser.take (← s.async.generation.atomically get)))")
    replace(f,'  else if op == "checkProgressiveReference" then',
              '  else if op == "checkIdealReference" then\n    let payload := ((j.getObjVal? "payload").bind Json.getBool?).toOption.getD false\n    emit (← IdealWebChecks.reference s.runtime s.window.m.doc payload)\n  else if op == "checkProgressiveReference" then')
elif mode=="host":
    # Preserve exact direct-byte contract guard, but distinguish its heredoc from
    # the earlier export-generation anchor used by the pinned analytic ABI overlay.
    link=root/"recovery/link-aot-app.sh"
    replace(link,"python3 - <<\'PY\'\nfrom pathlib import Path\nimport re\n",
                 "python3 - <<\'WASM_BINARY_CONTRACT\'\nfrom pathlib import Path\nimport re\n")
    replace(link,"print(\'Verified Emscripten incoming wasmBinary hook\')\nPY\n",
                 "print(\'Verified Emscripten incoming wasmBinary hook\')\nWASM_BINARY_CONTRACT\n")
    # Pinned study's raw editor and run.py mutations were always discarded.
    # Skip them explicitly now: preserve latest stock/theorem probes and live host.
    ap=study/"apply.py"
    content=ap.read_text()
    begin='    f=root/"browser-spike/editor.mjs"\n'
    end='elif mode=="rust":'
    assert content.count(begin)==content.count(end)==1
    i,j=content.index(begin),content.index(end)
    assert i<j and 'exact-probe.mjs' in content[i:j]
    ap.write_text(content[:i]+content[j:])
    subprocess.run([sys.executable,str(study/"apply.py"),"host",str(root)],check=True)
    replace(link,"'_progred_switch','_progred_step'","'_progred_switch','_progred_switch_with_backend','_progred_step'")
    (root/"aot-spike/ideal-ingest.c").write_bytes(ideal_bytes("ideal-ingest.c","69ee4ff49a33c87f46bc066c5689154c60049248"))
    old="python3 - <<'PY'\nfrom pathlib import Path\nimport subprocess,os\n"
    replace(link,old,'''grep -n 'progred_ideal_take_payload' aot-spike/generated/Progred.IdealBrowser.c
grep -F 'progred_ideal_take_payload(lean_object*);' aot-spike/generated/Progred.IdealBrowser.c
grep -F 'progred_ideal_accept(lean_object*, lean_object*);' aot-spike/generated/Progred.IdealBrowser.c
"$cc" -I "$PWD/toolchain-wasm/include" -DLEAN_EMSCRIPTEN -pthread -fwasm-exceptions -O2 -c aot-spike/ideal-ingest.c -o aot-spike/ideal-ingest.o
'''+old)
    replace(link,"ex.update(['_progred_fidget_ingest'","ex.update(['_progred_ideal_copy','_progred_ideal_ingest','_progred_ideal_configure','_progred_ideal_take_payload','_progred_ideal_accept','_progred_fidget_ingest'")
    replace(link,"aot-spike/save-stub.o aot-spike/fidget-ingest.o aot-spike/fixed-shell/shell.o","aot-spike/save-stub.o aot-spike/fidget-ingest.o aot-spike/ideal-ingest.o aot-spike/fixed-shell/shell.o")
    for file in (here/"static-pack").iterdir():
        assert file.is_file() and not file.is_symlink()
        shutil.copyfile(file,root/"static-pack"/file.name)
elif mode=="assets":
    subprocess.run([sys.executable,str(study/"apply.py"),"assets",str(root),sys.argv[3]],check=True)
    for name in ("probe.mjs","exact-probe.mjs"):
        shutil.copyfile(study/name,root/"browser-spike/fidget-assets"/name)
    # The actual verified raw SWEEP1 worker bytes, not a different renderer.
    kernel=checked_bytes("4d62c0a9edb17eb30c3af712b672e0b625ef86ef","studies/progred-field-wasm-kernel/kernel.cjs","4dc37c2b158eea1f1f0840e099f54d9c9baf1ce7")
    sweep=checked_bytes("b2d57a231374e3ef46d95fdec2f590a9498fc3c4","studies/progred-swept-bvh/sweep-core.js","91dea7c2e3d455f77fdb8ea4a6a0dcb33c03e8ef")
    marker=b'module.exports={bits,f64,Fallback,parseFIELD1,emitWasm,emitJS,PAGES,D};'
    assert kernel.count(marker)==1 and kernel.rstrip().endswith(marker)
    worker=kernel.replace(marker,b'',1)+b'\n'+sweep+b'\n'+ideal_bytes("worker-tail.mjs","0c48dd06e05d7f26984915ac77dabb49b8c63172")
    assert len(worker)==29089 and hashlib.sha256(worker).hexdigest()=="c894c3d6d0c71d2c9b21f9af9b9b249c1f9cb5f621985db6ee9e25a20c2ab53c"
    dest=root/"browser-spike/ideal-assets";dest.mkdir(exist_ok=True)
    (dest/"ideal-worker.mjs").write_bytes(worker)
    entry={"path":"/browser-spike/ideal-assets/ideal-worker.mjs","bytes":len(worker),"sha256":hashlib.sha256(worker).hexdigest()}
    (dest/"manifest.json").write_text(json.dumps(entry,sort_keys=True,indent=2)+"\n")
    (dest/"probe.mjs").write_bytes(ideal_bytes("probe.mjs","0b9e77b2e78a7b123e3c3bf85509ebee20e5d329"))
    print(json.dumps(entry,sort_keys=True))
else:raise ValueError(mode)
