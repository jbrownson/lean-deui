#!/usr/bin/env python3
"""Exact separate combined v11 column supplement. Apply source-library first.
Existing v10 release files, native source and deployed Site are not changed.
"""
import argparse,hashlib,json,pathlib,shutil,subprocess,sys,tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
HOST="1c30609006e8c4f6db0e87a42b276d66f58c4ec5"
RAW="205b3f23d4fc0d0becbf567bee143d1aae4b60e0"
KERNEL="4d62c0a9edb17eb30c3af712b672e0b625ef86ef"
def git(repo,*args):return subprocess.check_output(["git","-C",str(repo),*args])
def blob(data):return hashlib.sha1(f"blob {len(data)}\0".encode()+data).hexdigest()
def exact(rev,path,sha):
    data=git(repo,"show",rev+":"+path)
    assert blob(data)==sha,(rev,path)
    return data
def raw(name,sha):return exact(RAW,"studies/progred-cold-column-web/"+name,sha)
def replace(path,old,new):
    s=path.read_text()
    assert s.count(old)==1,(path,old[:120])
    path.write_text(s.replace(old,new,1))
p=argparse.ArgumentParser();p.add_argument("mode",choices=("lean","host","assets"));p.add_argument("root",type=Path);p.add_argument("--repo",type=Path)
a=p.parse_args();root=a.root.resolve();host=root.parent.parent
repo=(a.repo or HERE.parent.parent).resolve()
assert root==host/"studies/wasm-port" and git(host,"rev-parse","HEAD").decode().strip()==HOST
project=root/"project"
assert (project/"wasm-profile").read_text().strip()=="current"
assert (project/"wasm-text-backend").read_text().strip()=="browser"
assert (project/"wasm-source-reader").read_text().strip()=="1"
assert (project/"wasm-source-library").read_text().strip()=="1","Apply verified source library before combined column supplement"
if a.mode=="lean":
    p=project/"Progred"
    # Exact source-library + prior field/ideal/live generated modules.
    for name,sha in (("Outside.lean","55f854ab3040912a2fd0d5ccf73a99cf6b2c6107"),
                     ("WasmSession.lean","83a8c2a99f90f0fac1e004e9cff33ca03f06dc5a"),
                     ("WasmExecutable.lean","c174696afd063c39d5c16a9ef71f9a63462a701d")):
        assert blob((p/name).read_bytes())==sha,(name,"post-source host")
    for name,sha in (("ColumnBatch.lean","11c07a74899df192b918b7732b3496c235702c51"),
                     ("BrowserColumns.lean","40f4b4d0ed9347d7796441704f03cdf6d74dd433"),
                     ("ColumnWebChecks.lean","3979700fc8c8ba4177492e663264d45c5098489d")):
        assert not (p/name).exists()
        (p/name).write_bytes(raw(name,sha))
    transforms=json.loads(raw("outside-transforms.json","470c5b6b6f44151bf0a8f8d336e5eada260080e1"))
    assert len(transforms)==4 and {t["file"] for t in transforms}=={"Progred/Outside.lean"}
    for t in transforms:replace(project/t["file"],t["old"],t["next"])
    s=p/"WasmSession.lean"
    replace(s,"import Progred.IdealBrowser\n","import Progred.IdealBrowser\nimport Progred.BrowserColumns\nimport Progred.ColumnWebChecks\n")
    replace(s,'private def frame (w : Boxed.Window) (busy : Bool) (packet : Json) (field idealSweep : Json) : Json := Json.mkObj\n  [("idealSweep",idealSweep),("field",field),("packet", packet),',
              'private def frame (w : Boxed.Window) (busy : Bool) (packet : Json) (field idealSweep columns : Json) : Json := Json.mkObj\n  [("columns",columns),("idealSweep",idealSweep),("field",field),("packet", packet),')
    replace(s,"emit (frame w (← a.busy) packet (← BrowserField.take (← a.generation.atomically get)) (← IdealBrowser.take (← a.generation.atomically get)))",
              "emit (frame w (← a.busy) packet (← BrowserField.take (← a.generation.atomically get)) (← IdealBrowser.take (← a.generation.atomically get)) (← BrowserColumns.take (← a.generation.atomically get)))")
    replace(s,"emit (frame w (← s.async.busy) patch (← BrowserField.take (← s.async.generation.atomically get)) (← IdealBrowser.take (← s.async.generation.atomically get)))",
              "emit (frame w (← s.async.busy) patch (← BrowserField.take (← s.async.generation.atomically get)) (← IdealBrowser.take (← s.async.generation.atomically get)) (← BrowserColumns.take (← s.async.generation.atomically get)))")
    replace(s,"emit (frame w (← s.async.busy) (WebWire.framePacket w.frame Editor.paper) (← BrowserField.take (← s.async.generation.atomically get)) (← IdealBrowser.take (← s.async.generation.atomically get)))",
              "emit (frame w (← s.async.busy) (WebWire.framePacket w.frame Editor.paper) (← BrowserField.take (← s.async.generation.atomically get)) (← IdealBrowser.take (← s.async.generation.atomically get)) (← BrowserColumns.take (← s.async.generation.atomically get)))")
    replace(s,'  else if op == "checkProgressiveReference" then',
              '  else if op == "checkColumnReference" then\n    let verifyAudit := ((j.getObjVal? "verifyAudit").bind Json.getBool?).toOption.getD true\n    emit (← ColumnWebChecks.reference s.runtime s.window.m (← s.projectionCache.get).machining verifyAudit)\n  else if op == "checkProgressiveReference" then')
    s=p/"WasmExecutable.lean"
    replace(s,"""unsafe def progredSwitchWithBackend (source : String) (discardDirty mode : UInt32) : IO Unit := do
  if mode > 2 then throw (IO.userError "Invalid analytic renderer")
  Progred.WasmSession.switchDocument source (discardDirty != 0) do
    Progred.BrowserField.configure mode
    Progred.IdealBrowser.configure 1""",
            """unsafe def progredSwitchWithBackend (source : String) (discardDirty mode columnMode : UInt32) : IO Unit := do
  if mode > 2 then throw (IO.userError "Invalid analytic renderer")
  if columnMode > 2 then throw (IO.userError "Invalid CAM preview backend")
  Progred.WasmSession.switchDocument source (discardDirty != 0) do
    Progred.BrowserField.configure mode
    Progred.IdealBrowser.configure 1
    Progred.BrowserColumns.configure columnMode""")
elif a.mode=="host":
    (root/"aot-spike/column-ingest.c").write_bytes(raw("column-ingest.c","8855de46cb5a96ba4f0f34b1386dda91d6a64ee6"))
    link=root/"recovery/link-aot-app.sh"
    old="python3 - <<'PY'\nfrom pathlib import Path\nimport subprocess,os\n"
    replace(link,old,'''grep -F 'progred_columns_take_origins(lean_object*);' aot-spike/generated/Progred.BrowserColumns.c
grep -F 'progred_columns_accept(lean_object*, lean_object*, lean_object*);' aot-spike/generated/Progred.BrowserColumns.c
grep -F 'progred_columns_configure(uint32_t);' aot-spike/generated/Progred.BrowserColumns.c
grep -F 'progred_switch_with_backend(lean_object*, uint32_t, uint32_t, uint32_t);' aot-spike/generated/Progred.WasmExecutable.c
"$cc" -I "$PWD/toolchain-wasm/include" -DLEAN_EMSCRIPTEN -pthread -fwasm-exceptions -O2 -c aot-spike/column-ingest.c -o aot-spike/column-ingest.o
'''+old)
    replace(link,"ex.update(['_progred_ideal_copy'","ex.update(['_progred_columns_copy_origins','_progred_columns_ingest','_progred_columns_configure','_progred_columns_take_origins','_progred_columns_accept','_progred_ideal_copy'")
    replace(link,"aot-spike/ideal-ingest.o aot-spike/fixed-shell/shell.o","aot-spike/ideal-ingest.o aot-spike/column-ingest.o aot-spike/fixed-shell/shell.o")
    mapping=json.loads((HERE/"static-overlay.json").read_text())
    static=root/"static-pack"
    for name,entry in mapping.items():
        assert Path(name).name==name
        path=static/name;data=path.read_bytes()
        assert blob(data)==entry["baseBlob"],(name,"post-source static host")
        for old,new in entry["transforms"]:
            old,new=old.encode(),new.encode()
            assert data.count(old)==1,(name,old[:120])
            data=data.replace(old,new,1)
        path.write_bytes(data)
    for name in ("column-owner.js","column-owner-ci.js","run-column.py","run-column-production.py"):
        shutil.copyfile(HERE/name,static/name)
elif a.mode=="assets":
    kernel=exact(KERNEL,"studies/progred-field-wasm-kernel/kernel.cjs","4dc37c2b158eea1f1f0840e099f54d9c9baf1ce7")
    assert hashlib.sha256(kernel).hexdigest()=="60a5ad889d42be20e9d328a12af744c5c1b0085a2d4b450ea7c6bccbedda02cf"
    prep=raw("prepare-columns.cjs","c16c6f3981080686d22915d71f550b0ad9c276ac")
    assert hashlib.sha256(prep).hexdigest()=="90cb8f7218c0fd5ae0598b017a8f83e1f4579c95ec20efc825258d2a5ceb7991"
    with tempfile.TemporaryDirectory() as tmp:
        t=Path(tmp);(t/"original.cjs").write_bytes(kernel);(t/"prepare.cjs").write_bytes(prep)
        subprocess.run(["node",str(t/"prepare.cjs"),str(t/"original.cjs"),str(t/"adapted.cjs")],check=True)
        adapted=(t/"adapted.cjs").read_bytes()
    assert hashlib.sha256(adapted).hexdigest()=="23e66bccb4905bf7779a94adabcce5e02cc5ac0e38522349924abb8d6abbca4f"
    marker=b'module.exports={bits,f64,Fallback,parseFIELD1,emitWasm,emitJS,emitColumnWasm,PAGES,D};'
    assert adapted.count(marker)==1 and adapted.rstrip().endswith(marker)
    worker=adapted.replace(marker,b'',1)+b'\n'+raw("worker-tail.mjs","7c13eec30c7da0d9a76dddbfb6780e1592168fd2")
    assert len(worker)==15317 and hashlib.sha256(worker).hexdigest()=="1ca31f3b180ff64c76ea9cf6db4deb517194d6ebc46080ca8398f1ed4bc1637b"
    dest=root/"browser-spike/column-assets";dest.mkdir(exist_ok=True)
    (dest/"column-worker.mjs").write_bytes(worker)
    entry={"path":"/browser-spike/column-assets/column-worker.mjs","bytes":len(worker),"sha256":hashlib.sha256(worker).hexdigest()}
    (dest/"manifest.json").write_text(json.dumps(entry,sort_keys=True,indent=2)+"\n")
    (dest/"probe.mjs").write_bytes(raw("probe.mjs","5e5176dc8e8b79f182b94332eeb28b03e20afe5e"))
    print(json.dumps(entry,sort_keys=True))
