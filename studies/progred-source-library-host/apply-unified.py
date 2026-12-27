#!/usr/bin/env python3
"""Opt-in implementation-source snapshots on actual verified unified host.
Run AFTER the current field-release prepare.py lean/host phases on a
disposable clone. No changes to the existing unified production release.
"""
import argparse,hashlib,json,pathlib,shutil,subprocess,sys,zipfile,tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
HOST="1c30609006e8c4f6db0e87a42b276d66f58c4ec5"
LIB="173366779a560fdb7deba5ae956e93ff7d8e7854"
def git(repo,*args):return subprocess.check_output(["git","-C",str(repo),*args])
def blob(data):return hashlib.sha1(f"blob {len(data)}\0".encode()+data).hexdigest()
def exact(repo,rev,path,sha):
    data=git(repo,"show",rev+":"+path)
    assert blob(data)==sha,(rev,path)
    return data
def replace(path,old,new):
    s=path.read_text()
    assert s.count(old)==1,(path,old[:100])
    path.write_text(s.replace(old,new,1))
p=argparse.ArgumentParser();p.add_argument("mode",choices=("lean","host","install"))
p.add_argument("root",type=Path);p.add_argument("--repo",type=Path)
p.add_argument("--fixtures",type=Path);a=p.parse_args()
root=a.root.resolve();host=root.parent.parent
repo=(a.repo or HERE.parent.parent).resolve()
assert root==host/"studies/wasm-port" and git(host,"rev-parse","HEAD").decode().strip()==HOST
project=root/"project"
assert (project/"wasm-profile").read_text().strip()=="current"
assert (project/"wasm-text-backend").read_text().strip()=="browser"
assert (project/"wasm-source-reader").read_text().strip()=="1"
if a.mode=="lean":
    # Exact native SourceLibrary helper (tested read-only native, no compiler
    # graph claim). Exact proven compact writer from current native source;
    # the normal writer is unchanged for all nine existing fixtures.
    src=project/"Progred/SourceLibrary.lean";assert not src.exists()
    src.write_bytes(exact(repo,LIB,"Progred/SourceLibrary.lean","ac9e0ab6e90c1a1c0aa9c1a19397af7d9cc09257"))
    gid=project/"Progred/GidText.lean"
    assert blob(gid.read_bytes())=="76da0fe0848e15bd8df6b3bf9e793781b6f200e9","Unexpected unified host GID writer"
    gid.write_bytes(exact(repo,LIB,"Progred/GidText.lean","e177c40e8be955ddafe3e9e9a683000144eac8c4"))
    s=project/"Progred/WasmSession.lean"
    replace(s,"import Progred.WasmSourceChecks\n","import Progred.WasmSourceChecks\nimport Progred.SourceLibrary\n")
    replace(s,"unsafe def startIn (rt : Run.Runtime)",'''private def sourceSnapshot (doc : Document) : Bool :=
  (SourceLibrary.sourceFile doc).isOk

private def snapshotGid (doc : Document) (lib : Library) : String :=
  if sourceSnapshot doc then GidText.writeCompact doc lib else GidText.write doc lib

unsafe def startIn (rt : Run.Runtime)''')
    replace(s,'  let _ ← files.write "document.gid" (GidText.write doc Builtin.library)',
              '  let _ ← files.write "document.gid" (snapshotGid doc Builtin.library)')
    replace(s,'toJson (GidText.write s.window.m.doc s.window.m.library)','toJson (snapshotGid s.window.m.doc s.window.m.library)')
    replace(s,'  if op == "checkSourceFixture" then','''  if op == "sourceOutline" then
    match SourceLibrary.readingState s.window.m with
    | .ok data => emit data
    | .error e => throw (IO.userError e)
  else if op == "sourceFocus" || op == "sourceBack" then
    unless sourceSnapshot s.window.m.doc do throw (IO.userError "Not a verified implementation source snapshot")
    let moved ← if op == "sourceFocus" then
      let .ok id := (j.getObjVal? "id").bind Json.getStr? |
        throw (IO.userError "Source outline needs a valid declaration ID")
      match SourceLibrary.focus s.window id with
      | .ok m => pure m
      | .error e => throw (IO.userError e)
    else pure (Model.goBack s.window.reading s.window.m)
    let w := (s.window.edited moved.emitted).settled
    let w := (← Outside.given s.effects w).1
    session.set (some { s with window := w.sent })
    emit (frame w (← s.async.busy) (WebWire.framePacket w.frame Editor.paper) (← BrowserField.take (← s.async.generation.atomically get)) (← IdealBrowser.take (← s.async.generation.atomically get)))
  else if op == "checkSourceFixture" then''')
    # Read-only snapshots never hand pending save/open/paste requests or
    # prospective document mutations to Outside.given. Discrete inputs
    # finish clipboard copy through the genuine host effect, only AFTER
    # the candidate is verified. Normal documents still use Outside.batch.
    replace(s,'    let w ← Outside.batch s.effects s.window (App.batches (Screen.readEvents (words j)).toList)\n    let w := (← Outside.given s.effects w).1', '''    let inputs := App.batches (Screen.readEvents (words j)).toList
    let w ← if !sourceSnapshot s.window.m.doc then Outside.batch s.effects s.window inputs
      else do
        let mut current := s.window
        for input in inputs do
          let proposed := match input with
            | .moves samples => current.moves samples
            | .wheels samples => current.wheels samples
            | .single e => current.input e
          let viewOnly := match input with
            | .moves .. | .wheels .. => true
            | .single (.resize ..) | .single (.density ..) | .single (.focus ..) | .single .leave => true
            | _ => false
          if !proposed.m.dirty && proposed.m.undo.length == current.m.undo.length &&
              proposed.m.redo.length == current.m.redo.length &&
              !proposed.m.pasteAsked && proposed.m.openAsked.isNone && proposed.m.saveAsked.isNone &&
              !proposed.m.quitAsked &&
              (viewOnly || (proposed.m.doc.root == current.m.doc.root && proposed.m.doc.cells.toList == current.m.doc.cells.toList)) then
            current ← match input with
              | .single e => s.effects.input current e
              | _ => pure proposed
        pure current
    let w := (← Outside.given s.effects w).1''')
    replace(s,'    if op == "pasteText" then','    if op == "pasteText" && !sourceSnapshot s.window.m.doc then')
    (project/"wasm-source-library").write_text("1\n")
elif a.mode=="host":
    # Existing combined host prep already copied the exact nine-fixture,
    # exact-F64/Fidget/SWEEP/live-switch static files into this directory.
    static=root/"static-pack"
    mapping=json.loads((HERE/"static-overlay.json").read_text())
    for name,entry in mapping.items():
        assert Path(name).name==name
        path=static/name;data=path.read_bytes()
        assert blob(data)==entry["baseBlob"],name
        for old,new in entry["transforms"]:
            old,new=old.encode(),new.encode()
            assert data.count(old)==1,(name,old[:100])
            data=data.replace(old,new,1)
        path.write_bytes(data)
    for name in ("source_library_profile.py","source-library-outline.mjs","run-source-library.py"):
        shutil.copyfile(HERE/name,static/name)
elif a.mode=="install":
    # Actual native verified compact artifacts only; never embed them in the
    # evaluation library or generate a fake source document from text.
    assert a.fixtures is not None and (project/"wasm-source-library").read_text().strip()=="1"
    incoming=a.fixtures.resolve()
    sys.path.insert(0,str(HERE))
    from source_library_profile import source_library
    with tempfile.TemporaryFile() as f:
        with zipfile.ZipFile(f,"w") as z:
            z.writestr("project/wasm-source-library","1\n")
            z.write(incoming/"source-library.json","project/source-library.json")
            for slug in ("editor-source-lean-data","editor-source-projection-fields","editor-source-display"):
                z.write(incoming/(slug+".gid"),"project/examples/"+slug+".gid")
        f.seek(0)
        with zipfile.ZipFile(f) as z:data=source_library(z,True)
    for row in data["modules"]:
        # Independently bind published source metadata to actual exact host
        # implementation source bytes (not a browser-authored filename).
        original=git(host,"show",HOST+":"+row["file"])
        assert blob(original)==row["sourceBlob"] and len(original)==row["sourceBytes"] and hashlib.sha256(original).hexdigest()==row["sourceSha256"]
        dest=project/"examples"/(row["id"]+".gid")
        assert not dest.exists()
        shutil.copyfile(incoming/(row["id"]+".gid"),dest)
    assert not (project/"source-library.json").exists()
    shutil.copyfile(incoming/"source-library.json",project/"source-library.json")
else:raise ValueError(a.mode)
