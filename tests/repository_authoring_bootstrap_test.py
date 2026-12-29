#!/usr/bin/env python3
"""Regression for the sole tracked KindAuthoring and ProjectionStarter GID
authorities. Run only in a disposable trusted checkout. Tests the actual
native editor and both compiler routes; temporarily uses editor-saved graph
edits to check linked behavior and incremental build, then restores originals.
No capture of ordinary source, no generated text twin, no system install.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

root = Path(__file__).resolve().parents[1]
os.chdir(root)
ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument("--physical", type=Path, required=True)
ap.add_argument("--out", type=Path, required=True)
a = ap.parse_args()
out = a.out.resolve()
physical = a.physical.resolve()
build = root / ".lake/build"
lib = build / "lib/lean"
exe = build / "bin"
cli = exe / "progred_lean"
native = exe / "native_source_workspace_check"
play = exe / "progred_play"
assert not out.exists()
modules = ("KindAuthoring","ProjectionStarter")
gid = {m: root / f"Progred/{m}.lean.gid" for m in modules}
original = {m: p.read_bytes() for m,p in gid.items()}
generated = {m: build / "gid-source/Progred" / (m+".lean") for m in modules}
snapshots = {m: build / "gid-direct-input/Progred" / (m+".lean.gid") for m in modules}
canonical = {m: p.with_suffix(p.suffix+".canonical") for m,p in snapshots.items()}
sha = lambda data: hashlib.sha256(data).hexdigest()
assert all(not p.with_suffix("").exists() for p in gid.values()), "Unexpected text twin"
others = {p: p.read_bytes() for p in (root / "Progred").glob("*.lean.gid") if p not in gid.values()}
assert set(p.name for p in others) >= {m+".lean.gid" for m in
    ("Scrub","Completion","Colors","OrbitCamera","Toolpaths","LeanImport","LeanBuildMain")}
assert all(not p.with_suffix("").exists() for p in others)
out.mkdir(parents=True)
assert (physical/"authoring-verified.txt").read_text() == "true\n"
timings = []
targets = ["lake", "build", "Progred", "Deui", "progred_lean",
           "progred_play", "native_source_workspace_check", "sourceWorkspaceOleans"]
env = dict(os.environ, LEAN_PATH=str(lib))

def run(label, command, environment=None, cwd=None):
    print("==", label, flush=True)
    t = time.monotonic()
    p = subprocess.run(list(map(str, command)), env=environment, cwd=cwd,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (out / f"{label}.log").write_bytes(p.stdout)
    timings.append({"stage": label, "seconds": round(time.monotonic()-t, 3),
                    "status": p.returncode})
    (out / "timings.json").write_text(json.dumps(timings, indent=2)+"\n")
    assert p.returncode == 0, p.stdout.decode(errors="replace")

def install(path, data):
    tmp = path.with_name(path.name + ".authoring-test-tmp")
    with tmp.open("xb") as f:
        f.write(data)
    tmp.replace(path)

def unchanged_protected():
    assert all(p.read_bytes() == data for p, data in others.items())

def stamp(p):
    return sha(p.read_bytes()), p.stat().st_mtime_ns

def probe_source(path, edited):
    single = "false" if edited else "true"
    caption = "gear — " if edited else "gear: "
    path.write_text(f'''import Progred.KindAuthoring
import Progred.ProjectionStarter
open Progred
def sampleRecord : Value := .record ((.nil : Fields Any).set Kinds.name trivial (.text "sample"))
#guard (KindAuthoring.fields? sampleRecord).isSome == {single}
#guard (ProjectionStarter.caption "gear").field? Builtin.Layout.faintContent == some (.text "{caption}")
#check KindAuthoring.instance_field
#check KindAuthoring.definition_fields
#check ProjectionStarter.layout_rows
#check ProjectionStarter.installed_other
#print axioms KindAuthoring.instance_field
#print axioms ProjectionStarter.layout_rows
''')

def independent(label, edited):
    consumer = out / f"{label}-Consumer.lean"
    probe_source(consumer, edited)
    run(label+"-stock-consumer", ["lean", consumer], env)
    # Independent stock compiler oracle, even when the normal Lake route
    # directly builds these GIDs. Keep ordinary export solely in ignored
    # disposable build output; no new captured source or tracked text twin.
    ordinary = out / f"{label}-ordinary"
    sources = ordinary / "source"
    (sources / "Progred").mkdir(parents=True)
    stock = ordinary / "lib"
    shutil.copytree(lib, stock, copy_function=os.symlink)
    stock_env = dict(env, LEAN_PATH=str(stock))
    try:
        for m in modules:
            plain = sources / "Progred" / (m+".lean")
            run(label+"-ordinary-export-"+m, [cli, "export", gid[m], plain])
            folder = stock / "Progred"
            for p in folder.glob(m+".*"):
                p.unlink()
            # Same pinned ordinary Lean and actual normal Lake input setup,
            # but source parsing is an independent clean stock compilation.
            setup = build / "ir" / "Progred" / (m+".setup.json")
            target = folder / (m+".olean")
            run(label+"-ordinary-compile-"+m,
                ["lean", "-DElab.async=false", plain, "--setup", setup, "-o", target],
                stock_env, cwd=sources)
            assert target.is_file() and not target.is_symlink()
        run(label+"-ordinary-consumer", ["lean", consumer], stock_env)
    finally:
        shutil.rmtree(ordinary)
    # Lean resolves the namespace from one search path root. Overlay
    # unchanged compiled dependencies only; the graph-authoritative modules get
    # independent, actual directly-compiled artifacts.
    direct = out / f"{label}-direct"
    shutil.copytree(lib, direct, copy_function=os.symlink)
    try:
        for m in modules:
            folder = direct / "Progred"
            for p in folder.glob(m+".*"):
                p.unlink()
            target = folder / (m+".olean")
            run(label+"-check-"+m, [cli, "check", gid[m], "--trusted"])
            run(label+"-compile-"+m, [cli, "compile", gid[m], target, "--trusted"])
            assert target.is_file() and not target.is_symlink()
        run(label+"-direct-consumer", ["lean", consumer], dict(env, LEAN_PATH=str(direct)))
    finally:
        shutil.rmtree(direct)

run("gid-original-build", targets)
old = {}
for m in modules:
    run("export-"+m, [cli,"export",gid[m],out/(m+"-original.lean")])
    old[m]=(out/(m+"-original.lean")).read_bytes()
    assert snapshots[m].read_bytes()==original[m] and not generated[m].exists()
    run("export-edited-"+m, [cli,"export",physical/(m+"-edited.lean.gid"),out/(m+"-edited.lean")])
    assert (out/(m+"-edited.lean")).read_bytes() == (physical/(m+"-edited-export.lean")).read_bytes()
unchanged_protected()
try:
    run("gid-native-linked", [native, "--authoring-linked-probe", "original", "gear: "])
    independent("gid-original", False)
    # Actual non-code notebook authoring, layout expression and reusable
    # projection graph through the compiled native editor.
    run("actual-layout-authoring", [play, "layout-test", out / "layout"])
    run("actual-library-authoring", [play, "library-export-test", out / "library"])
    tracked = {m: lib / "Progred" / (m+".olean") for m in modules}
    tracked.update({"editing": lib/"Progred/Editing.olean", "native": native,
                    "play": play, "unrelated": lib/"Progred/Colors.olean",
                    "stage0": exe/"gid_seed_export", "stage1": exe/"gid_build_export"})
    original_stamps = {k: stamp(p) for k,p in tracked.items()}
    canonical_before={m:stamp(p) for m,p in canonical.items()}
    run("no-op", targets)
    assert all(stamp(p) == original_stamps[k] for k,p in tracked.items())
    for m in modules:
        install(gid[m], gid[m].read_bytes()+b"\n")
    run("format-only", targets)
    assert all(stamp(p) == original_stamps[k] for k,p in tracked.items())
    assert all(snapshots[m].read_bytes()==gid[m].read_bytes() and not generated[m].exists()
        and stamp(canonical[m])==canonical_before[m] for m in modules)
    for m in modules:
        install(gid[m], original[m])
    subs = {"KindAuthoring": (b"fields.size != 0", b"fields.size != 1"),
            "ProjectionStarter": (b'.append ": "', '.append " — "'.encode())}
    for m, (before, after) in subs.items():
        assert old[m].count(before) == 1
        want = old[m].replace(before,after)
        assert (physical/(m+"-edited-export.lean")).read_bytes() == want
        install(gid[m], (physical/(m+"-edited.lean.gid")).read_bytes())
    run("edited-stock-build", targets)
    run("edited-native-linked", [native,"--authoring-linked-probe","edited","gear — "])
    independent("gid-edited", True)
    for k in ["editing","native","play",*modules]:
        assert stamp(tracked[k]) != original_stamps[k]
    for k in ["unrelated","stage0","stage1"]:
        assert stamp(tracked[k]) == original_stamps[k]
    for m,(before,after) in subs.items():
        assert snapshots[m].read_bytes()==gid[m].read_bytes() and not generated[m].exists()
        run("export-built-edit-"+m, [cli,"export",gid[m],out/(m+"-built-edit.lean")])
        assert (out/(m+"-built-edit.lean")).read_bytes() == old[m].replace(before,after)
    unchanged_protected()
finally:
    # Restore both real authorities even if compiler or behavior checks fail.
    for m in modules:
        install(gid[m], original[m])
    unchanged_protected()
    run("restore-gid-build", targets)
    run("restored-native-linked", [native,"--authoring-linked-probe","original","gear: "])
assert all(gid[m].read_bytes() == original[m] and not gid[m].with_suffix("").exists() for m in modules)
for m in modules:
    assert snapshots[m].read_bytes()==original[m] and not generated[m].exists()
    run("export-restored-"+m, [cli,"export",gid[m],out/(m+"-restored.lean")])
    assert (out/(m+"-restored.lean")).read_bytes()==old[m]
unchanged_protected()
(out/"verified.txt").write_text("true\n")
print("Both tracked authoring implementation GIDs verified through actual physical native edits, direct/stock compiler routes, linked behavior, and exact restoration.")
