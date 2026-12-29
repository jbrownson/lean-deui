#!/usr/bin/env python3
"""Capture two actual native editor implementation modules in a disposable
trusted checkout; verify both compiler routes and physical editor authoring.
No compiler downloads, public publication, or committed changes.
Only .lake evidence/authorities contains the proposed GID source artifact.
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
ap.add_argument("--disposable-checkout", action="store_true", required=True)
ap.add_argument("--out", type=Path, required=True)
a = ap.parse_args()
out = a.out.resolve()
build = root / ".lake/build"
lib = build / "lib/lean"
exe = build / "bin"
cli = exe / "progred_lean"
native = exe / "native_source_workspace_check"
play = exe / "progred_play"
assert out.is_relative_to(root / ".lake") and not out.exists()
modules = {
    "ListAction": "942e4ecfe502ac59f406471b0703a34975dfcca4",
    "ListReorder": "bfc145d5642278a0c7542dbf4f850c2a6ece44c6",
}
src = {m: root / f"Progred/{m}.lean" for m in modules}
gid = {m: p.with_suffix(".lean.gid") for m, p in src.items()}
old = {m: p.read_bytes() for m, p in src.items()}
sha = lambda data: hashlib.sha256(data).hexdigest()
assert all(hashlib.sha1(b"blob " + str(len(old[m])).encode() + b"\0" + old[m]).hexdigest() == h for m, h in modules.items()), "Changed text authority"
assert all(not p.exists() for p in gid.values()), "Existing GID authority"
others = {p: p.read_bytes() for p in (root / "Progred").glob("*.lean.gid")}
assert len(others) == 9, "Expected exact previously reviewed nine authorities"
assert all(not p.with_suffix("").exists() for p in others)
out.mkdir(parents=True)
stage = out / "authorities"
stage.mkdir()
capture = out / "capture"
capture.mkdir()
timings = []
targets = ["lake", "build", "Progred", "Deui", "progred_lean",
           "progred_play", "native_source_workspace_check", "sourceWorkspaceOleans"]
env = dict(os.environ, LEAN_PATH=str(lib))

def run(label, command, environment=None):
    print("==", label, flush=True)
    t = time.monotonic()
    p = subprocess.run(list(map(str, command)), env=environment,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (out / f"{label}.log").write_bytes(p.stdout)
    timings.append({"stage": label, "seconds": round(time.monotonic()-t, 3),
                    "status": p.returncode})
    (out / "timings.json").write_text(json.dumps(timings, indent=2)+"\n")
    assert p.returncode == 0, p.stdout.decode(errors="replace")

def install(path, data):
    tmp = path.with_name(path.name + ".capture-tmp")
    with tmp.open("xb") as f:
        f.write(data)
    tmp.replace(path)

def unchanged_protected():
    assert all(p.read_bytes() == data for p, data in others.items())

def stamp(p):
    return sha(p.read_bytes()), p.stat().st_mtime_ns

def probe_source(path, edited):
    # The edits are intentionally definitionally equivalent. Independent
    # consumer checks the same observable behavior and original proof API.
    path.write_text('''import Progred.ListAction
import Progred.ListReorder
open Progred
#guard ListReorder.destination 0 true == 1
#guard ListReorder.destination 7 true == 8
#guard ListReorder.destination 7 false == 6
#guard ListReorder.destination 0 false == 0
example (n : Nat) (later : Bool) : ListReorder.destination n later =
    (if later then n + 1 else n - 1) := rfl
#check ListAction.append_prefix
#check ListAction.append_fresh
#check ListAction.append_grows
#check ListReorder.Move.keeps_other
#check ListReorder.Move.untouched_order
#check ListReorder.Move.at_destination
#check ListReorder.readdress_unaffected
#print axioms ListAction.append_fresh
#print axioms ListReorder.Move.keeps_other
#print axioms ListReorder.readdress_unaffected
''')

def linked(label):
    # Real native input tests call the linked implementations, including
    # occurrence identity, shared references, append and history.
    run(label+"-reorder", [play, "reorder-test", out / (label+"-reorder-scenes")])
    run(label+"-evidence-append", [play, "examples/evidence.gid", "append-test", "evidence"])
    run(label+"-layer-append", [play, "examples/programmable-slice.gid", "append-test", "layers"])
    (out/(label+".log")).write_text("Actual linked reorder, evidence append, layer append all passed.\n")

def independent(label, edited):
    consumer = out / f"{label}-Consumer.lean"
    probe_source(consumer, edited)
    run(label+"-stock-consumer", ["lean", consumer], env)
    assert b"sorryAx" not in (out/(label+"-stock-consumer.log")).read_bytes()
    # Lean resolves the namespace from one search path root. Overlay
    # unchanged compiled dependencies only; newly captured modules get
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
        assert b"sorryAx" not in (out/(label+"-direct-consumer.log")).read_bytes()
    finally:
        shutil.rmtree(direct)

run("text-baseline", targets)
linked("text-linked")
manifest = {}
for m in modules:
    raw = capture / (m+".lean.gid")
    detached = capture / (m+"-detached.lean.gid")
    stable = stage / (m+".lean.gid")
    run("capture-"+m, [cli, "import-authoritative", src[m].relative_to(root), raw,
                       "--trusted", "--root", root, "--compact"])
    run("detach-"+m, [cli, "detach-compiler", raw, detached])
    run("stable-"+m, [cli, "compact-selective", detached, stable])
    run("roundtrip-"+m, [cli, "export", stable, capture / (m+".lean")])
    assert (capture / (m+".lean")).read_bytes() == old[m]
    run("check-captured-"+m, [cli, "check", stable, "--trusted"])
    manifest[m] = {"sourceSHA256": sha(old[m]), "sourceBytes": len(old[m]),
                   "gidSHA256": sha(stable.read_bytes()), "gidBytes": stable.stat().st_size}
# Source exists in the checkout until this explicit temporary test phase.
# Always restore original text even if a compiler or native test fails.
backup = out / "original-source"
backup.mkdir()
for m, data in old.items():
    (backup / (m+".lean")).write_bytes(data)

try:
    for m in modules:
        src[m].unlink()
        install(gid[m], (stage / (m+".lean.gid")).read_bytes())
    run("sole-gid-stock-build", targets)
    for m in modules:
        assert (build / "gid-source/Progred" / (m+".lean")).read_bytes() == old[m]
        assert not src[m].exists()
    unchanged_protected()
    linked("gid-native-linked")
    independent("gid-original", False)
    tracked = {m: lib / "Progred" / (m+".olean") for m in modules}
    tracked.update({"editing": lib/"Progred/Editing.olean", "native": native,
                    "play": play, "unrelated": lib/"Progred/Colors.olean",
                    "stage0": exe/"gid_seed_export", "stage1": exe/"gid_build_export"})
    original_stamps = {k: stamp(p) for k,p in tracked.items()}
    run("no-op", targets)
    assert all(stamp(p) == original_stamps[k] for k,p in tracked.items())
    for m in modules:
        install(gid[m], gid[m].read_bytes()+b"\n")
    run("format-only", targets)
    assert all(stamp(p) == original_stamps[k] for k,p in tracked.items())
    for m in modules:
        install(gid[m], (stage/(m+".lean.gid")).read_bytes())
    physical = out / "physical"
    run("actual-implementation-edits", [native, "--list-authorities-only", root, physical])
    assert (physical/"list-authoring-verified.txt").read_text() == "true\n"
    subs = {"ListAction": (b"Position.between (old.getLast?.map Prod.fst) none", b"id (Position.between (old.getLast?.map Prod.fst) none)"),
            "ListReorder": (b"if later then index + 1 else index - 1", b"if later then index.succ else index - 1")}
    for m, (before, after) in subs.items():
        assert old[m].count(before) == 1
        want = old[m].replace(before,after)
        assert (physical/(m+"-edited-export.lean")).read_bytes() == want
        install(gid[m], (physical/(m+"-edited.lean.gid")).read_bytes())
    run("edited-stock-build", targets)
    linked("edited-native-linked")
    independent("gid-edited", True)
    # Equivalent rewrites need not perturb an unchanged downstream binary.
    # Both authoritative modules must nevertheless have rebuilt artifacts.
    for k in modules:
        assert stamp(tracked[k]) != original_stamps[k]
    for k in ["unrelated","stage0","stage1"]:
        assert stamp(tracked[k]) == original_stamps[k]
    for m,(before,after) in subs.items():
        assert (build/"gid-source/Progred"/(m+".lean")).read_bytes() == old[m].replace(before,after)
    unchanged_protected()
finally:
    # No tracked changes survive this test, even on assertion failure.
    for m in modules:
        if gid[m].exists():
            gid[m].unlink()
        if not src[m].exists():
            install(src[m], old[m])
    unchanged_protected()
    run("restore-text-build", targets)
    linked("restored-native-linked")
assert all(src[m].read_bytes() == old[m] and not gid[m].exists() for m in modules)
(stage/"manifest.json").write_text(json.dumps({
    "base": subprocess.check_output(["git","rev-parse","HEAD"], text=True).strip(),
    "modules": manifest,
    "priorAuthorities": {str(p.relative_to(root)):sha(data) for p,data in others.items()},
    "verified": True,
},indent=2)+"\n")
print("Two real list GID authority captures verified through native and direct/stock compiler routes; original checkout restored.")
