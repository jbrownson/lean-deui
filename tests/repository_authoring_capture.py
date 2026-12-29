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
    "KindAuthoring": "d432b1d0edefaeb97fd129dd12ab0eb5e756c58882ad85ff32fddfff2901f16e",
    "ProjectionStarter": "6405e7ed96832824580bd857f3eec695f8ad2bebf108fca834972d3a5bd77811",
}
src = {m: root / f"Progred/{m}.lean" for m in modules}
gid = {m: p.with_suffix(".lean.gid") for m, p in src.items()}
old = {m: p.read_bytes() for m, p in src.items()}
sha = lambda data: hashlib.sha256(data).hexdigest()
assert all(sha(old[m]) == h for m, h in modules.items()), "Changed text authority"
assert all(not p.exists() for p in gid.values()), "Existing GID authority"
others = {p: p.read_bytes() for p in (root / "Progred").glob("*.lean.gid")}
assert len(others) == 7, "Expected exact previously reviewed seven authorities"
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
    finally:
        shutil.rmtree(direct)

run("text-baseline", targets)
run("text-linked", [native, "--authoring-linked-probe", "original", "gear: "])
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
    run("no-op", targets)
    assert all(stamp(p) == original_stamps[k] for k,p in tracked.items())
    for m in modules:
        install(gid[m], gid[m].read_bytes()+b"\n")
    run("format-only", targets)
    assert all(stamp(p) == original_stamps[k] for k,p in tracked.items())
    for m in modules:
        install(gid[m], (stage/(m+".lean.gid")).read_bytes())
    physical = out / "physical"
    run("actual-implementation-edits", [native, "--authoring-authorities-only", root, physical])
    assert (physical/"authoring-verified.txt").read_text() == "true\n"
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
    run("restored-native-linked", [native,"--authoring-linked-probe","original","gear: "])
assert all(src[m].read_bytes() == old[m] and not gid[m].exists() for m in modules)
(stage/"manifest.json").write_text(json.dumps({
    "base": subprocess.check_output(["git","rev-parse","HEAD"], text=True).strip(),
    "modules": manifest,
    "priorAuthorities": {str(p.relative_to(root)):sha(data) for p,data in others.items()},
    "verified": True,
},indent=2)+"\n")
print("Two real GID authority captures verified through native and direct/stock compiler routes; original checkout restored.")
