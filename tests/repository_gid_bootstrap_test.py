#!/usr/bin/env python3
"""Native repository source-authority regression; run in a disposable checkout.

The normal Lake build must have no tracked .lean twin for either module.
Exercise actual editor Save, ordinary Lean mixed imports, native C/link
invalidation, stale generated-source repair, and failure at ambiguous or
missing authority. The graph is restored even if a probe fails.
"""
import argparse
import hashlib
import difflib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / ".lake/build"
SOURCE = ROOT / "Progred"
SCRUB = SOURCE / "Scrub.lean.gid"
COMPLETION = SOURCE / "Completion.lean.gid"
GENERATED = BUILD / "gid-source/Progred"
SNAPSHOTS = BUILD / "gid-direct-input/Progred"
LIB = BUILD / "lib/lean"
EXE = BUILD / "bin"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stamp(path):
    return [digest(path), path.stat().st_mtime_ns]


def atomically(path, data):
    temp = path.with_suffix(path.suffix + ".bootstrap-tmp")
    temp.write_bytes(data)
    temp.replace(path)


class Recorder:
    def __init__(self, out):
        self.out = out
        out.mkdir(parents=True, exist_ok=False)
        self.rows = []

    def run(self, label, command, *, expected=None, env=None):
        print(f"== {label}", flush=True)
        start = time.monotonic()
        p = subprocess.run(list(map(str, command)), cwd=ROOT, env=env,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (self.out / (label + ".log")).write_bytes(p.stdout)
        text = p.stdout.decode("utf-8", "replace")
        self.rows.append({"label": label, "seconds": round(time.monotonic()-start, 3),
                          "status": p.returncode})
        (self.out / "timings.json").write_text(json.dumps(self.rows, indent=2) + "\n")
        if expected is None:
            assert p.returncode == 0, text
        else:
            assert p.returncode != 0 and expected in text, text
        return text


def check(out):
    rec = Recorder(out)
    cli = EXE / "progred_lean"
    native = EXE / "repository_scrub_probe"
    graph_bytes = SCRUB.read_bytes()
    completion_bytes = COMPLETION.read_bytes()
    original_hashes = {p.name: digest(p) for p in [SCRUB, COMPLETION]}
    assert all(not p.with_suffix("").exists() for p in [SCRUB, COMPLETION])
    rec.run("initial-build", ["lake", "build", "repository_bootstrap_check",
                              "repository_scrub_probe", "Progred", "progred_lean", "progred_play"])
    # Both ordinary code and proofs really use these modules.
    rec.run("native-original", [native, "original"])
    for mod in ("Scrub", "Completion"):
        text = rec.run("native-open-" + mod,
                    [EXE / "progred_play", SOURCE / (mod + ".lean.gid"), "%1200,900"])
        assert "import Progred." in text, "Native editor did not project the actual module"
    rec.run("source-opening", [EXE / "repository_bootstrap_check", out / "editor"])
    for mod in ("Scrub", "Completion"):
        g = SOURCE / (mod + ".lean.gid")
        exported = out / (mod + ".lean")
        rec.run("export-" + mod, [cli, "export", g, exported])
        assert not (GENERATED / exported.name).exists()
        assert (SNAPSHOTS / (mod + ".lean.gid")).read_bytes()==g.read_bytes()
        rec.run("direct-check-" + mod, [cli, "check", g, "--trusted"])
    # Independently ordinary Lean must consume native compiler artifacts and
    # the two directly checked GID artifacts without the generated text.
    consumer = out / "Consumer.lean"
    probe = """import Progred.Scrub
import Progred.Completion
open Progred
#guard ((Scrub.beginAt [] 0 0 ⟨1,1⟩ 100 false).travel [⟨3,0⟩]).dragging
#guard ((Scrub.beginAt [] 0 0 ⟨1,1⟩ 100 false).travel [⟨4,0⟩]).dragging
#check Progred.Completion.indexed_ok
#check Progred.Completion.resume_ok
"""
    consumer.write_text(probe)
    env = dict(os.environ, LEAN_PATH=str(LIB))
    rec.run("normal-downstream", ["lean", consumer], env=env)
    direct = out / "direct-lib"
    shutil.copytree(LIB, direct)
    try:
        for mod in ("Scrub", "Completion"):
            for p in (direct / "Progred").glob(mod + ".*"):
                p.unlink()
            rec.run("direct-compile-" + mod,
                    [cli, "compile", SOURCE / (mod + ".lean.gid"),
                     direct / "Progred" / (mod + ".olean"), "--trusted"])
            assert (direct / "Progred" / (mod + ".olean")).stat().st_size
        rec.run("direct-downstream", ["lean", consumer],
                env=dict(os.environ, LEAN_PATH=str(direct)))
    finally:
        # Don't retain a whole redundant artifact tree as CI evidence.
        shutil.rmtree(direct)
    olean = LIB / "Progred/Scrub.olean"
    dependent = LIB / "Progred/Display.olean"
    unrelated = LIB / "Progred/CAD.olean"
    ccode = BUILD / "ir/Progred/Scrub.c"
    virtual = GENERATED / "Scrub.lean"
    snapshot = SNAPSHOTS / "Scrub.lean.gid"
    canonical = snapshot.with_suffix(snapshot.suffix + ".canonical")
    header = snapshot.with_suffix(snapshot.suffix + ".header.json")
    receipt = header.with_suffix(header.suffix + ".seal")
    warm_targets = ["lake", "build", "repository_scrub_probe",
                    "+Progred.Display:olean"]
    artifact_paths = [olean, dependent, unrelated, ccode, native]
    warm = {p: stamp(p) for p in [*artifact_paths, snapshot, canonical, header, receipt]}
    rec.run("warm-noop", warm_targets)
    assert all(stamp(p) == before for p, before in warm.items()), "No-op rebuilt artifacts"
    original_source = (out / "Scrub.lean").read_bytes()
    assert not virtual.exists() and snapshot.read_bytes()==graph_bytes
    try:
        # Repair the exact raw snapshot and its receipt, not text source.
        snapshot.write_bytes(graph_bytes + b"\nINVALID GID\n")
        rec.run("tampered-intermediate", warm_targets)
        assert snapshot.read_bytes()==graph_bytes and not virtual.exists()
        assert all(stamp(p)==warm[p] for p in artifact_paths)
        receipt.unlink()
        rec.run("missing-receipt", warm_targets)
        assert snapshot.read_bytes()==graph_bytes and not virtual.exists()
        assert all(stamp(p)==warm[p] for p in artifact_paths)
        # The raw bytes change; the validated canonical whole graph and
        # module artifacts must not change, including their timestamps.
        atomically(SCRUB, graph_bytes + b"\n")
        rec.run("format-only", warm_targets)
        assert snapshot.read_bytes()==graph_bytes+b"\n" and not virtual.exists()
        assert stamp(canonical)==warm[canonical]
        assert all(stamp(p)==warm[p] for p in artifact_paths)

        # The exact graph written by the real editor must change the
        # ordinary compiler and linked behavior, with the actual import
        # dependent rebuilt but an unrelated module untouched.
        edited = out / "editor/Scrub.edited.lean.gid"
        atomically(SCRUB, edited.read_bytes())
        rec.run("real-graph-edit-build", warm_targets)
        assert snapshot.read_bytes()==edited.read_bytes() and not virtual.exists()
        rec.run("export-built-edit", [cli,"export",SCRUB,out/"Scrub-edited.lean"])
        edited_source=(out/"Scrub-edited.lean").read_bytes()
        assert edited_source==original_source.replace(b"< 9 then", b"< 16 then")
        for a,b,label in [(original_source, edited_source, "exported-Lean"),
                          (graph_bytes, edited.read_bytes(), "actual-GID")]:
            delta = "".join(difflib.unified_diff(a.decode().splitlines(keepends=True),
                b.decode().splitlines(keepends=True), fromfile="before", tofile="after"))
            (out / (label + ".diff")).write_text(delta)
            assert len(delta.splitlines()) < 50, "One graph edit produced an unexpectedly broad diff"
        assert stamp(olean)[0] != warm[olean][0]
        assert stamp(dependent)[1] != warm[dependent][1]
        assert stamp(unrelated) == warm[unrelated]
        assert stamp(ccode)[0] != warm[ccode][0]
        assert stamp(native)[0] != warm[native][0]
        rec.run("native-edited", [native, "edited"])
        edited_consumer = out / "EditedConsumer.lean"
        edited_consumer.write_text(
            "import Progred.Scrub\nopen Progred\n" +
            "#guard !((Scrub.beginAt [] 0 0 ⟨1,1⟩ 100 false).travel [⟨3,0⟩]).dragging\n" +
            "#guard ((Scrub.beginAt [] 0 0 ⟨1,1⟩ 100 false).travel [⟨4,0⟩]).dragging\n")
        rec.run("ordinary-edited-downstream", ["lean", edited_consumer], env=env)
        # Recompile the edited stored Syntax directly into a separate
        # ordinary package artifact tree. This is deliberately a different
        # route from the Lake-generated text compilation just tested.
        direct_edit = out / "direct-edit-lib"
        shutil.copytree(LIB, direct_edit)
        try:
            for p in (direct_edit / "Progred").glob("Scrub.*"):
                p.unlink()
            rec.run("direct-edited-compile", [cli, "compile", SCRUB,
                    direct_edit / "Progred/Scrub.olean", "--trusted"])
            rec.run("direct-edited-downstream", ["lean", edited_consumer],
                    env=dict(os.environ, LEAN_PATH=str(direct_edit)))
        finally:
            shutil.rmtree(direct_edit)

        # Deliberate source authority failures must not reuse previously
        # exported or compiled outputs.
        twin = SCRUB.with_suffix("")
        try:
            twin.write_bytes(original_source)
            rec.run("competing-authority", warm_targets, expected="Competing .lean and .lean.gid")
        finally:
            twin.unlink(missing_ok=True)
        atomically(SCRUB, completion_bytes)
        rec.run("wrong-module-identity", warm_targets, expected="logical module does not match Lake target")
        assert not virtual.exists(), "Failed direct input left ordinary source"
        atomically(SCRUB, b"not an authoritative GID")
        rec.run("malformed-graph", warm_targets, expected="gid-direct-header")
        assert not virtual.exists(), "Malformed direct authority left ordinary source"
        SCRUB.unlink()
        rec.run("missing-authority", warm_targets, expected="Scrub.lean")
    finally:
        atomically(SCRUB, graph_bytes)
        assert not SCRUB.with_suffix("").exists()
        # Restore all affected ordinary compiler/proof artifacts before
        # leaving the disposable CI checkout.
        rec.run("restored-build", ["lake", "build", "repository_scrub_probe", "Progred"])
        rec.run("native-restored", [native, "original"])
        assert {p.name: digest(p) for p in [SCRUB, COMPLETION]} == original_hashes
    assert snapshot.read_bytes()==graph_bytes and not virtual.exists()
    rec.run("export-restored", [cli,"export",SCRUB,out/"Scrub-restored.lean"])
    assert (out/"Scrub-restored.lean").read_bytes()==original_source
    (out / "verified.json").write_text(json.dumps({
        "verified": True, "modules": original_hashes,
        "source_sha256": hashlib.sha256(original_source).hexdigest(),
        "graph_edit": "Scrub.advance threshold 9 -> 16 -> 9",
    }, indent=2) + "\n")
    print("Repository GID source authority, native linked behavior, edit/restore, and stale input guards passed.")


if __name__ == "__main__":
    args = argparse.ArgumentParser()
    args.add_argument("--out", required=True, type=Path)
    check(args.parse_args().out.resolve())
