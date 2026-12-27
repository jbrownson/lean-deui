#!/usr/bin/env python3
"""One cold real editor build, then equivalent warm legacy/module changes.

The checkout is a temporary detached Git worktree. Neither the production
source nor the normal build directory is edited. No project cache is restored.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import statistics
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OLD = "Invalid sample plane or grid (maximum 256 intervals per axis)."
NEW = "Module pilot body: invalid sample plane or grid (maximum 256 intervals per axis)."
PREFIX = "Module pilot interface: "
HEADER = "import Progred.Toolpaths\nimport Std.Data.HashMap\n"
ABI = """def squareSlice (f : CAD.Field) (halfExtent z : Float) (intervals : Nat) : SliceResult :=
  slice f ⟨-halfExtent,halfExtent,-halfExtent,halfExtent,z,intervals,intervals⟩"""
NEW_ABI = """def squareSlice (f : CAD.Field) (halfExtent z : Float) (intervals : Nat)
    (diagnosticPrefix : String := "Module pilot interface: ") : SliceResult :=
  match slice f ⟨-halfExtent,halfExtent,-halfExtent,halfExtent,z,intervals,intervals⟩ with
  | .ok value => .ok value
  | .error message => .error (diagnosticPrefix ++ message)"""
PUBLIC = "lib/lean/Progred/Slicing.olean"
PRIVATE = PUBLIC + ".private"
TARGETS = ["Deui", "Progred", "progred_play", "runtime_imports_check",
           "slicing_check", "slicing_graph_check", "slicing_module_pilot", "orb_check"]
BUILD = ["lake", "--no-cache", "build", *TARGETS]
ESC = re.compile(r"\x1b\[[0-9;]*[A-Za-z]")
BUILT = re.compile(r"\bBuilt\s+(\S+)")


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def replace_once(source, anchor, replacement):
    require(source.count(anchor) == 1, "Source anchor changed: " + anchor)
    return source.replace(anchor, replacement)


def body(s):
    return replace_once(s, '"' + OLD + '"', '"' + NEW + '"')


def abi(s):
    return replace_once(s, ABI, NEW_ABI)


def module(s):
    return replace_once(s, HEADER,
                        "module\n\npublic import Progred.Toolpaths\n"
                        "public import Std.Data.HashMap\n\npublic section\n")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def inventory(art):
    """Real byte hashes, never build logs/traces/elapsed timestamps."""
    found = {}
    for subdir, patterns in [
        ("lib/lean", ("*.olean", "*.olean.private", "*.olean.server", "*.ilean")),
        ("ir", ("*.c", "*.o", "*.bc", "*.ir")),
        ("native", ("*.o",)),
        ("lib", ("*.a", "*.so")),
        ("bin", ("progred_play", "runtime_imports_check", "slicing_check",
                 "slicing_graph_check", "slicing_module_pilot", "orb_check")),
    ]:
        for pattern in patterns:
            for file in (art / subdir).rglob(pattern):
                if file.is_file() and not file.name.endswith((".trace", ".hash", ".log")):
                    key = str(file.relative_to(art))
                    if key not in found:
                        found[key] = file_digest(file)
    return found


def changed(before, after):
    return sorted(k for k in before.keys() | after.keys() if before.get(k) != after.get(k))


def module_name(job):
    name = job.rsplit("/", 1)[-1]
    return name if re.fullmatch(r"(Deui|Progred|Spike|Embedded)(\.[\w.]+)*", name) else None


def run_git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


class Study:
    def __init__(self, work, out):
        self.work = work
        self.out = out
        self.art = work / ".lake/build"
        self.rows = []
        self.baseline_bits = None
        self.narrow = os.environ.copy()
        self.narrow.pop("PROGRED_FULL_LEAN", None)
        self.narrow["LEAN_NUM_THREADS"] = "2"
        self.full = dict(self.narrow, PROGRED_FULL_LEAN="1")

    def save(self):
        (self.out / "build-results.json").write_text(json.dumps(self.rows, indent=2) + "\n")

    def run(self, name, command, env=None, *, stream=True):
        print("\n==", name, ":", " ".join(command), flush=True)
        start = time.monotonic()
        lines = []
        with (self.out / (name + ".log")).open("w") as log:
            with subprocess.Popen(command, cwd=self.work, env=env or self.narrow,
                                  text=True, errors="replace", stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT) as proc:
                for line in proc.stdout:
                    lines.append(line)
                    log.write(line)
                    if stream or not line.startswith("PILOT_GEOMETRY "):
                        print(line, end="", flush=True)
                code = proc.wait()
        elapsed = round(time.monotonic() - start, 3)
        print(f"{name}: {elapsed}s, exit {code}", flush=True)
        require(code == 0, f"{name} failed ({code})")
        return "".join(lines), elapsed

    def executable(self, name):
        return str(self.art / "bin" / name)

    def dynamic(self, stage, expected, mode, env):
        log, wall = self.run(stage + "-dynamic-" + mode,
                             [self.executable("slicing_module_pilot"), expected], env, stream=False)
        require(re.findall(r"^PILOT_DIAGNOSTIC (.*)$", log, re.M) == [expected],
                "Missing or stale diagnostic in actual GID evaluation")
        loads = re.findall(r"^PILOT_LOAD_NS (\d+)$", log, re.M)
        calls = [(int(i), int(j), int(n)) for i, j, n in
                 re.findall(r"^PILOT_EVAL_NS (\d+) (\d+) (\d+)$", log, re.M)]
        require(len(loads) == 1 and int(loads[0]) > 0, "Missing runtime load measurement")
        require([(i, j) for i, j, _ in calls] == [(i, j) for i in range(3) for j in range(2)]
                and all(n > 0 for _, _, n in calls), "Missing real dynamic eval measurements")
        geometry = re.findall(r"^PILOT_GEOMETRY (.*)$", log, re.M)
        require(len(geometry) > 6 and sum(" count " in x for x in geometry) == 6,
                "Missing exact returned geometry")
        signature = digest("\n".join(geometry).encode())
        # Time, logs and diagnostics are *not* hashed. Only exact ordered
        # coordinates and row counts of the successfully returned value.
        if self.baseline_bits is None:
            self.baseline_bits = signature
        require(signature == self.baseline_bits,
                f"Actual authored contour/hatch geometry changed at {stage}/{mode}")
        return {"runtime_load_ms": int(loads[0]) / 1e6, "wall_seconds": wall,
                "eval_ms": [{"iteration": i, "layer": j, "ms": n/1e6} for i, j, n in calls],
                "eval_median_ms": statistics.median(n/1e6 for _, _, n in calls),
                "geometry_sha256": signature, "diagnostic": expected}

    def stage(self, name, source, expected, before):
        p = self.work / "Progred/Slicing.lean"
        if p.read_bytes() != source.encode():
            p.write_bytes(source.encode())
        log, elapsed = self.run(name + "-build", BUILD)
        built = BUILT.findall(ESC.sub("", log))
        after = inventory(self.art)
        modules = sorted(set(filter(None, map(module_name, built))))
        delta = changed(before, after)
        row = {"stage": name, "build_seconds": elapsed,
               "lean_modules": modules, "lean_module_count": len(modules),
               "all_built": built, "generated_c_objects": [b for b in built if ":c.o" in b],
               "links": [b for b in built if b.endswith(":exe")],
               "public_before": before.get(PUBLIC), "public_after": after.get(PUBLIC),
               "private_before": before.get(PRIVATE), "private_after": after.get(PRIVATE),
               "changed_artifacts": delta,
               "changed_public_oleans": [k for k in delta if k.endswith(".olean")],
               "source_sha256": digest(source.encode()), "verified": False}
        self.rows.append(row)
        self.save()
        (self.out / (name + "-artifact-sha256.json")).write_text(
            json.dumps(after, sort_keys=True, indent=2) + "\n")
        require(after.get(PUBLIC), "Missing Slicing public artifact")
        if name == "legacy-cold":
            require({"Deui.Axioms", "Progred.Axioms"} <= set(modules), "Cold proof guards missing")
        if name.endswith("no-op"):
            require(not built and not delta, "No-op changed jobs or artifact hashes")
        if name.endswith("-abi"):
            require(before.get(PUBLIC) != after.get(PUBLIC), "Public ABI did not change")
            require("Spike.SlicingCheck" in modules,
                    "Changed interface did not invalidate its direct typed caller")
        # All source and runtime checks deliberately occur outside the
        # timed compilation and artifact inventory.
        row["dynamic"] = {}
        for mode, env in [("narrow", self.narrow), ("full", self.full)]:
            row["dynamic"][mode] = self.dynamic(name, expected, mode, env)
            self.save()
            self.run(name + "-runtime-" + mode,
                     [self.executable("runtime_imports_check")], env)
        self.run(name + "-static", [self.executable("slicing_check")])
        self.run(name + "-valid-graph",
                 [self.executable("slicing_graph_check"), "examples/programmable-slice.gid"])
        for guard in ["Deui/Axioms.lean", "Progred/Axioms.lean"]:
            self.run(name + "-source-" + guard.split("/")[0],
                     ["lake", "env", "lean", guard])
        if name in {"legacy-cold", "module-restored"}:
            self.run(name + "-editor-smoke", [self.executable("progred_play"), "smoke"])
            self.run(name + "-orb-dynamic",
                     [self.executable("orb_check"), "examples/woven-orb.gid"])
        row["verified"] = True
        self.save()
        # These test commands are not builds. Do not allow an accidental
        # source guard to regenerate dependencies before the next timing.
        require(inventory(self.art) == after, "Validation mutated build artifact bytes")
        return after

    def measure(self):
        p = self.work / "Progred/Slicing.lean"
        original_bytes = p.read_bytes()
        original = original_bytes.decode("utf-8")
        before = inventory(self.art)
        require(not before, "Cold measurement requires fresh worktree")
        # Verify all anchor transforms before any expensive compilation.
        candidate = module(original)
        stages = [
            ("legacy-cold", original, OLD),
            ("legacy-no-op", original, OLD),
            ("legacy-body", body(original), NEW),
            ("legacy-abi", abi(body(original)), PREFIX + NEW),
            ("module-conversion", candidate, OLD),
            ("module-no-op", candidate, OLD),
            ("module-body", body(candidate), NEW),
            ("module-abi", abi(body(candidate)), PREFIX + NEW),
            ("module-restored", candidate, OLD),
        ]
        (self.out / "source-anchors.json").write_text(json.dumps({
            "base": digest(original_bytes),
            "header_only_candidate": digest(candidate.encode()),
            "stages": {n: digest(src.encode()) for n, src, _ in stages},
            "source_commit": run_git("rev-parse", "HEAD"),
            "targets": TARGETS}, indent=2) + "\n")
        self.run("toolchain-lean", ["lean", "--version"])
        self.run("toolchain-lake", ["lake", "--version"])
        try:
            for name, source, expected in stages:
                before = self.stage(name, source, expected, before)
        finally:
            p.write_bytes(original_bytes)
        rows = {r["stage"]: r for r in self.rows}
        old, new = rows["legacy-body"], rows["module-body"]
        savings = {
            "all_stages_verified": all(r["verified"] for r in self.rows),
            "legacy_body_modules": old["lean_module_count"],
            "module_body_modules": new["lean_module_count"],
            "legacy_body_seconds": old["build_seconds"],
            "module_body_seconds": new["build_seconds"],
            "legacy_abi_modules": rows["legacy-abi"]["lean_module_count"],
            "module_abi_modules": rows["module-abi"]["lean_module_count"],
            "legacy_abi_seconds": rows["legacy-abi"]["build_seconds"],
            "module_abi_seconds": rows["module-abi"]["build_seconds"],
            "module_body_public_unchanged": new["public_before"] == new["public_after"],
            "module_body_private_changed": bool(new["private_after"]) and
                                          new["private_before"] != new["private_after"],
            "exact_geometry_sha256": self.baseline_bits,
            "dynamic_baseline": rows["legacy-no-op"]["dynamic"],
            "dynamic_candidate": rows["module-no-op"]["dynamic"],
            "dynamic_candidate_after_body": new["dynamic"],
        }
        savings["body_rebuild_reduction_observed"] = (
            new["lean_module_count"] < old["lean_module_count"])
        (self.out / "summary.json").write_text(json.dumps(savings, indent=2) + "\n")
        print(json.dumps(savings, indent=2), flush=True)
        # A negative scaling result is useful evidence, not something to
        # conceal. Report after all checks, retain all artifacts in CI.
        require(savings["module_body_public_unchanged"] and
                savings["module_body_private_changed"], "Opaque body artifact invariant not demonstrated")
        require(savings["body_rebuild_reduction_observed"], "No real module rebuild reduction demonstrated")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--worktree-parent", type=Path)
    arg = parser.parse_args()
    out = arg.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    require((ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.34.0",
            "Pilot assumes Lean 4.34.0")
    with tempfile.TemporaryDirectory(prefix="slicing-module-", dir=arg.worktree_parent) as scratch:
        work = Path(scratch) / "checkout"
        subprocess.run(["git", "worktree", "add", "--detach", str(work), "HEAD"],
                       cwd=ROOT, check=True)
        try:
            # Do not add the experimental executable to the real lakefile.
            probe = work / "Spike/SlicingModulePilot.lean"
            require(not probe.exists(), "Pilot conflicts with a real source file")
            probe.write_bytes((HERE / "SlicingModulePilot.lean").read_bytes())
            lakefile = work / "lakefile.lean"
            require("lean_exe slicing_module_pilot" not in lakefile.read_text(), "Target already exists")
            with lakefile.open("a") as f:
                f.write("\nlean_exe slicing_module_pilot where\n"
                        "  root := " + chr(96) + "Spike.SlicingModulePilot\n"
                        "  supportInterpreter := true\n")
            Study(work, out).measure()
        finally:
            subprocess.run(["git", "worktree", "remove", "--force", str(work)],
                           cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
