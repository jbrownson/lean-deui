#!/usr/bin/env python3
"""Isolate legal module prerequisites and one real typed client.

One detached cold checkout, equivalent legacy and closure-only body edits,
then a converted direct client. Legacy consumers deliberately remain legacy.
No project cache is restored; no production sources are edited.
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
SLICING = "Progred/Slicing.lean"
STATIC = "Spike/SlicingCheck.lean"
HEADERS = {
    "Progred/CAD.lean": "import Init\n",
    "Progred/Toolpaths.lean": "import Progred.CAD\n",
    SLICING: "import Progred.Toolpaths\nimport Std.Data.HashMap\n",
    STATIC: "import Progred.Slicing\n",
}
STATIC_MAIN = "def main : IO Unit := do"
STATIC_SENTINEL = """-- The new public client can use a proved law without unfolding
-- either the CAD or Toolpaths implementation.
example (a b : CAD.Rows) :
    CAD.pathSegments (a ++ b) = CAD.pathSegments a ++ CAD.pathSegments b :=
  CAD.paths_append a b

-- These laws remain usable propositionally from the exported interface,
-- even though their implementation definitions are intentionally opaque.
example (f : CAD.Field) (dx dy dz x y z : Float) :
    CAD.translate f dx dy dz x y z = f (x-dx) (y-dy) (z-dz) :=
  CAD.translate_at f dx dy dz x y z

example (safeZ limit : Float) (p : CAD.Point) (ps : CAD.Row) :
    (CAD.rowMoves safeZ limit (p::ps)).take 2 =
      [CAD.Move.rapidZ safeZ, CAD.Move.rapidXY p.x p.y] :=
  CAD.row_starts_retracted safeZ limit p ps

def main (args : List String) : IO Unit := do
  let [expected] := args | throw (IO.userError "Expected diagnostic argument")
  match squareSlice (sphere 4) 5 0 0 with
  | .error message =>
    check (message == expected) s!"Stale static diagnostic: expected {expected}, got {message}"
    IO.println s!"PILOT_STATIC_DIAGNOSTIC {message}"
  | .ok _ => throw (IO.userError "Invalid static grid unexpectedly produced a slice")"""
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
           "slicing_check", "slicing_graph_check", "slicing_module_pilot", "orb_check",
           "toolpath_check", "review_check", "cad_check"]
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


def module(s, path):
    header = HEADERS[path]
    require(s.startswith(header), f"Header changed: {path}")
    exported = "".join("public " + line for line in header.splitlines(keepends=True))
    return "module\n\n" + exported + "\npublic section\n" + s[len(header):]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def inventory(art):
    """Real byte hashes, never build logs/traces/elapsed timestamps."""
    found = {}
    for subdir, patterns in [
        ("lib/lean", ("*.olean", "*.olean.private", "*.olean.server", "*.ilean", "*.ir", "*.ir.sig")),
        ("ir", ("*.c", "*.o", "*.bc", "*.ir", "*.ir.sig")),
        ("native", ("*.o",)),
        ("lib", ("*.a", "*.so")),
        ("bin", ("progred_play", "runtime_imports_check", "slicing_check",
                 "slicing_graph_check", "slicing_module_pilot", "orb_check",
                 "toolpath_check", "review_check", "cad_check")),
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

    def stage(self, name, sources, expected, before):
        for path, source in sources.items():
            p = self.work / path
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
               "source_sha256": {p: digest(src.encode()) for p, src in sources.items()},
               "static_client_public_before": before.get("lib/lean/Spike/SlicingCheck.olean"),
               "static_client_public_after": after.get("lib/lean/Spike/SlicingCheck.olean"),
               "static_client_private_before": before.get("lib/lean/Spike/SlicingCheck.olean.private"),
               "static_client_private_after": after.get("lib/lean/Spike/SlicingCheck.olean.private"),
               "verified": False}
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
        static_log, _ = self.run(name + "-static", [self.executable("slicing_check"), expected])
        require(re.findall(r"^PILOT_STATIC_DIAGNOSTIC (.*)$", static_log, re.M) == [expected],
                "Missing or stale compiled static diagnostic")
        self.run(name + "-valid-graph",
                 [self.executable("slicing_graph_check"), "examples/programmable-slice.gid"])
        for guard in ["Deui/Axioms.lean", "Progred/Axioms.lean"]:
            self.run(name + "-source-" + guard.split("/")[0],
                     ["lake", "env", "lean", guard])
        if name in {"legacy-cold", "closure-conversion", "client-restored"}:
            self.run(name + "-editor-smoke", [self.executable("progred_play"), "smoke"])
            self.run(name + "-orb-dynamic",
                     [self.executable("orb_check"), "examples/woven-orb.gid"])
            self.run(name + "-toolpath", [self.executable("toolpath_check")])
            self.run(name + "-review", [self.executable("review_check")])
            self.run(name + "-cad", [self.executable("cad_check"), "examples/fidget-cube.gid"])
        row["verified"] = True
        self.save()
        # These test commands are not builds. Do not allow an accidental
        # source guard to regenerate dependencies before the next timing.
        require(inventory(self.art) == after, "Validation mutated build artifact bytes")
        return after

    def measure(self):
        originals = {p: (self.work / p).read_bytes() for p in HEADERS}
        sources = {p: data.decode("utf-8") for p, data in originals.items()}
        before = inventory(self.art)
        require(not before, "Cold measurement requires fresh worktree")
        # The direct typed client is the actual repository test with a
        # tiny additional sentinel/proof, identical in all stages except
        # its module header. No production source gets this test mutation.
        legacy = dict(sources)
        legacy[STATIC] = replace_once(legacy[STATIC], STATIC_MAIN, STATIC_SENTINEL)
        # Lean 4.34 forbids any module importing a non-module. Init and
        # Std.Data.HashMap are already modules in the toolchain; these
        # three files are the entire local prerequisite closure.
        closure = dict(legacy)
        for p in (SLICING, "Progred/Toolpaths.lean", "Progred/CAD.lean"):
            closure[p] = module(legacy[p], p)
        # Lean 4.34 DefEqAttrib.lean: syntactic `:= rfl` demands export
        # of every definition needed by dsimp. Parenthesized `(rfl)` is
        # the documented opt-out: same kernel proof and proposition,
        # no exported definitional equality tag or exposed algorithm.
        cad = "Progred/CAD.lean"
        closure[cad] = replace_once(
            closure[cad],
            "translate f dx dy dz x y z = f (x-dx) (y-dy) (z-dz) := rfl",
            "translate f dx dy dz x y z = f (x-dx) (y-dy) (z-dz) := (rfl)")
        closure[cad] = replace_once(
            closure[cad],
            "[.rapidZ safeZ, .rapidXY p.x p.y] := rfl",
            "[.rapidZ safeZ, .rapidXY p.x p.y] := (rfl)")
        client = dict(closure)
        client[STATIC] = module(legacy[STATIC], STATIC)

        def with_body(state):
            return {**state, SLICING: body(state[SLICING])}

        def with_abi(state):
            return {**state, SLICING: abi(body(state[SLICING]))}

        stages = [
            ("legacy-cold", legacy, OLD),
            ("legacy-no-op", legacy, OLD),
            ("legacy-body", with_body(legacy), NEW),
            ("legacy-abi", with_abi(legacy), PREFIX + NEW),
            ("closure-conversion", closure, OLD),
            ("closure-body", with_body(closure), NEW),
            ("client-conversion", client, OLD),
            ("client-no-op", client, OLD),
            ("client-body", with_body(client), NEW),
            ("client-abi", with_abi(client), PREFIX + NEW),
            ("client-restored", client, OLD),
        ]
        (self.out / "source-anchors.json").write_text(json.dumps({
            "base": {p: digest(data) for p, data in originals.items()},
            "closure": {p: digest(src.encode()) for p, src in closure.items()},
            "client": {p: digest(src.encode()) for p, src in client.items()},
            "stages": {n: {p: digest(src.encode()) for p, src in srcs.items()}
                       for n, srcs, _ in stages},
            "source_commit": run_git("rev-parse", "HEAD"),
            "targets": TARGETS}, indent=2) + "\n")
        self.run("toolchain-lean", ["lean", "--version"])
        self.run("toolchain-lake", ["lake", "--version"])
        try:
            for name, srcs, expected in stages:
                before = self.stage(name, srcs, expected, before)
        finally:
            for p, data in originals.items():
                (self.work / p).write_bytes(data)
        rows = {r["stage"]: r for r in self.rows}
        old, closed, new = (rows[s] for s in ("legacy-body", "closure-body", "client-body"))

        def body_metrics(row):
            return {"modules": row["lean_module_count"],
                    "module_names": row["lean_modules"],
                    "seconds": row["build_seconds"],
                    "public_unchanged": row["public_before"] == row["public_after"],
                    "private_changed": bool(row["private_after"]) and
                                       row["private_before"] != row["private_after"],
                    "static_client_rebuilt": "Spike.SlicingCheck" in row["lean_modules"],
                    "static_client_public_unchanged":
                        row["static_client_public_before"] == row["static_client_public_after"],
                    "static_client_private_unchanged":
                        row["static_client_private_before"] == row["static_client_private_after"],
                    "static_client_private_exists": bool(row["static_client_private_after"])}

        savings = {
            "all_stages_verified": all(r["verified"] for r in self.rows),
            "legacy_body": body_metrics(old),
            "prerequisite_closure_body": body_metrics(closed),
            "converted_client_body": body_metrics(new),
            "legacy_abi_modules": rows["legacy-abi"]["lean_module_count"],
            "converted_client_abi_modules": rows["client-abi"]["lean_module_count"],
            "legacy_abi_seconds": rows["legacy-abi"]["build_seconds"],
            "converted_client_abi_seconds": rows["client-abi"]["build_seconds"],
            "legacy_clients_still_rebuilt":
                sorted(set(new["lean_modules"]) - {"Progred.Slicing", "Spike.SlicingCheck"}),
            "exact_geometry_sha256": self.baseline_bits,
            "dynamic_baseline": rows["legacy-no-op"]["dynamic"],
            "dynamic_candidate": rows["client-no-op"]["dynamic"],
            "dynamic_candidate_after_body": new["dynamic"],
        }
        savings["closure_only_rebuild_reduction_observed"] = (
            closed["lean_module_count"] < old["lean_module_count"])
        savings["client_build_reduction_observed"] = (
            new["lean_module_count"] < closed["lean_module_count"])
        (self.out / "summary.json").write_text(json.dumps(savings, indent=2) + "\n")
        print(json.dumps(savings, indent=2), flush=True)
        # A negative result for whole-app scaling is valid evidence:
        # legacy importers track all artifacts, including private IR.
        # Do require the isolated changed implementation to preserve the
        # public API, and the eligible real client to be genuinely warm.
        for r in (closed, new):
            m = body_metrics(r)
            require(m["public_unchanged"] and m["private_changed"],
                    f"Opaque body artifact invariant not demonstrated: {r['stage']}")
        m = body_metrics(new)
        require(not m["static_client_rebuilt"] and m["static_client_public_unchanged"]
                and m["static_client_private_unchanged"] and m["static_client_private_exists"],
                "Converted static client did not preserve its logical artifact bytes")
        require("Spike.SlicingCheck" in rows["client-abi"]["lean_modules"],
                "Converted direct typed client did not rebuild for ABI change")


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
