#!/usr/bin/env python3
"""Isolated native Lean module-boundary scaling study, no editor migration.

Generate small equivalent legacy/module packages in a temporary directory.
Only the indicated source module changes between warm build stages.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
ESC = re.compile(r"\x1b\[[0-9;]*[A-Za-z]")
BUILT = re.compile(r"\bBuilt\s+(\S+)")
STAGES = [
    ("cold", 1, 0, False, 11),
    ("no-op", 1, 0, False, 11),
    ("body-only", 1, 1, False, 12),
    ("internal-leaf", 3, 1, False, 14),
    ("abi-change", 3, 1, True, 16),
    ("abi-no-op", 3, 1, True, 16),
]
EXPECTED_EDITS = {
    "no-op": [], "body-only": ["Scale/API.lean"],
    "internal-leaf": ["Scale/Internal.lean"],
    "abi-change": ["Scale/API.lean"], "abi-no-op": [],
}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def emit(path, text, edits, root):
    if path.exists() and path.read_text() == text:
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    edits.append(str(path.relative_to(root)))


def header(modular, imports=(), private=()):
    if not modular:
        return "".join("import " + item + "\n" for item in [*imports, *private]) + "\n"
    return ("module\n\n"
            + "".join("public import " + item + "\n" for item in imports)
            + "".join("import " + item + "\n" for item in private)
            + "\npublic section\n\n")


def generate(root, variant, fanout, offset, body, abi):
    modular = variant == "module"
    edits = []
    write = lambda name, source: emit(root / name, source, edits, root)
    write("lean-toolchain", (ROOT / "lean-toolchain").read_text())
    write("lakefile.lean", """import Lake
open Lake DSL
package scale_study
lean_lib Scale
lean_exe scale_probe where
  root := `Main
  supportInterpreter := true
""")
    write("Scale/Internal.lean", header(modular, ["Init"]) + f"""namespace Scale.Internal

def offset : Nat := {offset}

end Scale.Internal
""")
    bonus_field = "\n  bonus : Nat := 2" if abi else ""
    # These edits deliberately alter the observable result while preserving
    # the public lower-bound theorem. The ABI stage adds a defaulted field;
    # consumers' named constructors remain identical source bytes.
    addend = "Internal.offset"
    if body:
        addend += " + 1"
    if abi:
        addend += " + r.bonus"
    addend = f"({addend})"
    write("Scale/API.lean",
          header(modular, ["Init"], ["Scale.Internal"]) + f"""namespace Scale

structure Request where
  n : Nat{bonus_field}

def adjust (r : Request) : Nat := r.n + {addend}

theorem adjustLower (r : Request) : r.n ≤ adjust r :=
  Nat.le_add_right r.n {addend}

def probeValue : Nat := adjust {{ n := 10 }}

end Scale
""")
    branches = [f"{i:02}" for i in range(fanout)]
    imports = [f"Scale.Consumer{i}" for i in branches]
    for i in branches:
        write(f"Scale/Consumer{i}.lean", header(modular, ["Scale.API"]) + f"""namespace Scale

def branch{i} (n : Nat) : Nat := adjust {{ n := n }}

theorem branchLower{i} (n : Nat) : n ≤ branch{i} n :=
  adjustLower {{ n := n }}

end Scale
""")
    # The guards are independent of the runtime result. No theorem is
    # re-proved by evaluating code or hidden behind a sorry.
    guards = "".join(
        f"/-- info: 'Scale.branchLower{i}' does not depend on any axioms -/\n"
        f"#guard_msgs in #print axioms Scale.branchLower{i}\n"
        for i in branches)
    write("Scale/Proofs.lean",
          "".join("import " + item + "\n" for item in imports) + "\n"
          "/-- info: 'Scale.adjustLower' does not depend on any axioms -/\n"
          "#guard_msgs in #print axioms Scale.adjustLower\n" + guards)
    write("Scale.lean", "import Scale.Proofs\n")
    # This is deliberately the same trusted dynamic elaboration/evaluation
    # mechanism as the editor: a new environment, exact import list, typed
    # Lean Meta.evalExpr. Do not disable meta checking if the module case
    # turns out to be incompatible; record that result.
    main = """import Lean
import Scale.Proofs
""" + "".join("import " + item + "\n" for item in imports) + """

open Lean Elab Command Term Meta

def staticValues : List Nat := [VALUES]

unsafe def dynamicValue : IO Nat := do
  enableInitializersExecution
  let some base := (← IO.appPath).parent.bind (·.parent)
    | throw (IO.userError "Missing relative library directory")
  initSearchPath (← findSysroot) [base / "lib" / "lean"]
  let env ← importModules #[{ module := `Init }, { module := `Scale.API }] {} (loadExts := true)
  unless env.contains ``Scale.probeValue do
    throw (IO.userError "Dynamic API import missing")
  if env.contains ``Lean.Meta.isDefEq then
    throw (IO.userError "Unexpected ambient Lean metaprogramming module")
  let ctx : Command.Context := {
    fileName := "<scale-study>", fileMap := FileMap.ofString "",
    snap? := none, cancelTk? := none }
  let action : CommandElabM Nat := liftTermElabM do
    evalExpr Nat (mkConst ``Nat) (mkConst ``Scale.probeValue)
  let st := Command.mkState env {} {}
  match ← (action ctx |>.run st).toBaseIO with
  | .ok (value, after) =>
    if after.messages.toList.any (fun m => m.severity matches .error) then
      throw (IO.userError "Dynamic expression reported errors")
    return value
  | .error e =>
    let msg ← e.toMessageData.format
    throw (IO.userError (msg.pretty UInt32.size))

unsafe def main (args : List String) : IO Unit := do
  let [mode, count] := args | throw (IO.userError "Usage: scale_probe static|dynamic VALUE")
  let some expected := count.toNat? | throw (IO.userError "Invalid numeric expectation")
  if mode == "static" then
    unless staticValues.all (· == expected) && staticValues.length == FANOUT do
      throw (IO.userError s!"Stale static branch values: {staticValues}")
    IO.println s!"{staticValues.length} static branches = {expected}"
  else if mode == "dynamic" then
    let actual ← dynamicValue
    unless actual == expected do
      throw (IO.userError s!"Stale dynamic value: {actual}, expected {expected}")
    IO.println s!"Dynamic value = {actual}"
  else throw (IO.userError "Unknown mode")
"""
    main = main.replace("VALUES", ", ".join(f"Scale.branch{i} 10" for i in branches))
    main = main.replace("FANOUT", str(fanout))
    write("Main.lean", main.lstrip())
    return sorted(edits)


def run(root, out, name, command):
    started = time.monotonic()
    lines = []
    print(f"\n== {root.name}/{name}: {' '.join(command)}", flush=True)
    with (out / f"{name}.log").open("w") as log:
        with subprocess.Popen(command, cwd=root, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True,
                              errors="replace") as process:
            for line in process.stdout:
                log.write(line)
                print(line, end="", flush=True)
                lines.append(line)
            status = process.wait()
    built = BUILT.findall(ESC.sub("", "".join(lines)))
    modules = [x for x in built if re.fullmatch(r"(Scale(\.[\w.]+)?|Main)",
                                               x.rsplit("/", 1)[-1])]
    return {"status": status, "seconds": round(time.monotonic()-started, 3),
            "built": built, "lean_modules": modules,
            "module_count": len(modules),
            "native_objects": [x for x in built if ":c.o" in x],
            "links": [x for x in built if x.endswith(":exe")]}


def oleans(root):
    # Measure exported vs private artifacts separately, without trusting
    # timestamps to imply an interface change.
    lib = root / ".lake/build/lib/lean"
    return {str(p.relative_to(lib)): hashlib.sha256(p.read_bytes()).hexdigest()
            for pat in ["*.olean", "*.olean.private", "*.olean.server"]
            for p in lib.rglob(pat) if p.is_file()}


def changed(before, after):
    return sorted(p for p in set(before) | set(after)
                  if before.get(p) != after.get(p))


def case(root, out, variant, fanout, report, report_path):
    out.mkdir(parents=True, exist_ok=True)
    before = {}
    ok = True
    for stage, offset, body, abi, expected in STAGES:
        edits = generate(root, variant, fanout, offset, body, abi)
        if stage in EXPECTED_EDITS:
            require(edits == EXPECTED_EDITS[stage], f"Unexpected source edits: {edits}")
        row = run(root, out, stage, ["lake", "--no-cache", "build", "scale_probe"])
        row.update(variant=variant, fanout=fanout, stage=stage, source_edits=edits)
        report.append(row)
        report_path.write_text(json.dumps(report, indent=2) + "\n")
        if row["status"]:
            print("Build failed; retaining partial measurements for this variant.", flush=True)
            return False
        after = oleans(root)
        row["changed_oleans"] = changed(before, after)
        row["changed_exported_oleans"] = [x for x in row["changed_oleans"]
                                            if x.endswith(".olean")]
        before = after
        if stage.endswith("no-op"):
            ok = ok and not row["built"] and not row["changed_oleans"]
        if stage == "abi-change":
            ok = ok and "Scale/API.olean" in row["changed_exported_oleans"]
        binary = str(root / ".lake/build/bin/scale_probe")
        for mode in ["static", "dynamic"]:
            check = run(root, out, stage + "-" + mode, [binary, mode, str(expected)])
            row[mode + "_status"] = check["status"]
            row[mode + "_seconds"] = check["seconds"]
            ok = ok and check["status"] == 0
        report_path.write_text(json.dumps(report, indent=2) + "\n")
        print(f"{variant} fanout={fanout} {stage}: {row['module_count']} Lean modules, "
              f"{row['seconds']} s, static/dynamic "
              f"{row['static_status']}/{row['dynamic_status']}", flush=True)
    return ok


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--fanout", nargs="+", type=int, default=[8, 24])
    args = parser.parse_args()
    require(all(1 <= n <= 32 for n in args.fanout), "Fanout is capped at 32")
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    report_path = out / "module-results.json"
    report = []
    ok = True
    with tempfile.TemporaryDirectory(prefix="progred-build-scale-") as scratch:
        scratch = Path(scratch)
        for fanout in args.fanout:
            for variant in ["legacy", "module"]:
                name = f"{variant}-{fanout}"
                root = scratch / name
                root.mkdir()
                try:
                    success = case(root, out / name, variant, fanout, report, report_path)
                    ok = ok and success
                except Exception as error:
                    print(f"{name}: {error}", flush=True)
                    report.append({"variant": variant, "fanout": fanout, "error": str(error)})
                    report_path.write_text(json.dumps(report, indent=2) + "\n")
                    ok = False
    require(ok, "One or more module/cache/proof/runtime checks failed; see all saved logs")


if __name__ == "__main__":
    main()
