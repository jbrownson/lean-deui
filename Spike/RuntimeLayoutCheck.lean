import Progred.NativeSourceWorkspace
import Progred.NativeCheck
import Progred.NativeEquationSwap

/-! Headless runtime-layout regression, using the exact native startup
loader and self-spawn worker functions used by Main. No SDL video or
renderer calls. The shell harness relocates this real executable. -/
open Progred Lean

private def check (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private unsafe def normalRuntime : IO Unit := do
  let rt ← Run.Runtime.load
  check (rt.prelude && rt.env.contains ``Progred.CAD.sphere)
    "Required domain prelude not loaded"
  let .ok value ← rt.typed Nat (mkConst ``Nat) #[] (Syntax.mkNumLit "42")
    | throw (IO.userError "Dynamic evaluation failed in relocated environment")
  check (value == 42) "Relocated evaluation returned wrong value"
  IO.println "Required runtime and exact dynamic evaluation verified"

unsafe def main (args : List String) : IO Unit := do
  if let ["--trusted-source-worker", absolute, label, output] := args then
    NativeSourceWorkspace.worker absolute label output
  else if let ["--trusted-check-worker", input, output] := args then
    NativeCheck.worker input output
  else if let ["--trusted-equation-swap-worker", input, output, owner, left, right, revision] := args then
    NativeEquationSwap.worker input output owner left right revision
  else if args == ["--core-only"] then
    let rt ← Run.Runtime.loadCore
    check (!rt.prelude && !rt.env.contains ``Progred.CAD.sphere) "Core-only experiment loaded the domain prelude"
    IO.println "Explicit core-only experiment verified"
  else if let ["--self-spawn", source, folder] := args then
    normalRuntime
    let doc ← NativeSourceWorkspace.importModule ⟨source⟩ ⟨folder⟩ "Relocated.lean"
    check (LeanData.isAuthoritative doc) "Relocated source worker returned only a reading snapshot"
    let .ok bytes := LeanData.exportBytes doc
      | throw (IO.userError "Relocated authoritative source export failed")
    check (bytes == (← IO.FS.readBinFile source).data.toList) "Relocated source bytes changed"
    let report ← NativeCheck.checkCurrent doc
    unless report.checked && report.errors == 0 do
      throw (IO.userError s!"Relocated check worker rejected the graph: {report.diagnostics.map (·.message)}")
    IO.println "Relocated native source and direct check workers verified exact ordinary Lean bytes"
  else if args.isEmpty then normalRuntime
  else throw (IO.userError "Unknown runtime-layout test arguments")
