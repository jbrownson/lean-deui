import Progred.CamExport
import Lean.Data.Json

/-! Read-only verification of the actual current CNC example from the
editor session, by its authored cell identities and typed Lean evaluation.
Nothing here constructs a second geometry model, writes a file or connects
to a machine. Assertions use the same source fixture as Spike.CADCheck. -/
open Lean Progred
namespace Progred.WasmForwardChecks

private def near (a b : Float) (tol : Float := 0.0001) : Bool :=
  (a-b).abs < tol

private def namedValue (doc : Document) (name : String) : IO Value := do
  let some (_, v) := CamExport.namedCell doc name
    | throw (IO.userError s!"Missing {name}")
  let some x := v.field? Kinds.value | throw (IO.userError s!"Missing value of {name}")
  return x

unsafe def checkCncFixture (rt : Run.Runtime) (doc : Document) : IO Json := do
  let args ← ["size · mm", "chamfer · mm", "control point depth · mm"].mapM (namedValue doc)
  let field ← CamExport.eval rt doc "fidget cube" args Symbolic.Field (mkConst ``Symbolic.Field)
  let f := field.run
  let fieldOK := near (f 0 0 12) 0 && near (f 13.5 13.5 0) 0 &&
    near (f 13.5 13.5 13.5) 0 && f 0 0 0 < 0 && f 0 0 16 > 0
  let answer ← CamExport.eval rt doc "knurling paths" [] CAD.PathAnswer (mkConst ``CAD.PathAnswer)
  let rows ← match answer with
    | .ok rs => pure rs
    | .error e => throw (IO.userError e)
  let points := (rows.head?.map List.length).getD 0
  let uniform := rows.all (·.length == points)
  let result ← CamExport.eval rt doc "machining program" [Value.u64 0]
    CAD.ProgramResult (mkConst ``CAD.ProgramResult)
  let program ← match result with
    | .ok p => pure p
    | .error e => throw (IO.userError e)
  let code := program.gcode
  let lines := code.splitOn "\n"
  let codeOK := program.face == .top &&
    code.startsWith "(PROGRED - SAMPLED CAM" &&
    (code.splitOn "DIAGONAL KNURL").length == 2 &&
    lines.all (fun s => !(s.contains "NaN") && !(s.contains "Inf"))
  return Json.mkObj [("paths", toJson rows.length), ("pointsPerPass", toJson points),
    ("fieldOK", toJson fieldOK), ("uniform", toJson uniform), ("gcodeOK", toJson codeOK),
    ("gcodeLines", toJson lines.length),
    ("verified", toJson (fieldOK && uniform && codeOK && points == 73))]

end Progred.WasmForwardChecks
