import Progred.CamExport
import Progred.Slicing

/-! Disposable real-GID probe. The module pilot copies this into Spike and
builds it with supportInterpreter, just like SlicingGraphCheck. -/
open Progred Lean

def withGrid (doc : Document) (n : UInt64) : IO Document := do
  let some (id,v) := CamExport.namedCell doc "grid intervals"
    | throw (IO.userError "Missing grid interval control")
  let .record fields := v | throw (IO.userError "Control is not a wrapper")
  let new := Value.ofKind Kinds.valueWrapper
    ((fields.toList.filter fun (k,_) => k != Kinds.isa && k != Kinds.value) ++
      [(Kinds.value, Value.u64 n)])
  return {doc with cells := doc.cells.insert id new}

/-- Exact Float bits, no formatting or rounding assumptions. Emit this
outside the timed eval. Row and point order are part of the path value. -/
def rowBits (row : CAD.Row) : String :=
  String.intercalate ";" (row.map fun p =>
    String.intercalate "," [toString p.x.toBits, toString p.y.toBits, toString p.z.toBits])

unsafe def main (args : List String) : IO Unit := do
  let [expected] := args | throw (IO.userError "Usage: slicing_module_pilot EXPECTED_ERROR")
  let loadStart ← IO.monoNanosNow
  let rt ← Run.Runtime.load
  let loadEnd ← IO.monoNanosNow
  unless rt.prelude do throw (IO.userError "Missing actual runtime prelude")
  IO.println s!"PILOT_LOAD_NS {loadEnd-loadStart}"
  let doc ← CamExport.readDoc "examples/programmable-slice.gid"
  let invalid ← withGrid doc 0
  let actual ← CamExport.eval rt invalid "plane for layer" [Value.u64 2]
    Additive.SliceResult (mkConst ``Additive.SliceResult)
  match actual with
  | .error message =>
    unless message == expected do
      throw (IO.userError s!"Stale dynamic diagnostic: expected {expected}, got {message}")
    IO.println s!"PILOT_DIAGNOSTIC {message}"
  | .ok _ => throw (IO.userError "Invalid grid unexpectedly produced a slice")
  -- The actual authored valid graph includes contour and rotated hatch
  -- generation, not just the invalid fast path. Three alternating pairs.
  for iteration in [:3] do
    for layer in [:2] do
      let t0 ← IO.monoNanosNow
      let answer ← CamExport.eval rt doc "paths for layer" [Value.u64 layer.toUInt64]
        CAD.PathAnswer (mkConst ``CAD.PathAnswer)
      let t1 ← IO.monoNanosNow
      let rows ← match answer with
        | .ok rows => pure rows
        | .error e => throw (IO.userError e)
      unless !rows.isEmpty && rows.all (fun row => !row.isEmpty) do
        throw (IO.userError "Invalid authored path value")
      IO.println s!"PILOT_EVAL_NS {iteration} {layer} {t1-t0}"
      IO.println s!"PILOT_GEOMETRY {iteration} {layer} count {rows.length}"
      for row in rows do
        IO.println s!"PILOT_GEOMETRY {iteration} {layer} row {rowBits row}"
