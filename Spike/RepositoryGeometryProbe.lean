import Progred.OrbitCamera
import Progred.Toolpaths

open Progred

/-- Linked native probe of two actual implementation modules, independent
of the graph reader and the editor UI. No machine output or motion. -/
def main (args : List String) : IO Unit := do
  let (orbit,paths) ← match args with
    | ["original"] => pure (true,false)
    | ["orbit"] => pure (false,false)
    | ["both"] => pure (false,true)
    | _ => throw (IO.userError "Expected original, orbit or both")
  let x := (OrbitCamera.of ⟨360,0⟩).right.x
  let near := CAD.unitDirection ⟨1.000000001,0,0⟩
  unless decide (x > 0) == orbit && near == paths do
    throw (IO.userError s!"Wrong linked geometry: x={x}, near={near}")
  IO.println s!"Actual linked geometry: orbit right.x={x}, near-unit={near}"
