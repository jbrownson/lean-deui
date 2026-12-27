import Progred.CamExport
import Lean.Data.Json
open Progred Lean
namespace Progred.WasmFidgetChecks
unsafe def inspect (rt : Run.Runtime) (doc : Document) : IO Json := do
  let cube := (CamExport.namedCell doc "fidget cube").isSome
  let name := if cube then "analytic field view" else "analytic preview"
  let req ← CamExport.eval rt doc name [] Prelude.AnalyticFieldRequest
    (mkConst ``Prelude.AnalyticFieldRequest)
  let paths ← if cube then do
    let answer ← CamExport.eval rt doc "knurling paths" [] CAD.PathAnswer (mkConst ``CAD.PathAnswer)
    match answer with
    | .ok rows => pure rows.length
    | .error e => throw (IO.userError e)
  else pure 0
  return Json.mkObj [("verified", toJson (req.resolution == 512 && CAD.finite req.size)),
    ("size",toJson (toString req.size)), ("sizeBits",toJson (toString req.size.toBits.toNat)), ("material",toJson req.material),
    ("paths",toJson paths), ("resolution",toJson req.resolution),
    ("scaleBits",toJson (toString (req.size*0.8).toBits.toNat)),
    ("rgb",toJson (CAD.packColor (CAD.materialColor req.material))),
    ("graph",toJson (Symbolic.exportExpr req.field.expression))]
end Progred.WasmFidgetChecks
