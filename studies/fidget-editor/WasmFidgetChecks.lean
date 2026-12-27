import Progred.CamExport
import Lean.Data.Json
import Deui.WebWire
open Progred Lean Deui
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
/-- Slow independent reference for the actual current typed analytic request.
Only the browser test calls this after the normal frame has settled. Works
for the supported cube and unsupported ornamental cosine field. -/
unsafe def reference (rt : Run.Runtime) (doc : Document) : IO Json := do
  let cube := (CamExport.namedCell doc "fidget cube").isSome
  let name := if cube then "analytic field view" else "analytic preview"
  let req ← CamExport.eval rt doc name [] Prelude.AnalyticFieldRequest
    (mkConst ``Prelude.AnalyticFieldRequest)
  let n := min req.resolution 96
  let some rgba := Prelude.implicitRGBA req.field.run req.size req.material n
    | throw (IO.userError "Invalid exact analytic reference")
  return Json.mkObj [("resolution",toJson n),("rgba",toJson (WebWire.hexBytes rgba))]
end Progred.WasmFidgetChecks
