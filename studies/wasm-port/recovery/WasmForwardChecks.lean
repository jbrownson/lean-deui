import Progred.CamExport
import Progred.Outside
import Spike.StockMemoChecks
import Spike.ProgressiveScheduleCheck
import Lean.Data.Json
import Deui.WebWire

/-! Read-only verification of the actual current CNC example from the
editor session, by its authored cell identities and typed Lean evaluation.
Nothing here constructs a second geometry model, writes a file or connects
to a machine. Assertions use the same source fixture as Spike.CADCheck. -/
open Lean Progred Deui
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
  -- The actual indexed drawing request must use the same explicit graph,
  -- setup and face as the unchanged, checked offline reference review.
  let layer ← CamExport.eval rt doc "CAM preview" [] Prelude.LayerOutput
    (mkConst ``Prelude.LayerOutput)
  let request ← match layer with
    | .machining r => pure r
    | _ => throw (IO.userError "Expected typed indexed preview request")
  let requested := Outside.MachiningKey.ofRequest request
  let reference := Outside.MachiningKey.ofRequest ⟨field,program.setup,0⟩
  let sameInputs := decide (requested = reference)
  let originalGraphics := (Prelude.machiningPlanPreview (.ok program.raster)
    program.setup.stockSize program.setup.floor program.face).mapM Graphic.read
  let sampledPreviewOK := match Outside.machiningGraphics request, originalGraphics with
    | .ok xs, some ys => sameInputs && decide (xs = ys)
    | _,_ => false
  let code := program.gcode
  let lines := code.splitOn "\n"
  let codeOK := program.face == .top &&
    code.startsWith "(PROGRED - SAMPLED CAM" &&
    (code.splitOn "DIAGONAL KNURL").length == 2 &&
    lines.all (fun s => !(s.contains "NaN") && !(s.contains "Inf"))
  -- Initial CNC fixture also exercises the very same production stock
  -- memo regression as native. The edited fixture has 30 rows and keeps
  -- the existing lightweight program check, avoiding a repeated study.
  let stockMemoChecked ← if rows.length == 18 then do
    StockMemoChecks.run rt doc
    pure true
  else pure false
  return Json.mkObj [("paths", toJson rows.length), ("pointsPerPass", toJson points),
    ("stockMemoChecked", toJson stockMemoChecked),
    ("fieldOK", toJson fieldOK), ("uniform", toJson uniform), ("gcodeOK", toJson codeOK),
    ("gcodeLines", toJson lines.length), ("sampledPreviewOK", toJson sampledPreviewOK),
    ("verified", toJson (fieldOK && uniform && codeOK && sampledPreviewOK && points == 73 &&
      (rows.length != 18 || stockMemoChecked)))]

/-- Read-only exact reference for the actual current GID; no progressive
path, no machine IO. CI retains only byte-equality evidence, not raw code. -/
unsafe def checkProgressiveReference (rt : Run.Runtime) (m : Model) : IO Json := do
  let order ← ProgressiveScheduleCheck.check m
  let doc := m.doc
  let r ← CamExport.eval rt doc "analytic field view" [] Prelude.AnalyticFieldRequest
    (mkConst ``Prelude.AnalyticFieldRequest)
  let some rgba := Prelude.implicitRGBA r.field.run r.size r.material (min r.resolution 96)
    | throw (IO.userError "Invalid analytic reference")
  let result ← CamExport.eval rt doc "machining program" [Value.u64 0]
    CAD.ProgramResult (mkConst ``CAD.ProgramResult)
  let program ← match result with
    | .ok p => pure p
    | .error e => throw (IO.userError e)
  return Json.mkObj [("rgba",toJson (WebWire.hexBytes rgba)),("gcode",toJson program.gcode),
    ("deferredDisplayOrder",toJson order)]

/-- Independent original stock and checked review from the actual edited
GID. Only the harness calls this after a visible settled frame. It never
supplies the projection's raster or mutates the session's production memo. -/
unsafe def checkStockPreview (rt : Run.Runtime) (doc : Document)
    (memo : Outside.StockBaseMemo) (analyticMemo : NativeField.AnalyticLightMemo) : IO Json := do
  let layer ← CamExport.eval rt doc "machined cube preview" [] Prelude.LayerOutput
    (mkConst ``Prelude.LayerOutput)
  let .stock r := layer | throw (IO.userError "Expected typed actual stock preview")
  let .sixFace resolution := r.view | throw (IO.userError "Expected six-face request")
  let .ok rows := r.paths | throw (IO.userError "Expected checked authored rows")
  let task ← IO.mkRef (fun (_ : Unit) =>
    let stock := CAD.symmetricStock r.field.run r.size r.radius rows 64
    Prelude.implicitRGBA stock.field r.size r.material resolution)
  let start ← IO.monoMsNow
  let action ← task.get
  let result ← IO.mkRef (action ())
  let stop ← IO.monoMsNow
  let some rgba ← result.get | throw (IO.userError "Invalid original stock raster")
  -- Independent original analytic ray trace, evaluated only AFTER all
  -- production render timings. Never supply this result to the editor.
  let analytic ← CamExport.eval rt doc "analytic field view" [] Prelude.AnalyticFieldRequest
    (mkConst ``Prelude.AnalyticFieldRequest)
  let analyticResolution := min analytic.resolution 96
  let action ← IO.mkRef (fun (_ : Unit) =>
    Prelude.implicitRGBA analytic.field.run analytic.size analytic.material analyticResolution)
  let analyticStart ← IO.monoMsNow
  let run ← action.get
  let analyticResult ← IO.mkRef (run ())
  let analyticStop ← IO.monoMsNow
  let some analyticRGBA ← analyticResult.get | throw (IO.userError "Invalid original analytic raster")
  let analyticKey := NativeField.AnalyticLightKey.of analytic
  let analyticKeyRetained := analyticMemo.entries.any (fun e => decide (e.1 = analyticKey))
  let planned ← CamExport.eval rt doc "machining program" [Value.u64 0]
    CAD.ProgramResult (mkConst ``CAD.ProgramResult)
  let program ← match planned with
    | .ok p => pure p
    | .error e => throw (IO.userError e)
  let pointEq := fun (a b : CAD.Point) =>
    a.x.toBits == b.x.toBits && a.y.toBits == b.y.toBits && a.z.toBits == b.z.toBits
  let sameRows := program.finish.length == rows.length &&
    (program.finish.zip rows).all (fun (a,b) =>
      a.length == b.length && (a.zip b).all (fun (p,q) => pointEq p q))
  let candidate ← match CAD.planFromGrid
      (Symbolic.sampleGridFrozen r.field program.setup program.face) program.setup with
    | .ok p => pure p
    | .error e => throw (IO.userError e)
  let parity ← match CAD.sampledPlanGcodeParity program candidate with
    | .ok ok => pure ok
    | .error e => throw (IO.userError e)
  return Json.mkObj [("resolution",toJson resolution),("rgba",toJson (WebWire.hexBytes rgba)),
    ("paths",toJson rows.length),("pointsPerPass",toJson ((rows.head?.map List.length).getD 0)),
    ("sizeBits",toJson (toString r.size.toBits.toNat)),("material",toJson r.material),
    ("referenceMs",toJson (stop-start)),("baseHits",toJson memo.hits),("baseMisses",toJson memo.misses),
    ("lightHits",toJson memo.lightHits),("lightMisses",toJson memo.lightMisses),
    ("lightEntries",toJson memo.lightEntries.length),("gcode",toJson program.gcode),
    ("analyticResolution",toJson analyticResolution),("analyticRgba",toJson (WebWire.hexBytes analyticRGBA)),
    ("analyticReferenceMs",toJson (analyticStop-analyticStart)),
    ("analyticHits",toJson analyticMemo.hits),("analyticMisses",toJson analyticMemo.misses),
    ("analyticEntries",toJson analyticMemo.entries.length),("analyticKeyRetained",toJson analyticKeyRetained),
    ("verified",toJson (sameRows && parity && rgba.size == resolution*resolution*4 &&
      analyticRGBA.size == analyticResolution*analyticResolution*4 &&
      memo.lightEntries.length ≤ 2 && analyticMemo.entries.length ≤ 2))]

end Progred.WasmForwardChecks
