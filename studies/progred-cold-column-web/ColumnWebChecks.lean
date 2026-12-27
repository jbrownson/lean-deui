import Progred.Outside
import Progred.CamExport
import Progred.BrowserColumns
import Lean.Data.Json

/-! Raw CI-only oracle. All reference computation runs after actual editor
settlement; nothing here supplies a rendered layer or writes its memo. -/
namespace Progred.ColumnWebChecks
open Progred Lean

private def ok {α : Type} : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError e)

private def pointBits (p : CAD.Point) : UInt64 × UInt64 × UInt64 :=
  (p.x.toBits,p.y.toBits,p.z.toBits)
private def entryBits (p : CAD.RayEntry) :=
  (pointBits p.insidePoint,p.outsidePoint.map pointBits)
private def sameGrid (a b : CAD.HeightGrid) : Bool :=
  a.extent.toBits == b.extent.toBits && a.spacing.toBits == b.spacing.toBits &&
    a.intervals == b.intervals &&
    a.heights.map (Option.map Float.toBits) == b.heights.map (Option.map Float.toBits)
private def samePlan (a b : CAD.Plan) : Bool :=
  a.safeZ.toBits == b.safeZ.toBits && a.stockTop.toBits == b.stockTop.toBits &&
    a.spacing.toBits == b.spacing.toBits && a.levels == b.levels &&
    a.rows.map (List.map pointBits) == b.rows.map (List.map pointBits)

private def auditFields (r : Prelude.MachiningPreviewRequest) (q : ColumnBatch.Request)
    (face : CAD.Face) (original : CAD.HeightGrid) (plan : CAD.Plan) (review : CAD.ReviewProgram)
    (verifyAudit : Bool) : IO (List (String × Json)) := do
  let base := fun (state : String) (exact : Bool) =>
    [("auditState",toJson state),("auditExact",toJson exact)]
  let some a ← BrowserColumns.audit | return base "absent" false
  let matching := a.request.exact q
  let ticket := [("auditSession",toJson (toString a.ticket.session)),
    ("auditGeneration",toJson (toString a.ticket.generation)),("auditSerial",toJson (toString a.ticket.serial)),
    ("exactAuditOrigins",toJson matching),("auditBytes",toJson a.brackets.size)]
  if !matching then return base "other-request" false ++ ticket
  if !verifyAudit then return base "skipped" false ++ ticket
  let decoded := ColumnBatch.decode q a.brackets
  if let .error e := decoded then
    return base "invalid" false ++ ticket ++ [("auditReason",toJson e)]
  let rays ← ok decoded
  let mut rawBitsOK := true
  for i in [:rays.size] do
    let expected ← ok (CAD.traceChecked (face.field r.field.run) (ColumnBatch.pointAt q i)
        ColumnBatch.direction (ColumnBatch.extent q) q.steps)
    if rays[i]!.map entryBits != expected.map entryBits then rawBitsOK := false
  let checked := ColumnBatch.checkedGrid r q a.brackets
  if let .error e := checked then
    return base "invalid" false ++ ticket ++ [("auditReason",toJson e)]
  let got ← ok checked
  let planned := CAD.planFromGrid (.ok got) r.setup
  if let .error e := planned then
    return base "invalid" false ++ ticket ++ [("auditReason",toJson e)]
  let p ← ok planned
  let gridOK := sameGrid original got
  let planOK := samePlan plan p
  let gcodeOK ← ok (CAD.sampledPlanGcodeParity review p)
  return base "valid" (rawBitsOK && gridOK && planOK && gcodeOK) ++ ticket ++
    [("auditRayBits",toJson rawBitsOK),("auditGridBits",toJson gridOK),
      ("auditPlanBits",toJson planOK),("auditGcode",toJson gcodeOK)]

/-- Compare the actual resolved layer that Boxed draws and its actual
session memo to independent original CAD.sampleGrid/planFromGrid.
After a matching accepted audit, also verify its full raw bracket bits
and typed review. A malformed accepted worker record can correctly
fall back to the pure layer; caller asserts auditState separately. -/
unsafe def reference (rt : Run.Runtime) (m : Model) (memo : Outside.MachiningMemo)
    (verifyAudit : Bool := true) : IO Json := do
  let start ← IO.monoMsNow
  let layer ← CamExport.eval rt m.doc "CAM preview" [] Prelude.LayerOutput (mkConst ``Prelude.LayerOutput)
  let .machining r := layer | throw (IO.userError "Expected actual typed CAM preview")
  let some face := CAD.Face.ofNat? r.faceNumber | throw (IO.userError "Invalid indexed face")
  let q ← ok (ColumnBatch.camRequest r)
  let grid ← ok (CAD.sampleGrid (face.field r.field.run) r.setup)
  let plan ← ok (CAD.planFromGrid (.ok grid) r.setup)
  let reviewed ← CamExport.eval rt m.doc "machining program" [Value.u64 r.faceNumber.toUInt64]
    CAD.ProgramResult (mkConst ``CAD.ProgramResult)
  let review ← ok reviewed
  let reviewOK := samePlan plan review.raster
  let gcodeOK ← ok (CAD.sampledPlanGcodeParity review plan)
  let some referenceGraphics := (Prelude.machiningPlanPreview (.ok plan)
      r.setup.stockSize r.setup.floor face).mapM Graphic.read
    | throw (IO.userError "Malformed original CAM graphic list")
  let some (cell,_) := CamExport.namedCell m.doc "CAM preview" | throw (IO.userError "Missing preview cell")
  let actualLayers := m.layouts.val.filterMap fun
    | .layer _ job (.ready gs) =>
      if job.expression.field? Kinds.function == some (.cell cell) then some gs else none
    | _ => none
  let actualLayerOK := match actualLayers with
    | [gs] => decide (gs = referenceGraphics)
    | _ => false
  let key := Outside.MachiningKey.ofRequest r
  let memoOK := match memo.entries.find? (fun e => decide (e.1 = key)) with
    | some (_,gs) => decide (gs = referenceGraphics)
    | none => false
  let labels := referenceGraphics.filterMap fun
    | .label _ _ text _ _ _ => some text
    | _ => none
  let polylines := referenceGraphics.filterMap fun
    | .polyline pts _ _ _ => some (Json.arr ((pts.map fun (x,y) => Json.arr #[toJson x,toJson y]).toArray))
    | _ => none
  let audit ← auditFields r q face grid plan review verifyAudit
  return Json.mkObj ([("verified",toJson (actualLayerOK && memoOK && reviewOK && gcodeOK)),
    ("actualResolvedLayerExact",toJson actualLayerOK),("memoGraphicsExact",toJson memoOK),
    ("typedPlanExact",toJson reviewOK),("typedGcodeExact",toJson gcodeOK),
    ("memoHits",toJson memo.hits),("memoMisses",toJson memo.misses),("memoEntries",toJson memo.entries.length),
    ("graph",toJson q.graph),("face",toJson q.face),("steps",toJson q.steps),("count",toJson q.count),
    ("extentBits",toJson (toString q.extentBits.toNat)),("originBytes",toJson q.origins.size),
    ("rows",toJson plan.rows.length),("levels",toJson plan.levels),("labels",toJson labels),
    ("referencePolylines",Json.arr polylines.toArray),("gcode",toJson review.gcode),
    ("referenceMs",toJson ((← IO.monoMsNow)-start))] ++ audit)

end Progred.ColumnWebChecks
