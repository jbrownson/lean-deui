import Progred.CamExport
import Progred.IdealField
import Deui.WebWire

/-! CI-only genuine typed ideal fixture oracle, invoked after visible frame.
No output from this check is used to paint or construct the production worker. -/
namespace Progred.IdealWebChecks
open Lean Progred Deui

private def require (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)
private def unwrap {α : Type} (r : Except String α) : IO α :=
  match r with | .ok a => pure a | .error e => throw (IO.userError e)

unsafe def reference (rt : Run.Runtime) (doc : Document) (includePayload : Bool) : IO Json := do
  let result ← CamExport.eval rt doc "ideal knurled surface preview" [] Prelude.LayerOutput (mkConst ``Prelude.LayerOutput)
  let .idealSweep r := result | throw (IO.userError "Expected actual typed ideal sweep request")
  let stockResult ← CamExport.eval rt doc "machined cube preview" [] Prelude.LayerOutput (mkConst ``Prelude.LayerOutput)
  let .stock stock := stockResult | throw (IO.userError "Original sampled stock request missing")
  let localRows ← unwrap stock.paths
  let rows ← unwrap (IdealField.prepare r)
  let payload := IdealField.payload r rows
  require (payload.version == "SWEEP1" && payload.sizeBits == stock.size.toBits &&
    payload.radiusBits == stock.radius.toBits && payload.material == stock.material &&
    payload.graph == Symbolic.exportExpr stock.field.expression) "Ideal field differs from actual authored stock geometry"
  let mut independent := ByteArray.empty
  for face in CAD.IdealSweep.faces do
    let group ← unwrap (CAD.OrientedPaths.ofIndexed face localRows)
    let all ← unwrap (group.sweeps stock.radius)
    for s in all do
      independent := CAD.IdealSweep.pushBits
        (CAD.IdealSweep.pushPoint (CAD.IdealSweep.pushPoint independent s.centres.start) s.centres.stop)
        s.radius.toBits
  require (payload.sweeps.data == independent.data) "Typed SWEEP1 is not the exact indexed authored rows"
  let job ← IO.mkRef (fun (_ : Unit) => IdealField.renderPrepared r rows)
  let start ← IO.monoMsNow
  let render ← job.get
  let result ← IO.mkRef (render ())
  let stop ← IO.monoMsNow
  let [.raster _ _ _ _ image _] ← result.get | throw (IO.userError "Expected ideal raster reference")
  require (image.columns == r.resolution && image.rows == r.resolution &&
    image.rgba.size == r.resolution*r.resolution*4) "Wrong exact ideal reference resolution"
  let answer ← CamExport.eval rt doc "machining program" [Value.u64 0]
    CAD.ProgramResult (mkConst ``CAD.ProgramResult)
  let program ← unwrap answer
  let samePoint := fun (a b : CAD.Point) =>
    a.x.toBits == b.x.toBits && a.y.toBits == b.y.toBits && a.z.toBits == b.z.toBits
  require (program.finish.length == localRows.length &&
    (program.finish.zip localRows).all (fun (a,b) => a.length == b.length &&
      (a.zip b).all (fun (p,q) => samePoint p q))) "Actual checked finish differs from authored paths"
  return Json.mkObj [("verified",toJson true),("rgba",toJson (WebWire.hexBytes image.rgba)),
    ("gcode",toJson program.gcode),("exactWorldRows",toJson true),("referenceMs",toJson (stop-start)),
    ("resolution",toJson payload.resolution),("sizeBits",toJson (toString payload.sizeBits.toNat)),
    ("radiusBits",toJson (toString payload.radiusBits.toNat)),("material",toJson payload.material),
    ("graph",toJson payload.graph),("colorBits",toJson (payload.colorBits.map fun b => toString b.toNat)),
    ("rowCounts",toJson payload.rowCounts),("byteCount",toJson payload.sweeps.size),
    ("paths",toJson localRows.length),("pointsPerPass",toJson ((localRows.head?.map List.length).getD 0)),
    ("payloadHex",if includePayload && decide (payload.sweeps.size ≤ 1000000) then toJson (WebWire.hexBytes payload.sweeps) else .null)]
end Progred.IdealWebChecks
