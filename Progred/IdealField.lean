import Progred.IdealTimelineRender
import Progred.IdealSweep

/-! Ideal volumetric finishing is a separate typed drawing request, not
the sampled machining stock or an exported controller program. Native
reference uses the pure specialized tree; browser payload is explicit,
not an overloaded analytic FIELD1 tape. -/
namespace Progred.IdealField
open Progred

structure Payload where
  version : String
  graph : String
  sizeBits : UInt64
  radiusBits : UInt64
  material : String
  resolution : Nat
  colorBits : Array UInt64
  rowCounts : Array Nat
  sweeps : ByteArray

def prepare (r : Prelude.IdealSweepRequest) : Except String CAD.IdealSweep.SweepRows := do
  if !CAD.finite r.size || !(r.size > 0) ||
      r.size > CAD.IdealSweep.coordinateLimit/4 || r.resolution == 0 ||
      r.resolution > 512 then throw "Invalid ideal model bounds or resolution"
  CAD.IdealSweep.prepareRows r.paths r.radius

def payload (r : Prelude.IdealSweepRequest) (rows : CAD.IdealSweep.SweepRows) : Payload :=
  let c := CAD.materialColor r.material
  ⟨"SWEEP1",Symbolic.exportExpr r.field.expression,r.size.toBits,r.radius.toBits,r.material,r.resolution,
   #[c.x.toBits,c.y.toBits,c.z.toBits],rows.rowCounts,rows.pack⟩

def invalid (message : String) : List Graphic :=
  [.label (12*16) (30*16) message 12 0xde5746]

/-- Pure exact native reference, no sampled stock fallback. Build once
before passing the field closure to CAD.render. -/
def renderPrepared (r : Prelude.IdealSweepRequest)
    (rows : CAD.IdealSweep.SweepRows) : List Graphic :=
  let v := rows.build
  Prelude.implicitPreviewCompact (v.field r.field.run) r.size r.material r.resolution

def fulfill (r : Prelude.IdealSweepRequest) : IO (List Graphic) :=
  match prepare r with
  | .error e => pure (invalid e)
  | .ok rows => pure (renderPrepared r rows)

/-- Progressive native path uses the existing exact final-pixel lattice,
not an approximate low-resolution camera. Generation invalidation stops
after the usual bounded ray quantum. Non-divisible resolution retains
the original exact synchronous drawing, with before/after generation check. -/
def fulfillProgressive (r : Prelude.IdealSweepRequest) (p : NativeField.Progress)
    (requestedResolution : Nat := r.resolution) :
    IO (Option (List Graphic)) := do
  if !(← p.isCurrent) then return none
  match prepare r with
  | .error e =>
    if ← p.isCurrent then return some (invalid e) else return none
  | .ok rows =>
    -- High-resolution static sweeps share the exact selected-time numeric
    -- kernel without keeping temporal intervals or a dense historical cache.
    if r.resolution ≥ 256 && !System.Platform.isEmscripten then
      let selected : Prelude.IdealTimelineRequest := ⟨r.field,r.size,r.material,.flat [],r.resolution⟩
      let publish := fun count total bytes => do
        if let some image := Prelude.compactRaster 0 0 360 360 r.resolution r.resolution bytes then
          p.publish count total [image,NativeField.qualityBadge requestedResolution r.resolution (some count)]
      let some result ← IdealTimeline.render {} selected rows none p.isCurrent publish false false | return none
      if let .ok rendered := result then
        if let some image := Prelude.compactRaster 0 0 360 360 r.resolution r.resolution rendered.bytes then
          return some [image,NativeField.qualityBadge requestedResolution r.resolution]
    let v := rows.build
    if !(← p.isCurrent) then return none
    let base := (← NativeExactField.prepare r.field).getD r.field.run
    let f := v.field base
    match ProgressiveRaster.start p.generation f r.size r.material r.resolution with
    | none =>
      let gs := Prelude.implicitPreviewCompact f r.size r.material r.resolution
      if ← p.isCurrent then return some gs else return none
    | some initial =>
      let mut state := initial
      for _ in [:5] do
        let some done ← ProgressiveRaster.finishStage p.isCurrent state | return none
        let some frame := ProgressiveRaster.frame done
          | throw (IO.userError "Invalid ideal progressive frame")
        let some image := Prelude.compactRaster 0 0 360 360 r.resolution r.resolution frame.rgba
          | throw (IO.userError "Invalid ideal progressive raster bytes")
        if !(← p.isCurrent) then return none
        if frame.complete then return some [image,NativeField.qualityBadge requestedResolution r.resolution]
        p.publish frame.samples (r.resolution*r.resolution)
          [image,NativeField.qualityBadge requestedResolution r.resolution (some frame.samples)]
        let some next := done.next | throw (IO.userError "Missing ideal progressive stage")
        state := next
      throw (IO.userError "Ideal progressive raster did not finish")

end Progred.IdealField
