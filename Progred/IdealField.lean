import Progred.NativeField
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
      r.resolution > 160 then throw "Invalid ideal model bounds or resolution"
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
def fulfillProgressive (r : Prelude.IdealSweepRequest) (p : NativeField.Progress) :
    IO (Option (List Graphic)) := do
  if !(← p.isCurrent) then return none
  match prepare r with
  | .error e =>
    if ← p.isCurrent then return some (invalid e) else return none
  | .ok rows =>
    let v := rows.build
    if !(← p.isCurrent) then return none
    let f := v.field r.field.run
    match ProgressiveRaster.start p.generation f r.size r.material r.resolution with
    | none =>
      let gs := Prelude.implicitPreviewCompact f r.size r.material r.resolution
      if ← p.isCurrent then return some gs else return none
    | some initial =>
      let mut state := initial
      for _ in [:4] do
        let some done ← ProgressiveRaster.finishStage p.isCurrent state | return none
        let some frame := ProgressiveRaster.frame done
          | throw (IO.userError "Invalid ideal progressive frame")
        let some image := Prelude.compactRaster 0 0 360 360 r.resolution r.resolution frame.rgba
          | throw (IO.userError "Invalid ideal progressive raster bytes")
        if !(← p.isCurrent) then return none
        if frame.complete then return some [image]
        let notice := s!"Ideal sweep · {frame.samples} / {r.resolution*r.resolution} samples"
        p.publish frame.samples (r.resolution*r.resolution)
          [image,.rect 0 0 (360*16) (24*16) 0 0x151d2c,
           .label (8*16) (17*16) notice 12 0xd4e6f0]
        let some next := done.next | throw (IO.userError "Missing ideal progressive stage")
        state := next
      throw (IO.userError "Ideal progressive raster did not finish")

end Progred.IdealField
