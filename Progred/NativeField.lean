import Progred.Prelude
import Progred.ProgressiveRaster

/-! Native geometry is an explicitly effectful renderer, never the field's
logical value. A failure or unavailable backend falls back to the pure Lean
interpreter of the same reified expression. -/
namespace Progred.NativeField
open Progred

@[extern "progred_fidget_render"]
opaque renderNative (graph : @& String) (resolution : UInt32)
    (scale : Float) (rgb : UInt32) : IO ByteArray

/-- The boundary accepts a renderer as an ordinary effect so byte-count,
fallback, and output-parity behavior can be exercised independently of
the optional backend. Production uses the existing native renderer. -/
abbrev Renderer := String → UInt32 → Float → UInt32 → IO ByteArray

private def valid (r : Prelude.AnalyticFieldRequest) : Bool :=
  CAD.finite r.size && decide (r.size > 0) && decide (8 ≤ r.resolution ∧ r.resolution ≤ 1024)

private def invalid : List Graphic :=
  [.label (12*16) (28*16) "Invalid analytic field view" 14 0xde5746]

private def nativeImage (render : Renderer) (r : Prelude.AnalyticFieldRequest) :
    IO (List Graphic) := do
  let graph := Symbolic.exportExpr r.field.expression
  let rgba ← render graph r.resolution.toUInt32 (r.size * 0.8)
    (CAD.packColor (CAD.materialColor r.material)).toUInt32
  let some image := Prelude.compactRaster 0 0 360 360 r.resolution r.resolution rgba
    | throw (IO.userError "Invalid native raster dimensions or byte count")
  return [image]

private def fallbackLabel : Graphic :=
  .label (8*16) (345*16) "Pure Lean fallback" 12 0xd4e6f0

private def fallback (r : Prelude.AnalyticFieldRequest) : List Graphic :=
  Prelude.implicitPreviewCompact r.field.run r.size r.material (min r.resolution 96) ++
    [fallbackLabel]

def fulfillWith (render : Renderer) (r : Prelude.AnalyticFieldRequest) : IO (List Graphic) := do
  if !valid r then return invalid
  try
    nativeImage render r
  catch e =>
    IO.eprintln s!"Native field preview: {e}; using Lean fallback"
    return fallback r

def fulfill (r : Prelude.AnalyticFieldRequest) : IO (List Graphic) :=
  fulfillWith renderNative r

/-- An explicit effect scoped to one actual deferred request. Cancellation
is not a failed drawing and therefore cannot enter a syntax-answer cache. -/
structure Progress where
  generation : Nat
  isCurrent : IO Bool
  publish : Nat → Nat → List Graphic → IO Unit

private def progressiveFallback (r : Prelude.AnalyticFieldRequest) (p : Progress) :
    IO (Option (List Graphic)) := do
  let n := min r.resolution 96
  let some initial := ProgressiveRaster.start p.generation r.field.run r.size r.material n
    | return some (fallback r)
  let mut state := initial
  for _ in [:4] do
    let some done ← ProgressiveRaster.finishStage p.isCurrent state | return none
    if !(← p.isCurrent) then return none
    let some frame := ProgressiveRaster.frame done
      | throw (IO.userError "Invalid progressive sample stage")
    let some image := Prelude.compactRaster 0 0 360 360 n n frame.rgba
      | throw (IO.userError "Invalid progressive raster bytes")
    if !(← p.isCurrent) then return none
    if frame.complete then return some [image,fallbackLabel]
    let notice := s!"Progressive {frame.samples} / {n*n} samples"
    p.publish frame.samples (n*n)
      [image, .rect 0 0 (360*16) (24*16) 0 0x151d2c,
        .label (8*16) (17*16) notice 12 0xd4e6f0, fallbackLabel]
    let some next := done.next | throw (IO.userError "Missing progressive sample stage")
    state := next
  throw (IO.userError "Progressive raster did not finish")

/-- Native Fidget stays the first choice: no speculative low-res Lean image
when the native renderer succeeds. Only the existing pure fallback refines
the exact final Lean pixels, yielding one labelled frame per stage. -/
def fulfillProgressiveWith (render : Renderer) (r : Prelude.AnalyticFieldRequest)
    (p : Progress) : IO (Option (List Graphic)) := do
  if !(← p.isCurrent) then return none
  if !valid r then return some invalid
  try
    let gs ← nativeImage render r
    if ← p.isCurrent then return some gs else return none
  catch e =>
    IO.eprintln s!"Native field preview: {e}; using Lean fallback"
    if !(← p.isCurrent) then return none
    progressiveFallback r p

def fulfillProgressive (r : Prelude.AnalyticFieldRequest) (p : Progress) :
    IO (Option (List Graphic)) :=
  fulfillProgressiveWith renderNative r p

end Progred.NativeField
