import Progred.Prelude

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

def fulfillWith (render : Renderer) (r : Prelude.AnalyticFieldRequest) : IO (List Graphic) := do
  if !(CAD.finite r.size && r.size > 0) || r.resolution < 8 || r.resolution > 1024 then
    return [.label (12*16) (28*16) "Invalid analytic field view" 14 0xde5746]
  try
    let graph := Symbolic.exportExpr r.field.expression
    let rgba ← render graph r.resolution.toUInt32 (r.size * 0.8)
      (CAD.packColor (CAD.materialColor r.material)).toUInt32
    let some image := Prelude.compactRaster 0 0 360 360 r.resolution r.resolution rgba
      | throw (IO.userError "Invalid native raster dimensions or byte count")
    return [image]
  catch e =>
    IO.eprintln s!"Native field preview: {e}; using Lean fallback"
    let res := min r.resolution 96
    return Prelude.implicitPreviewCompact r.field.run r.size r.material res ++
      [.label (8*16) (345*16) "Pure Lean fallback" 12 0xd4e6f0]

def fulfill (r : Prelude.AnalyticFieldRequest) : IO (List Graphic) :=
  fulfillWith renderNative r

end Progred.NativeField
