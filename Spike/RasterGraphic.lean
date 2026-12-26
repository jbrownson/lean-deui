import Progred.Prelude
import Progred.Display
import Progred.Form

open Progred Deui

def rgba : List Nat := [255,0,0,255, 0,255,0,128]
def rasterExample := Prelude.raster 1 2 12 8 2 1 rgba
def invalidCount := Prelude.raster 1 2 12 8 2 2 rgba
def invalidByte := Prelude.raster 1 2 12 8 2 1 [0,256,0,255,0,0,0,0]

#guard (Graphic.read invalidCount).isNone
#guard (Graphic.read invalidByte).isNone

def checkRaster : Bool :=
  match Graphic.read rasterExample with
  | some g@(.raster _ _ _ _ source _) =>
    let l : Look := { density := ⟨2,1⟩, color := fun _ => 0 }
    match l.graphicShapes g with
    | [.raster start width height img] =>
      source.rgba.toList == rgba.map Nat.toUInt8 &&
      start.x.count == 2 && start.y.count == 4 &&
      width.count == 24 && height.count == 16 &&
      img.columns == 2 && img.rows == 1 && img.rgba.toList == rgba.map Nat.toUInt8
    | _ => false
  | _ => false

#guard checkRaster
#print axioms RasterSource.toRaster_size

/-- The screen projection now shares the exact compact source buffer. -/
theorem source_bytes (r : RasterSource) : r.toRaster.rgba = r.rgba :=
  RasterSource.toRaster_bytes r
#print axioms source_bytes

/-- Literal and compact effect paths must produce equal graphics, not
merely visually similar pixels. Changing one byte invalidates equality. -/
def checkCompact : Bool := Id.run do
  let bytes := (rgba.map Nat.toUInt8).toByteArray
  let some literal := Graphic.read rasterExample | return false
  let some compact := Prelude.compactRaster 1 2 12 8 2 1 bytes | return false
  let some changed := Prelude.compactRaster 1 2 12 8 2 1 (bytes.set! 7 129) | return false
  let some separatelyAllocated := Prelude.compactRaster 1 2 12 8 2 1
      ((rgba.map Nat.toUInt8).toByteArray) | return false
  let sameForm := (Form.drawing 20 20 [literal]).same (Form.drawing 20 20 [compact])
  let differentForm := (Form.drawing 20 20 [compact]).same (Form.drawing 20 20 [changed])
  let look : Look := {density := ⟨2,1⟩, color := fun _ => 0}
  let layer := match Prelude.layerOutput [compact] with
    | .compact [image] => decide (image = compact)
    | _ => false
  return decide (literal = compact) && decide (compact = separatelyAllocated) &&
    decide (compact ≠ changed) && (Prelude.compactRaster 1 2 12 8 2 2 bytes).isNone &&
    sameForm && !differentForm && layer &&
    decide (look.graphicShapes literal = look.graphicShapes compact) &&
    decide (look.graphicShapes compact ≠ look.graphicShapes changed)

#guard checkCompact

/-- A computed reference layer uses the same byte content and coordinates
as the legacy layout value path; both remain ordinary layer results. -/
def compareReferencePreview : Bool :=
  let f := CAD.sphere 3
  match (Prelude.implicitPreview f 8 "Brass" 12).mapM Graphic.read with
  | some shapes => decide (shapes = Prelude.implicitPreviewCompact f 8 "Brass" 12)
  | none => false

#guard compareReferencePreview

-- The current (Choice-enabled) incremental graphics model keeps its
-- exact existing axiom budget despite the compact byte representation.
/-- info: 'Progred.instDecidableEqGraphic' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.instDecidableEqGraphic

/-- info: 'Progred.instDecidableEqLayerResult' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.instDecidableEqLayerResult

/-- info: 'Progred.instDecidableEqProjectionAnswer' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.instDecidableEqProjectionAnswer

/-- info: 'Progred.Form.same_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.Form.same_sound
