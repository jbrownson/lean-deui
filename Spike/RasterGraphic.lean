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
      source.rgba == rgba.map Nat.toUInt8 &&
      start.x.count == 2 && start.y.count == 4 &&
      width.count == 24 && height.count == 16 &&
      img.columns == 2 && img.rows == 1 && img.rgba.toList == rgba.map Nat.toUInt8
    | _ => false
  | _ => false

#guard checkRaster
#print axioms RasterSource.toRaster_size

/-- Conversion preserves the byte sequence, not just the extent. -/
theorem source_bytes (r : RasterSource) : r.toRaster.rgba.data.toList = r.rgba :=
  List.toList_data_toByteArray
#print axioms source_bytes
