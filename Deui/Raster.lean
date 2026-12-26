/-! Raster data has its own sample grid, independent of its device extent.
Rows run top to bottom, pixels left to right, four straight (not
premultiplied) bytes per pixel in red, green, blue, alpha order. An empty
raster draws nothing. A bounded source grid and exact byte count are part
of its type; consumers need not infer dimensions from the payload. -/
namespace Deui

structure Raster where
  private mk ::
  columns : Nat
  rows : Nat
  rgba : ByteArray
  sized : rgba.size = 4 * columns * rows
  bounded : columns ≤ 4096 ∧ rows ≤ 4096
  deriving DecidableEq

instance : Repr Raster where
  reprPrec r _ := s!"Raster {r.columns}×{r.rows} ({r.rgba.size} RGBA bytes)"

instance : Inhabited Raster where
  default := ⟨0, 0, ByteArray.empty, by decide, by decide⟩

def Raster.make? (columns rows : Nat) (rgba : ByteArray) : Option Raster :=
  if sized : rgba.size = 4 * columns * rows then
    if bounded : columns ≤ 4096 ∧ rows ≤ 4096 then
      some ⟨columns, rows, rgba, sized, bounded⟩
    else none
  else none

/-- Every raster contains exactly four bytes for each source pixel. -/
theorem Raster.byte_count (r : Raster) : r.rgba.size = 4 * r.columns * r.rows :=
  r.sized

/-- Source grids fit in the bounded allocation shared by renderers. -/
theorem Raster.grid_bounded (r : Raster) : r.columns ≤ 4096 ∧ r.rows ≤ 4096 :=
  r.bounded

/-- A list-backed raster source is suitable for graph values (whose raw
blobs are lists). Its structural equality requires no array extensionality;
conversion to the compact screen buffer keeps the same dimensions. -/
structure RasterSource where
  private mk ::
  columns : Nat
  rows : Nat
  rgba : List UInt8
  sized : rgba.length = 4 * columns * rows
  bounded : columns ≤ 4096 ∧ rows ≤ 4096
  deriving DecidableEq

instance : Inhabited RasterSource where
  default := ⟨0, 0, [], by decide, by decide⟩

def RasterSource.make? (columns rows : Nat) (rgba : List UInt8) : Option RasterSource :=
  if sized : rgba.length = 4 * columns * rows then
    if bounded : columns ≤ 4096 ∧ rows ≤ 4096 then
      some ⟨columns, rows, rgba, sized, bounded⟩
    else none
  else none

def RasterSource.toRaster (r : RasterSource) : Raster :=
  ⟨r.columns, r.rows, r.rgba.toByteArray, by rw [List.size_toByteArray]; exact r.sized, r.bounded⟩

/-- The screen buffer contains one byte for every byte in the graph source. -/
theorem RasterSource.toRaster_size (r : RasterSource) :
    r.toRaster.rgba.size = r.rgba.length := by
  exact List.size_toByteArray

end Deui
