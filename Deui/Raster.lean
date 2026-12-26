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

/-- Logically a byte array is an array/list constructor. Its structural
equality can be decided without any extensionality axiom. At runtime use
Lean's existing exact packed-byte equality primitive; the logical and
native decisions have the very same equality proposition. This preserves
the old structural-equality axiom budget for graphics and forms while
avoiding a list materialization. -/
@[implemented_by ByteArray.decEq]
def rasterByteDecEq (a b : @& ByteArray) : Decidable (a = b) :=
  match a,b with
  | ⟨⟨xs⟩⟩,⟨⟨ys⟩⟩ =>
    match decEq xs ys with
    | isTrue h => isTrue (by cases h; rfl)
    | isFalse h => isFalse (fun e => h (by cases e; rfl))

/-- The runtime implementation is not an approximate or hash equality. -/
theorem rasterByteDecEq_agrees (a b : ByteArray) :
    rasterByteDecEq a b = ByteArray.decEq a b :=
  Subsingleton.elim _ _

section
local instance : DecidableEq ByteArray := rasterByteDecEq

/-- A computed or decoded raster retains a compact immutable byte buffer.
Graph blobs still have their ordinary list representation; decoding a
literal converts once. Screen projection shares the exact same buffer. -/
structure RasterSource where
  private mk ::
  columns : Nat
  rows : Nat
  rgba : ByteArray
  sized : rgba.size = 4 * columns * rows
  bounded : columns ≤ 4096 ∧ rows ≤ 4096
  deriving DecidableEq

end

instance : Inhabited RasterSource where
  default := ⟨0, 0, ByteArray.empty, by decide, by decide⟩

/-- Direct boundary for an ephemeral native or computed raster. -/
def RasterSource.makeBytes? (columns rows : Nat) (rgba : ByteArray) : Option RasterSource :=
  if sized : rgba.size = 4 * columns * rows then
    if bounded : columns ≤ 4096 ∧ rows ≤ 4096 then
      some ⟨columns, rows, rgba, sized, bounded⟩
    else none
  else none

/-- Existing persisted graph literal boundary. Do not allocate a second
representation for an invalid byte count or grid. -/
def RasterSource.make? (columns rows : Nat) (rgba : List UInt8) : Option RasterSource :=
  if rgba.length = 4 * columns * rows && columns ≤ 4096 && rows ≤ 4096 then
    makeBytes? columns rows rgba.toByteArray
  else none

/-- Copy only the small checked metadata; the immutable byte buffer is
shared with the screen's raster. -/
def RasterSource.toRaster (r : RasterSource) : Raster :=
  ⟨r.columns, r.rows, r.rgba, r.sized, r.bounded⟩

theorem RasterSource.toRaster_size (r : RasterSource) :
    r.toRaster.rgba.size = r.rgba.size := rfl

theorem RasterSource.toRaster_bytes (r : RasterSource) :
    r.toRaster.rgba = r.rgba := rfl

theorem RasterSource.makeBytes_preserves (columns rows : Nat) (rgba : ByteArray)
    (r : RasterSource) (h : makeBytes? columns rows rgba = some r) :
    r.rgba = rgba := by
  unfold makeBytes? at h
  split at h
  · split at h
    · cases h; rfl
    · contradiction
  · contradiction

theorem RasterSource.make_preserves (columns rows : Nat) (rgba : List UInt8)
    (r : RasterSource) (h : make? columns rows rgba = some r) :
    r.rgba.data.toList = rgba := by
  unfold make? at h
  split at h
  · rw [makeBytes_preserves _ _ _ _ h]
    exact List.toList_data_toByteArray
  · contradiction

end Deui
