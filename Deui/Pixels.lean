import Deui.Font

/-!
Lengths in the display's pixels. A pixel is the least a display shows, so
a whole number of them is exact and nothing lands between two.

What a program states is in units, which a display shows as one pixel or
as several. `Pixels` can't be made from a number: one comes from the
density, which turns a stated length into pixels (`Density.px`), from a
font measuring text, or from the system saying something in pixels. So a
length that was never scaled doesn't compile.
-/

namespace Deui

/-- A length in the display's pixels. -/
structure Pixels where
  private mk ::
  count : Nat
  deriving DecidableEq, Repr, Inhabited

namespace Pixels

/-- Something the system said in pixels: how wide a window is, where the
pointer is. Not for a length a program states: that's `Density.px`. -/
def ofDevice (count : Nat) : Pixels := ⟨count⟩

instance : OfNat Pixels 0 := ⟨⟨0⟩⟩
instance : Add Pixels := ⟨fun a b => ⟨a.count + b.count⟩⟩
/-- What's left, and nothing where there's less than nothing. -/
instance : Sub Pixels := ⟨fun a b => ⟨a.count - b.count⟩⟩
instance : Max Pixels := ⟨fun a b => ⟨max a.count b.count⟩⟩
instance : Min Pixels := ⟨fun a b => ⟨min a.count b.count⟩⟩
instance : LE Pixels := ⟨fun a b => a.count ≤ b.count⟩
instance : LT Pixels := ⟨fun a b => a.count < b.count⟩
instance (a b : Pixels) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.count ≤ b.count))
instance (a b : Pixels) : Decidable (a < b) := inferInstanceAs (Decidable (a.count < b.count))

/-- Half of a length, to the pixel below. -/
def half (a : Pixels) : Pixels := ⟨a.count / 2⟩

@[ext] theorem ext {a b : Pixels} (h : a.count = b.count) : a = b := by
  cases a; cases b; simp_all

@[simp] theorem count_ofDevice (n : Nat) : (ofDevice n).count = n := rfl
@[simp] theorem count_zero : (0 : Pixels).count = 0 := rfl
@[simp] theorem count_add (a b : Pixels) : (a + b).count = a.count + b.count := rfl
@[simp] theorem count_sub (a b : Pixels) : (a - b).count = a.count - b.count := rfl
@[simp] theorem count_max (a b : Pixels) : (max a b).count = max a.count b.count := rfl
@[simp] theorem count_min (a b : Pixels) : (min a b).count = min a.count b.count := rfl
@[simp] theorem count_half (a : Pixels) : a.half.count = a.count / 2 := rfl
theorem le_def (a b : Pixels) : a ≤ b ↔ a.count ≤ b.count := Iff.rfl
theorem lt_def (a b : Pixels) : a < b ↔ a.count < b.count := Iff.rfl

end Pixels

/-- A distance in pixels with a direction: right or down, and left or up
when it's less than nothing. It's made from lengths. -/
structure Offset where
  private mk ::
  count : Int
  deriving DecidableEq, Repr, Inhabited

namespace Offset

instance : Coe Pixels Offset := ⟨fun a => ⟨a.count⟩⟩
instance : OfNat Offset 0 := ⟨⟨0⟩⟩
instance : Add Offset := ⟨fun a b => ⟨a.count + b.count⟩⟩
instance : Sub Offset := ⟨fun a b => ⟨a.count - b.count⟩⟩
instance : Neg Offset := ⟨fun a => ⟨-a.count⟩⟩

@[ext] theorem ext {a b : Offset} (h : a.count = b.count) : a = b := by
  cases a; cases b; simp_all

/-- A place the display's own measure gives, in its pixels: where the
pointer is. -/
def ofDevice (count : Int) : Offset := ⟨count⟩

@[simp] theorem count_ofDevice (n : Int) : (ofDevice n).count = n := rfl
@[simp] theorem count_coe (a : Pixels) : ((a : Offset)).count = a.count := rfl
@[simp] theorem count_zero : (0 : Offset).count = 0 := rfl
@[simp] theorem count_add (a b : Offset) : (a + b).count = a.count + b.count := rfl
@[simp] theorem count_sub (a b : Offset) : (a - b).count = a.count - b.count := rfl
@[simp] theorem count_neg (a : Offset) : (-a).count = -a.count := rfl

end Offset

/-- How many of the display's pixels a unit is: `pixels` to every `per`
units, which is how a system says it (Windows in 96ths, Wayland in
120ths). -/
structure Density where
  pixels : Nat
  per : Nat
  deriving DecidableEq, Repr

/-- A unit is a pixel. -/
instance : Inhabited Density := ⟨⟨1, 1⟩⟩

/-- Whole-number division to the nearest, a half going up. -/
def nearest (n d : Nat) : Nat := (n + d / 2) / d

/-- So many `of`ths of a length, to the nearest pixel. -/
def Pixels.part (a : Pixels) (parts of : Nat) : Pixels := ⟨nearest (a.count * parts) of⟩

/-- A length a program states, in pixels, to the nearest. Every stated
length goes through here, a font's size too. -/
def Density.px (d : Density) (units : Nat) : Pixels := ⟨nearest (units * d.pixels) d.per⟩

/-- Where a unit is a pixel, a length is what was stated. -/
theorem Density.px_one (units : Nat) : (Density.px ⟨1, 1⟩ units).count = units := by
  simp [Density.px, nearest]

@[extern "deui_text_rise"]
private opaque textRise (font : UInt8) (size : UInt32) : UInt32

private def Font.code : Font → UInt8
  | .sans => 0
  | .mono => 1
  | .strong => 2

/-- How far text set in a font goes, at a size in pixels: to the nearest
pixel. A function of what it's given, as `Font.width` is. -/
def Font.advance (f : Font) (size : Pixels) (text : String) : Pixels :=
  ⟨f.width size.count.toUInt32 text⟩

/-- How far a font's text reaches above its baseline at a size, to the
pixel above. -/
def Font.ascent (f : Font) (size : Pixels) : Pixels :=
  ⟨min (textRise f.code size.count.toUInt32).toNat (f.height size.count.toUInt32)⟩

/-- How far a font's text reaches below its baseline at a size: the rest
of its line. -/
def Font.descent (f : Font) (size : Pixels) : Pixels :=
  ⟨f.height size.count.toUInt32 - (f.ascent size).count⟩

/-- A font's line is its ascent and its descent. -/
theorem Font.ascent_descent (f : Font) (size : Pixels) :
    (f.ascent size + f.descent size).count = f.height size.count.toUInt32 := by
  simp [Font.ascent, Font.descent]; omega

/-- Where a caret stands before each character of a text and after the
last, from the text's left, at a size in pixels. -/
def Font.caretsAt (f : Font) (size : Pixels) (text : String) : Array Pixels :=
  (f.carets size.count.toUInt32 text).map (⟨·⟩)

end Deui
