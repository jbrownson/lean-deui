import Deui

/-!
A to-do list, as long as it gets, in a window that shows what fits. Click
an item's box to tick it and its x to delete it; Return starts a new item
at the top, typing writes into it, Backspace takes a letter back, and the
wheel scrolls. Its state is the list held scrolled (`Scroll`); its view is
what shows in a window `height` tall (`Scrolled.view.inc`), drawn as rows
on the screen (`Drawing.inc`), each `cached` and joined by `compose`, so its
derivative's law follows from theirs (`viewOk`). Only the rows that show
are in the scene.

It measures in the display's pixels, as every window does: the lengths it
states go through the window's density (`Density.px`). The list is made for
the density and the size the window opened with, and keeps them: a window
resized, or moved to a display of another density, shows the same rows at
the same size.
-/

namespace Examples.Todo

open Deui

structure Item where
  text : String
  done : Bool

/-- An item changes by being replaced; the items change as a list does,
or scroll. Each item's row is 40 units tall. -/
abbrev itemEdits : EditStructure := whole (plain Item)
def rowHeight (d : Density) (_ : Item) : Nat := (d.px 40).count
abbrev itemsEdits (d : Density) : EditStructure := Lists.Scrolled.Scroll.editStructure itemEdits (rowHeight d)

def boxColor : Bool → UInt32
  | true => 0x50C864
  | false => 0x555555

/-- An item's row, as wide as the window: its box and a target over it
(tag 1), its text, and an x with a target over it (tag 2). -/
def rowOf (d : Density) (width : Pixels) (item : Item) : Scene :=
  let size := d.px 18
  let baseline : Offset := d.px 9 + Font.sans.ascent size
  .group ⟨0, 0⟩ [
    .shape (.fill (rectangle 0 0 width (d.px 38)) 0x303136),
    .shape (.fill (rectangle (d.px 10) (d.px 9) (d.px 20) (d.px 20)) (boxColor item.done)),
    .target ⟨d.px 10, d.px 9⟩ (d.px 20) (d.px 20) 1,
    .shape (.text ⟨d.px 42, baseline⟩ .sans size 0xE6E6E6 item.text),
    .shape (.text ⟨(width - d.px 26 : Pixels), baseline⟩ .sans size 0xE06853 "x"),
    .target ⟨(width - d.px 40 : Pixels), 0⟩ (d.px 40) (d.px 38) 2]

/-- What shows of the items in a window so tall, then those rows on the
screen, each keeping its input for its derivative. -/
def view (d : Density) (width height : Pixels) : Cached (runs (itemsEdits d)) (runs sceneEdits) :=
  compose (cached (Lists.Scrolled.view.inc itemEdits (rowHeight d) height.count))
    (cached (Drawing.inc (rowOf d width)))

/-- The view's derivative is correct: each part's is, by its law. -/
theorem viewOk (d : Density) (width height : Pixels) : (view d width height).ok :=
  compose_ok _ _
    (cached_ok _ (Lists.Scrolled.view_inc_ok itemEdits (rowHeight d) height.count))
    (cached_ok _ (Drawing.inc_ok _))

/-! ## Handlers -/

abbrev Items := Lists.Scrolled.Scroll Item
abbrev Edits := List (Lists.Scrolled.Scroll.Edit itemEdits)

variable (d : Density)

/-- The position in the list of the row `k`-th from the top of what shows. -/
def position (z : Items) (k : Nat) : Nat :=
  (Lists.Scrolled.Scroll.normalize (rowHeight d) z).above.length + k

/-- A press on a row's box ticks it, on its x deletes it: the row's place
among what shows is the first step of the path to the target. -/
def press (z : Items) : Hit → Edits
  | ⟨k :: _, 1⟩ =>
    let i := position d z k
    match z.rows[i]? with
    | some it => [.list (.update i (.replace ⟨it.text, !it.done⟩))]
    | .none => []
  | ⟨k :: _, 2⟩ => [.list (.delete (position d z k))]
  | _ => []

/-- The first item, rewritten by `f`. -/
def first (z : Items) (f : String → String) : Edits :=
  match z.rows with
  | it :: _ => [.list (.update 0 (.replace ⟨f it.text, it.done⟩))]
  | [] => []

/-- Return starts a new item at the top; Backspace takes a letter from it. -/
def key (z : Items) : UInt32 → Edits
  | 13 => [.list (.insert 0 ⟨"", false⟩)]
  | 127 => first z fun t => t.dropEnd 1 |>.toString
  | _ => []

/-- Typing writes into the first item. -/
def text (z : Items) (t : String) : Edits := first z (· ++ t)

/-- The wheel scrolls a row's height a notch: toward the top scrolls up. -/
def scroll (_ : Items) (dy : Float) : Edits :=
  [.scroll (-(dy * (d.px 40).count.toFloat).toInt64.toInt)]

/-- The list, for a window of a density and a size. -/
def app (width height : Pixels) : App.App (itemsEdits d) where
  view := view d width height
  respond := App.handlers (press d) key text (scroll d)

def items : Items := ⟨[], [⟨"Buy milk", false⟩, ⟨"Write laws", false⟩], 0⟩

end Examples.Todo
