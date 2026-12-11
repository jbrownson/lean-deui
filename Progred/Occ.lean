import Deui.Font
import Progred.Gid

/-!
What's drawn that can be chosen: an occurrence (`Occ`) is a place in the
document and what kind of thing is drawn there, so a press or an arrow
key finds its way back to the document. And how text looks: its face,
which the theme gives a color, its size, and its font.
-/

namespace Progred

/-- How text looks: what it's the text of. The theme gives each a color. -/
inductive Face where
  | ink | name | label | string | number | dim | delimiter | result | error
  deriving DecidableEq, Inhabited, Repr

inductive OccKind where
  /-- A value, where it is drawn. -/
  | value
  /-- A place for a value, with none. -/
  | hole
  /-- A place between a list's elements; its path is where a new element
  would go. -/
  | insertion
  /-- The end of a record, where a field is added; its path is the record's. -/
  | fieldEnd
  /-- A field's label; its path is the field's value's. -/
  | label
  /-- A result: computed, not stored. -/
  | computed
  /-- A place to add an entry of the root notebook: before the entry at its
  path, or at the entries' end for their path. -/
  | entryPoint
  deriving DecidableEq, Inhabited, Repr

/-- Something drawn that can be chosen: where it is in the document, and
what kind of thing. -/
structure Occ where
  path : Path
  kind : OccKind
  /-- Whether an evaluation's error is about this value. -/
  failed : Bool := false
  /-- The cell it is: a value that's a cell, or a label. -/
  cell : Option CellId := none
  deriving DecidableEq, Inhabited

/-- The size text is set at, in units. -/
def textSize : UInt32 := 15

/-- The font text is set in: the monospace one, or the one for reading. -/
def fontOf (mono : Bool) : Deui.Font := if mono then .mono else .sans

/-- How wide an empty frame is: one and a half of the text's size, and a
pixel each side for its outline, as the Rust version's is
(`text_frame::empty`). -/
def frameWidth : Nat := 3 * textSize.toNat / 2 + 2

end Progred
