import Deui.Font
import Deui.Raster
import Progred.Gid
import Progred.OrbitAngles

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
  | code | keyword | reference | binding | typeName | operator
  /-- Ordinary named values are editable controls, independent of focus. -/
  | controlNumber | controlText
  /-- Authored document and section headings, independent of any domain. -/
  | title | sectionHeading
  /-- Reading typography is only for projection-supplied text. Editable
  lines retain the ordinary font and caret metrics. -/
  | sourceHeading | sourceHeadingKeyword | sourceHeadingName | sourceNote | sourceProof | sourceMeta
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
  /-- A diagnostic whose path names the value Lean marked in the expression. -/
  | diagnostic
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

/-- Split a character list on `'\n'`, always yielding at least one line. -/
def splitLinesChars : List Char → List (List Char)
  | [] => [[]]
  | c :: rest =>
    if c == '\n' then [] :: splitLinesChars rest
    else
      match splitLinesChars rest with
      | [] => [[c]]
      | line :: more => (c :: line) :: more

/-- Split a string into lines on `'\n'` (always non-empty). -/
def splitLines (s : String) : List String :=
  (splitLinesChars s.toList).map String.ofList

/-- Line index and column offset of character index `i` in `cs`, splitting on `'\n'`. -/
def lineColChars : List Char → Nat → Nat × Nat
  | _, 0 => (0, 0)
  | [], _ => (0, 0)
  | c :: rest, k + 1 =>
    let (r, col) := lineColChars rest k
    if c == '\n' then (r + 1, col)
    else if r == 0 then (0, col + 1) else (r, col)

/-- Line index and column offset of character index `i` in `s`, splitting on `'\n'`. -/
def lineColOf (s : String) (i : Nat) : Nat × Nat :=
  lineColChars s.toList i

/-- Flat character index of `(row, col)` across split lines (clamped to the line). -/
def indexOfLineColLines : List (List Char) → Nat → Nat → Nat
  | [], _, _ => 0
  | [l], _, col => min col l.length
  | l :: _, 0, col => min col l.length
  | l :: r1 :: more, row + 1, col => l.length + 1 + indexOfLineColLines (r1 :: more) row col

/-- Flat character index of `(row, col)` in `s`, splitting on `'\n'`. -/
def indexOfLineCol (s : String) (row col : Nat) : Nat :=
  indexOfLineColLines (splitLinesChars s.toList) row col

/-- Ephemeral identity of a graph-defined closed drawing request. As with
projection answers, repeated occurrences of this request share its view state.
It is never a location to write, and no generated cursor is serialized. -/
structure ViewKey where
  kind : CellId
  expression : Value
  deferred : Bool
  deriving DecidableEq, Inhabited

inductive ViewAction where
  | seek
  | play
  | seekRange (first last revision : Nat)
  | playRange (first last revision : Nat)
  | focusGroup (path : List Nat) (first last revision : Nat)
  deriving DecidableEq, Inhabited

/-- What a linked shape in a 2D drawing points back to: a document cell
(such as a parameter or named definition) or a specific path. -/
inductive LinkTarget where
  | cell (c : CellId)
  | path (p : Path)
  /-- Unbound control data from a pure projection; keys stay in the record. -/
  | fieldChoice (fields : List CellId) (values : List Value)
  /-- Unbound structural append to a list owned by the projected record. -/
  | fieldAppend (fields : List CellId) (item : Value)
  /-- Bound at the drawn occurrence, with its actual stored value. -/
  | choice (path : Path) (expected : Value) (values : List Value)
  | viewControl (key : ViewKey) (action : ViewAction) (total displayed : Nat)
  | orbitControl (key : ViewKey) (displayed : OrbitAngles)
  /-- Optional observed producer, independent of generated geometry or
  execution index. The live document revision must still match. -/
  | producer (source : Location) (revision : Nat)
  deriving DecidableEq, Inhabited

def LinkTarget.viewInteractive : LinkTarget → Bool
  | .viewControl .. | .orbitControl .. | .producer .. => true
  | _ => false

namespace Choice

/-- Cycle a nonempty, distinct finite set with at least two choices. A value
outside the set has no next value; it is never silently replaced. -/
def next (values : List Value) (current : Value) : Option Value :=
  if values.length < 2 || values.eraseDups != values then none else
  match values.dropWhile (· != current) with
  | _ :: next :: _ => some next
  | [_] => values.head?
  | [] => none

end Choice

/-- A 2D vector graphic primitive in 1/16th logical units (`16 = 1.0` logical
unit), measured from the top-left of its drawing canvas. Fixed-point integers
keep smooth diagonal geometry while preserving exact `DecidableEq`. -/
inductive Graphic where
  | line (x1 y1 x2 y2 : Int) (thick : Nat) (color : UInt32) (link : Option LinkTarget := none)
  | circle (cx cy : Int) (r : Nat) (color : UInt32) (stroke : Option (Nat × UInt32) := none)
      (link : Option LinkTarget := none)
  | rect (x y : Int) (w h round : Nat) (color : UInt32) (stroke : Option (Nat × UInt32) := none)
      (link : Option LinkTarget := none)
  | polygon (pts : List (Int × Int)) (color : UInt32) (stroke : Option (Nat × UInt32) := none)
      (link : Option LinkTarget := none)
  | polyline (pts : List (Int × Int)) (thick : Nat) (color : UInt32) (link : Option LinkTarget := none)
  | label (x y : Int) (text : String) (size : Nat) (color : UInt32) (link : Option LinkTarget := none)
  | raster (x y : Int) (w h : Nat) (image : Deui.RasterSource) (link : Option LinkTarget := none)
  deriving DecidableEq, Inhabited

namespace Graphic

def linkOf : Graphic → Option LinkTarget
  | .line _ _ _ _ _ _ l => l
  | .circle _ _ _ _ _ l => l
  | .rect _ _ _ _ _ _ _ l => l
  | .polygon _ _ _ l => l
  | .polyline _ _ _ l => l
  | .label _ _ _ _ _ l => l
  | .raster _ _ _ _ _ l => l

def setLink (t : Option LinkTarget) : Graphic → Graphic
  | .line x1 y1 x2 y2 thick color _ => .line x1 y1 x2 y2 thick color t
  | .circle cx cy r color stroke _ => .circle cx cy r color stroke t
  | .rect x y w h round color stroke _ => .rect x y w h round color stroke t
  | .polygon pts color stroke _ => .polygon pts color stroke t
  | .polyline pts thick color _ => .polyline pts thick color t
  | .label x y text size color _ => .label x y text size color t
  | .raster x y w h image _ => .raster x y w h image t

def withLink (t : LinkTarget) (g : Graphic) : Graphic := g.setLink (some t)

end Graphic

end Progred
