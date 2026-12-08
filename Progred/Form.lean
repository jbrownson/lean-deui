import Progred.Layout
import Deui.Box

/-!
A value's own drawing, with places for what's inside it: what a form of
the projection gives for one value, before anything has a size. It says
what's side by side and what's one under another, which of two ways it
may go, what's between delimiters, and what's an occurrence; `Form.box`
makes boxes of it, given its kids' boxes.

It's plain data: two can be compared, which two boxes can't, a leaf of a
box being a function.
-/

namespace Progred

open Deui Deui.Boxes

inductive Form where
  | text (text : String) (face : Face) (mono : Bool := false)
  /-- What's being typed, drawn in the document's place. A `query` is no
  narrower than an empty frame, so a hole pressed to type in keeps its
  line where it was. -/
  | typing (text : String) (face : Face) (query : Bool)
  /-- An empty frame: where a value goes, and none is. -/
  | frame
  /-- Nothing, but a place: an insertion point. -/
  | point
  /-- Nothing, `width` wide. -/
  | space (width : Nat)
  | row (parts : List Form)
  /-- One under another, `gap` between; its baseline is its first's. -/
  | col (parts : List Form) (gap : Nat := 0)
  | indent (form : Form)
  /-- `flat` where it fits, else `stacked`. -/
  | alt (flat stacked : Form)
  /-- Between a delimiter's two sides, each as tall as what's between. -/
  | around (delim : Delim) (form : Form)
  /-- An occurrence: all of it is `occ`'s, but what's a deeper one's. -/
  | marked (occ : Occ) (form : Form)
  /-- The kid at a position. -/
  | slot (i : Nat)
  deriving Inhabited

namespace Form

/-- Parts with a separator between them. -/
def sep (separator : Form) : List Form → List Form
  | [] => []
  | [d] => [d]
  | d :: rest => d :: separator :: sep separator rest

mutual
/-- Whether a form draws something of its own: something that isn't a
kid's, or a deeper occurrence's. An occurrence that does is where the
arrow keys stop for it. -/
def own : Form → Bool
  | .text .. | .typing .. | .frame | .point | .around .. => true
  | .space _ => false
  | .row parts | .col parts _ => owns parts
  | .indent form => form.own
  | .alt flat stacked => flat.own || stacked.own
  | .marked .. | .slot _ => false

def owns : List Form → Bool
  | [] => false
  | f :: fs => f.own || owns fs
end

end Form

/-- What a box of the editor's is marked with: the occurrence it draws,
and whether the arrow keys stop at it. -/
structure Mark where
  occ : Occ
  stop : Bool
  deriving DecidableEq, Inhabited

/-- What the editor's forms are drawn with: the window's density, which
every length here is scaled by, and each face's color. -/
structure Look where
  density : Density
  color : Face → UInt32

namespace Look

def size (l : Look) : Pixels := l.density.px textSize.toNat
def delimiterSize (l : Look) : Pixels := l.density.px 14
def inset (l : Look) : Pixels := l.density.px 20
def frameWidth (l : Look) : Pixels := l.density.px Progred.frameWidth

/-- A leaf as tall as a line of text, `width` wide. -/
def line (l : Look) (width : Pixels) (draw : Extent → List Shape) : Box Mark :=
  .leaf ⟨width, Font.sans.ascent l.size, Font.sans.descent l.size⟩ draw

/-- One side of a delimiter: it asks for what one beside a line of text
takes, and is drawn as tall as the room it's given, which in a row is the
row's. A closing one has a little room before it, and an opening one
after. -/
def side (l : Look) (delim : Delim) (closing : Bool) : Box Mark :=
  let size := l.delimiterSize
  let gap := l.density.px 2
  .leaf ⟨delim.advance size + gap, Delim.ascent size, Delim.descent size⟩ fun given =>
    [.delimiter ⟨if closing then gap else 0, 0⟩ delim closing size given.ascent given.descent (l.color .delimiter)]

end Look

mutual
/-- A form's boxes, its kids' in their places. -/
def Form.box (l : Look) (kids : Array (Box Mark)) : Form → Box Mark
  | .text s face mono => .text (fontOf mono) l.size (l.color face) s
  | .typing s face query =>
    let wide := Font.sans.advance l.size s
    l.line (if query then max wide l.frameWidth else wide) fun _ => [.text ⟨0, 0⟩ .sans l.size (l.color face) s]
  | .frame =>
    l.line l.frameWidth fun given =>
      [Deui.frame 0 (-(given.ascent : Offset)) given.width given.height (l.density.px 3) (l.density.px 1)
        (l.color .delimiter)]
  | .point => l.line 0 fun _ => []
  | .row parts => .row .baseline 0 (Form.boxes l kids parts)
  | .space width => l.line (l.density.px width) fun _ => []
  | .col [] _ => l.line 0 fun _ => []
  | .col (first :: rest) gap => .column (l.density.px gap) [] (first.box l kids) (Form.boxes l kids rest)
  | .indent form => .pad l.inset 0 0 0 (form.box l kids)
  | .alt flat stacked => .either [flat.box l kids] (stacked.box l kids)
  | .around delim form => .row .baseline 0 [l.side delim false, form.box l kids, l.side delim true]
  | .marked occ form => .marked ⟨occ, form.own⟩ (form.box l kids)
  | .slot i => kids[i]?.getD (l.line 0 fun _ => [])

def Form.boxes (l : Look) (kids : Array (Box Mark)) : List Form → List (Box Mark)
  | [] => []
  | f :: fs => f.box l kids :: Form.boxes l kids fs
end

end Progred
