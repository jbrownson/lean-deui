import Deui.Breaks
import Progred.Occ
import Progred.Colors
import Progred.AddressedText
import Deui.Slots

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
  /-- A read-only token with an addressed command-click target, not a
      second selectable occurrence or a second editor. -/
  | linkedText (link : TextLink) (face : Face)
  /-- One read-only line allowed to wrap at Unicode line breaks. -/
  | wrapped (text : String) (face : Face)
  /-- A smaller, lowered tag beside a value, outside the editable text. -/
  | subscript (text : String)
  /-- Text supplied by a projection. It contributes to the enclosing
  value's appearance without making the text a pointer target. -/
  | caption (text : String) (face : Face)
  /-- A section's fold control. -/
  | disclosure (closed : Bool)
  /-- The text of the line at a path: what the document has there, or
  what's being typed in its place. Its room is the text's, where the
  caret is drawn and a press finds a place in it. A `query` is no
  narrower than an empty frame, so a hole pressed to type in keeps its
  line where it was. -/
  | line (path : Path) (text : String) (face : Face) (query : Bool := false)
  /-- An empty frame: where a value goes, and none is. -/
  | frame
  /-- Nothing, but a place: an insertion point. -/
  | point
  /-- Nothing, `width` wide. -/
  | space (width : Nat)
  /-- Nothing, `height` high and as wide as it's given; with an
  occurrence, the place for it, found across all that width: where
  something goes between two things one under the other. -/
  | strip (height : Nat) (place : Option Occ := none)
  /-- Two forms sharing a scroll, each staying within the height of the pair. -/
  | panes (left right : Form)
  | row (parts : List Form)
  /-- A phrase whose subexpressions may wrap at structural boundaries.
  Unlike text wrapping, the parts keep their own document occurrences. -/
  | flow (gap lineGap : Nat) (parts : List Form)
  /-- One under another, `gap` between; its baseline is that of its part
  at `on`, its first unless said. -/
  | col (parts : List Form) (gap : Nat := 0) (on : Nat := 0)
  | indent (form : Form)
  /-- Centered horizontally in the width it's given. -/
  | center (form : Form)
  /-- A horizontal rule across whatever width its column gives it. -/
  | rule
  /-- Room all round, in units. -/
  | pad (amount : Nat) (form : Form)
  /-- A rounded border round its form. -/
  | border (form : Form)
  /-- A 2D vector drawing canvas of `width × height` logical units. -/
  | drawing (width height : Nat) (graphics : List Graphic)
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
  | .text .. | .linkedText .. | .wrapped .. | .subscript .. | .caption .. | .disclosure .. | .line .. | .frame | .point | .around .. | .rule | .border .. | .drawing .. => true
  | .space _ | .strip .. => false
  | .row parts | .col parts _ _ | .flow _ _ parts => owns parts
  | .indent form | .center form | .pad _ form => form.own
  | .panes left right => left.own || right.own
  | .alt flat stacked => flat.own || stacked.own
  | .marked .. | .slot _ => false

def owns : List Form → Bool
  | [] => false
  | f :: fs => f.own || owns fs
end

/-- A cell is selectable as a reference even when its definition draws
the whole declaration. The arrows can then reach both the parameter
(for a type annotation or cut) and its name (for a rename). -/
def stopsAt (f : Form) (o : Occ) : Bool :=
  f.own || (o.cell.isSome && o.kind == .value)

mutual
/-- Whether two forms are the same. -/
def same : Form → Form → Bool
  | .text s face mono, b =>
    match b with
    | .text s' face' mono' => decide (s = s' ∧ face = face' ∧ mono = mono')
    | _ => false
  | .linkedText link face, b =>
    match b with
    | .linkedText other f => decide (link = other ∧ face = f)
    | _ => false
  | .wrapped s face, b =>
    match b with
    | .wrapped s' face' => decide (s = s' ∧ face = face')
    | _ => false
  | .subscript s, b =>
    match b with
    | .subscript other => decide (s = other)
    | _ => false
  | .disclosure closed, b =>
    match b with
    | .disclosure other => decide (closed = other)
    | _ => false
  | .caption s face, b =>
    match b with
    | .caption s' face' => decide (s = s' ∧ face = face')
    | _ => false
  | .line path s face query, b =>
    match b with
    | .line path' s' face' query' => decide (path = path' ∧ s = s' ∧ face = face' ∧ query = query')
    | _ => false
  | .frame, b =>
    match b with
    | .frame => true
    | _ => false
  | .point, b =>
    match b with
    | .point => true
    | _ => false
  | .space width, b =>
    match b with
    | .space width' => decide (width = width')
    | _ => false
  | .strip height place, b =>
    match b with
    | .strip height' place' => decide (height = height' ∧ place = place')
    | _ => false
  | .row parts, b =>
    match b with
    | .row parts' => sameAll parts parts'
    | _ => false
  | .flow gap lineGap parts, b =>
    match b with
    | .flow g' lg' fs' => decide (gap = g' ∧ lineGap = lg') && sameAll parts fs'
    | _ => false
  | .col parts gap on, b =>
    match b with
    | .col parts' gap' on' => sameAll parts parts' && decide (gap = gap' ∧ on = on')
    | _ => false
  | .indent form, b =>
    match b with
    | .indent form' => form.same form'
    | _ => false
  | .center form, b =>
    match b with
    | .center form' => form.same form'
    | _ => false
  | .rule, b =>
    match b with
    | .rule => true
    | _ => false
  | .pad amount form, b =>
    match b with
    | .pad amount' form' => decide (amount = amount') && form.same form'
    | _ => false
  | .border form, b =>
    match b with
    | .border form' => form.same form'
    | _ => false
  | .drawing w h gs, b =>
    match b with
    | .drawing w' h' gs' => decide (w = w' ∧ h = h' ∧ gs = gs')
    | _ => false
  | .panes left right, b =>
    match b with
    | .panes a c => left.same a && right.same c
    | _ => false
  | .alt flat stacked, b =>
    match b with
    | .alt flat' stacked' => flat.same flat' && stacked.same stacked'
    | _ => false
  | .around delim form, b =>
    match b with
    | .around delim' form' => decide (delim = delim') && form.same form'
    | _ => false
  | .marked occ form, b =>
    match b with
    | .marked occ' form' => decide (occ = occ') && form.same form'
    | _ => false
  | .slot i, b =>
    match b with
    | .slot i' => decide (i = i')
    | _ => false

def sameAll : List Form → List Form → Bool
  | [], [] => true
  | a :: as, b :: bs => a.same b && sameAll as bs
  | _, _ => false
end

mutual
/-- Forms that `same` says are the same are. -/
theorem same_sound : ∀ a b : Form, a.same b = true → a = b
  | .text .., b, h | .linkedText .., b, h | .wrapped .., b, h | .subscript .., b, h | .caption .., b, h | .disclosure .., b, h => by
    cases b <;> simp_all [same]
  | .line .., b, h => by
    cases b <;> simp_all [same]
  | .frame, b, h => by
    cases b <;> simp_all [same]
  | .point, b, h => by
    cases b <;> simp_all [same]
  | .space _, b, h => by
    cases b <;> simp_all [same]
  | .strip .., b, h => by
    cases b <;> simp_all [same]
  | .row parts, b, h => by
    cases b <;> simp only [same, Bool.false_eq_true] at h
    rw [sameAll_sound parts _ h]
  | .flow _ _ parts, b, h => by
    cases b <;> simp only [same, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1, h.1.2, sameAll_sound parts _ h.2]
  | .col parts _ _, b, h => by
    cases b <;> simp only [same, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [sameAll_sound parts _ h.1, h.2.1, h.2.2]
  | .indent form, b, h => by
    cases b <;> simp only [same, Bool.false_eq_true] at h
    rw [same_sound form _ h]
  | .center form, b, h => by
    cases b <;> simp only [same, Bool.false_eq_true] at h
    rw [same_sound form _ h]
  | .rule, b, h => by
    cases b <;> simp_all [same]
  | .pad _ form, b, h => by
    cases b <;> simp only [same, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, same_sound form _ h.2]
  | .border form, b, h => by
    cases b <;> simp only [same, Bool.false_eq_true] at h
    rw [same_sound form _ h]
  | .drawing .., b, h => by
    cases b <;> simp_all [same]
  | .panes left right, b, h => by
    cases b <;> simp only [same, Bool.false_eq_true, Bool.and_eq_true] at h
    rw [same_sound left _ h.1, same_sound right _ h.2]
  | .alt flat stacked, b, h => by
    cases b <;> simp only [same, Bool.false_eq_true, Bool.and_eq_true] at h
    rw [same_sound flat _ h.1, same_sound stacked _ h.2]
  | .around _ form, b, h => by
    cases b <;> simp only [same, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, same_sound form _ h.2]
  | .marked _ form, b, h => by
    cases b <;> simp only [same, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, same_sound form _ h.2]
  | .slot _, b, h => by
    cases b <;> simp_all [same]

theorem sameAll_sound : ∀ as bs : List Form, sameAll as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [sameAll, Bool.and_eq_true] at h
    rw [same_sound a b h.1, sameAll_sound as bs h.2]
  | [], _ :: _, h => by simp [sameAll] at h
  | _ :: _, [], h => by simp [sameAll] at h
end

end Form

/-- A graphic and its source, with a canvas-relative rectangle for
quickly rejecting distant points. -/
structure GraphicLink where
  target : LinkTarget
  graphic : Graphic
  density : Density
  origin : Point
  room : Extent
  deriving DecidableEq

/-- Where a press can start inside a marked box. A token omits any
spacing around it. A border leaves the inside to its contents. -/
inductive PointerArea where
  | whole
  | disclosure
  | token (before after : Pixels)
  | border (thickness : Pixels)
  deriving DecidableEq

/-- What a box of the editor's is marked with. -/
inductive Mark where
  /-- The occurrence it draws, and whether the keys stop at it. -/
  | occ (occ : Occ) (stop : Bool)
  /-- A pointer target for the enclosing occurrence, never a key stop. -/
  | target (area : PointerArea)
  /-- The text of the line at a path. -/
  | text (path : Path)
  /-- The canvas's source links, topmost first. -/
  | drawing (links : List GraphicLink)
  /-- A projection's text navigation target, never a stop. -/
  | textLink (link : TextLink)
  /-- The full height of a pane and the natural height of its contents. -/
  | pane
  | paneBody
  deriving DecidableEq, Inhabited

namespace Mark

/-- The occurrence a mark is of, if it's one the keys stop at. -/
def stop? : Mark → Option Occ
  | .occ o true => some o
  | _ => none

/-- Whether it's the mark of the text at a path. -/
def isText (path : Path) : Mark → Bool
  | .text p => p == path
  | _ => false

end Mark

/-- What the editor's forms are drawn with: the window's density, which
every length here is scaled by, and each face's color. -/
structure Look where
  density : Density
  color : Face → UInt32
  sideBySide : Bool := false

namespace Look

def size (l : Look) : Pixels := l.density.px textSize.toNat
def delimiterSize (l : Look) : Pixels := l.density.px 14
def inset (l : Look) : Pixels := l.density.px 20
def frameWidth (l : Look) : Pixels := l.density.px Progred.frameWidth

/-- A leaf as tall as a line of text, `width` wide. -/
def line {M : Type} (l : Look) (width : Pixels) (draw : Extent → List Shape) : Box M :=
  .leaf ⟨width, Font.sans.ascent l.size, Font.sans.descent l.size⟩ draw

/-- Layout text may include spacing around punctuation or operators.
Editable text keeps all its spaces, including leading and trailing ones. -/
def tokenArea (font : Font) (size : Pixels) (s : String) : PointerArea :=
  let width (spaces : String.Slice) := if spaces.isEmpty then 0 else font.advance size spaces.toString
  .token (width (s.takeWhile Char.isWhitespace)) (width (s.takeEndWhile Char.isWhitespace))

/-- These faces apply to read-only or addressed projection runs, not the
editable spelling line. Measurement and draw use the same scaled size. -/
def tokenSize (l : Look) : Face → Pixels
  | .title => l.density.px 26
  | .sectionHeading => l.density.px 18
  | .sourceHeading | .sourceHeadingKeyword | .sourceHeadingName => l.density.px 18
  | .sourceNote => l.density.px 15
  | .sourceProof => l.density.px 14
  | .sourceMeta => l.density.px 12
  | _ => l.size

def token (l : Look) (font : Font) (face : Face) (s : String) : Box Mark :=
  .marked (.target (tokenArea font l.size s)) (.text font l.size (l.color face) s)

/-- Projection text can use a reading face; keep ordinary wrapping and
editable field metrics unchanged. -/
def readingToken (l : Look) (font : Font) (face : Face) (s : String) : Box Mark :=
  let size := l.tokenSize face
  -- Parser comments read as prose, rather than as a second code listing.
  let font := if face == .sourceNote then Font.sans else font
  .marked (.target (tokenArea font size s)) (.text font size (l.color face) s)

/-- A named value gets one quiet underline, not a field-shaped box.
Its exact text room, glyph metrics and target are unchanged. -/
def fieldInk (l : Look) (face : Face) (s : String) (room : Extent) : List Shape :=
  [.text ⟨0,0⟩ .sans l.size (l.color face) s] ++
    if (face == .controlNumber || face == .controlText) && !s.isEmpty then
      [.fill (rectangle 0 ((room.descent - l.density.px 1 : Pixels) : Offset)
        (Font.sans.advance l.size s) (l.density.px 1)) Editor.controlRule]
    else []

def textRow (l : Look) (face : Face) (s : String) : Box Mark :=
  .marked (.target .whole) (l.line (Font.sans.advance l.size s)
    fun given => l.fieldInk face s given)

/-- One side of a delimiter: it asks for what one beside a line of text
takes, and is drawn as tall as the room it's given, which in a row is the
row's. A closing one has a little room before it, and an opening one
after. -/
def side (l : Look) (delim : Delim) (closing : Bool) : Box Mark :=
  let size := l.delimiterSize
  let gap := l.density.px 2
  .marked (.target .whole) (.leaf ⟨delim.advance size + gap, Delim.ascent size, Delim.descent size⟩ fun given =>
    [.delimiter ⟨if closing then gap else 0, 0⟩ delim closing size given.ascent given.descent (l.color .delimiter)]) true

/-- Convert a fixed-point 1/16th logical coordinate into device `Offset`. -/
def coordOffset (d : Density) (c : Int) : Offset :=
  let scale : Int := (d.px 16).count
  .ofDevice ((c * scale) / 256)

/-- Convert a fixed-point 1/16th logical length into device `Pixels`. -/
def coordPixels (d : Density) (c : Nat) : Pixels :=
  let scale : Nat := (d.px 16).count
  .ofDevice ((c * scale + 128) / 256)

/-- Render one `Graphic` primitive into `Deui.Shape`s relative to the canvas
top-left `(0, 0)`. -/
def graphicShapes (l : Look) : Graphic → List Shape
  | .line x1 y1 x2 y2 thick color _ =>
    let p1 : Point := ⟨coordOffset l.density x1, coordOffset l.density y1⟩
    let p2 : Point := ⟨coordOffset l.density x2, coordOffset l.density y2⟩
    let t : Pixels := max (l.density.px 1) (coordPixels l.density thick)
    [.stroke [.move p1, .line p2] t color]
  | .circle cx cy r color stroke _ =>
    let out := Deui.circle (coordOffset l.density cx) (coordOffset l.density cy) (coordPixels l.density r)
    .fill out color :: match stroke with
      | some (st, sc) => [.stroke out (max (l.density.px 1) (coordPixels l.density st)) sc]
      | none => []
  | .rect x y w h round color stroke _ =>
    let lx := coordOffset l.density x
    let ty := coordOffset l.density y
    let pw := coordPixels l.density w
    let ph := coordPixels l.density h
    let out := if round == 0 then Deui.rectangle lx ty pw ph
      else Deui.rounded lx ty pw ph (coordPixels l.density round)
    .fill out color :: match stroke with
      | some (st, sc) => [.stroke out (max (l.density.px 1) (coordPixels l.density st)) sc]
      | none => []
  | .polygon pts color stroke _ =>
    let ps := pts.map fun (x, y) => (⟨coordOffset l.density x, coordOffset l.density y⟩ : Point)
    let out := Deui.polyline ps true
    if out.isEmpty then []
    else .fill out color :: match stroke with
      | some (st, sc) => [.stroke out (max (l.density.px 1) (coordPixels l.density st)) sc]
      | none => []
  | .polyline pts thick color _ =>
    let ps := pts.map fun (x, y) => (⟨coordOffset l.density x, coordOffset l.density y⟩ : Point)
    let out := Deui.polyline ps false
    if out.isEmpty then []
    else [.stroke out (max (l.density.px 1) (coordPixels l.density thick)) color]
  | .raster x y w h image _ =>
    [.raster ⟨coordOffset l.density x, coordOffset l.density y⟩
      (coordPixels l.density w) (coordPixels l.density h) image.toRaster]
  | .label x y text size color _ =>
    let sz := l.density.px (max 6 size)
    [.text ⟨coordOffset l.density x, coordOffset l.density y⟩ .sans sz color text]

/-- Thin strokes and small circles have a minimum hit radius of three
logical units. -/
def hitRadius (d : Density) (radius : Int) : Int := max (d.px 3).count radius

def strokeRadius (d : Density) (thick : Nat) : Int :=
  hitRadius d ((coordPixels d thick).count / 2)

/-- A fast rejection rectangle clamped to the canvas. Include a point
exactly one picking radius away even at the exclusive right and bottom. -/
def graphicBounds (l : Look) (cw ch : Pixels) (g : Graphic) : Pixels × Pixels × Pixels × Pixels :=
  let clampX (v : Int) : Nat := min cw.count v.toNat
  let clampY (v : Int) : Nat := min ch.count v.toNat
  let raw : Int × Int × Int × Int := match g with
    | .line x1 y1 x2 y2 thick _ _ =>
      let ox1 := (coordOffset l.density x1).count
      let oy1 := (coordOffset l.density y1).count
      let ox2 := (coordOffset l.density x2).count
      let oy2 := (coordOffset l.density y2).count
      let halfT := strokeRadius l.density thick + 1
      (min ox1 ox2 - halfT, min oy1 oy2 - halfT, max ox1 ox2 + halfT, max oy1 oy2 + halfT)
    | .circle cx cy r _ _ _ =>
      let ox := (coordOffset l.density cx).count
      let oy := (coordOffset l.density cy).count
      let pr := hitRadius l.density (coordPixels l.density r).count + 1
      (ox - pr, oy - pr, ox + pr, oy + pr)
    | .rect x y w h _ _ _ _ | .raster x y w h _ _ =>
      let ox := (coordOffset l.density x).count
      let oy := (coordOffset l.density y).count
      (ox, oy, ox + (coordPixels l.density w).count, oy + (coordPixels l.density h).count)
    | .polygon pts _ _ _ | .polyline pts _ _ _ =>
      match pts with
      | [] => (0, 0, 0, 0)
      | (x0, y0) :: rest =>
        let p0x := (coordOffset l.density x0).count
        let p0y := (coordOffset l.density y0).count
        let (xlo, ylo, xhi, yhi) := rest.foldl (fun (a, b, c, d) (px, py) =>
          let ox := (coordOffset l.density px).count
          let oy := (coordOffset l.density py).count
          (min a ox, min b oy, max c ox, max d oy)) (p0x, p0y, p0x, p0y)
        let margin := match g with
          | .polyline _ thick .. => strokeRadius l.density thick + 1
          | _ => 1
        (xlo - margin, ylo - margin, xhi + margin, yhi + margin)
    | .label x y text size _ _ =>
      let sz := l.density.px (max 6 size)
      let ox := (coordOffset l.density x).count
      let oy := (coordOffset l.density y).count
      let adv : Int := (Font.sans.advance sz text).count
      let asc : Int := (Font.sans.ascent sz).count
      let desc : Int := (Font.sans.descent sz).count
      (ox, oy - asc, ox + adv, oy + desc)
  let x0 := clampX raw.1
  let y0 := clampY raw.2.1
  let x1 := max x0 (clampX raw.2.2.1)
  let y1 := max y0 (clampY raw.2.2.2)
  (.ofDevice x0, .ofDevice y0, .ofDevice (x1 - x0), .ofDevice (y1 - y0))

/-- Collect the hit regions with the drawing. A graphic without a source
still draws, but contributes no region. -/
def graphicLink (l : Look) (cw ch : Pixels) (g : Graphic) : Option GraphicLink :=
  g.linkOf.map fun target =>
    let (left, top, width, height) := l.graphicBounds cw ch g
    ⟨target, g, l.density, ⟨left, top⟩, ⟨width, 0, height⟩⟩

end Look

mutual
/-- A form's boxes, its kids' in their places. -/
def Form.box (l : Look) (kids : Array (Box Mark)) : Form → Box Mark
  | .text s face mono => l.readingToken (fontOf mono) face s
  | .linkedText link face =>
    .marked (.textLink link) (l.readingToken .mono face link.expected) false
  | .wrapped s face => .flow 0 (l.density.px 2) ((Breaks.linePieces s).map (l.token .sans face))
  | .subscript s =>
    let size := l.size.part 70 100
    let drop := l.size.part 23 100
    let room := Extent.mk (Font.sans.advance size s) (Font.sans.ascent size - drop) (Font.sans.descent size + drop)
    .marked (.target .whole) (.leaf room fun _ => [.text ⟨0, drop⟩ .sans size (l.color .dim) s])
  | .caption s face =>
    let font := if face == .title || face == .sectionHeading then Font.strong else Font.sans
    .text font (if face == .dim then l.density.px 13 else l.tokenSize face) (l.color face) s
  | .disclosure closed =>
    .marked (.target .disclosure) (.text .sans l.size (l.color .dim) (if closed then "▸ " else "▾ "))
  | .line path s face query =>
    if s.contains '\n' then
      let boxes := (splitLines s).map (l.textRow face)
      match boxes with
      | first :: rest => .marked (.text path) (.column (l.density.px 2) [] first rest)
      | [] => .marked (.text path) (l.line 0 fun _ => [])
    else
      let wide := Font.sans.advance l.size s
      .marked (.text path) (.marked (.target .whole)
        (l.line (if query then max wide l.frameWidth else wide) fun given => l.fieldInk face s given))
  | .frame =>
    .marked (.target .whole) <| l.line l.frameWidth fun given =>
      [Deui.frame 0 (-(given.ascent : Offset)) given.width given.height (l.density.px 3) (l.density.px 1)
        (l.color .delimiter)]
  | .point => l.line 0 fun _ => []
  | .panes left right =>
    let a := left.box l kids
    let b := right.box l kids
    if l.sideBySide then
      let pane (body : Box Mark) := Box.marked .pane (.marked .paneBody (.column 0 [] body [])) true
      .rowTop (l.density.px 28) [] (pane a) [pane b]
    else .column l.inset [] a [b]
  | .row parts => .row .baseline 0 (Form.boxes l kids parts)
  | .flow gap lineGap parts => .flow (l.density.px gap) (l.density.px lineGap) (Form.boxes l kids parts)
  | .space width => l.line (l.density.px width) fun _ => []
  | .strip height place =>
    let blank : Box Mark := .leaf ⟨0, 0, l.density.px height⟩ fun _ => []
    match place with
    | some occ => .marked (.occ occ true) (.marked (.target .whole) blank true) true
    | none => blank
  | .col parts gap on =>
    let made := Form.boxes l kids parts
    match made.drop on with
    | [] => l.line 0 fun _ => []
    | first :: rest => .column (l.density.px gap) (made.take on) first rest
  | .indent form => .pad l.inset 0 0 0 (form.box l kids)
  | .center form => .center (form.box l kids)
  | .rule =>
    .marked (.target .whole) (.leaf ⟨0, l.density.px 2, l.density.px 2⟩ fun given =>
      [.fill (rectangle 0 (-(l.density.px 1 : Offset)) given.width (l.density.px 1)) Editor.ruleColor]) true
  | .pad amount form =>
    let p := l.density.px amount
    .pad p p p p (form.box l kids)
  | .border form =>
    let px := l.density.px 4
    let py := l.density.px 2
    .layers [
      .marked (.target (.border py)) (.leaf ⟨0, 0, 0⟩ fun given =>
        [Deui.frame 0 (-(given.ascent : Offset)) given.width given.height (l.density.px 6) (l.density.px 1)
          Editor.cardEdge]) true,
      .pad px py px py (form.box l kids)]
  | .drawing width height graphics =>
    let cw := l.density.px width
    let ch := l.density.px height
    let borderShape := Deui.frame 0 0 cw ch (l.density.px 4) (l.density.px 1) Editor.ruleColor
    let shapes := graphics.flatMap (l.graphicShapes)
    let canvas : Box Mark := .leaf ⟨cw, 0, ch⟩ fun _ => shapes ++ [borderShape]
    let links := graphics.filterMap (l.graphicLink cw ch)
    .marked (.drawing links.reverse) canvas false
  | .alt flat stacked => .either [flat.box l kids] (stacked.box l kids)
  | .around delim form => .row .baseline 0 [l.side delim false, form.box l kids, l.side delim true]
  | .marked occ form => .marked (.occ occ (form.stopsAt occ)) (form.box l kids)
  | .slot i => kids[i]?.getD (l.line 0 fun _ => [])

def Form.boxes (l : Look) (kids : Array (Box Mark)) : List Form → List (Box Mark)
  | [] => []
  | f :: fs => f.box l kids :: Form.boxes l kids fs
end

/-! ## A form only puts its kids' boxes in places

A form's boxes are made of its kids' boxes without looking in them, so
made with something else where each kid goes they're the same boxes but
for that: which is what lets a value's own boxes be made with a slot for
each kid, and stand for its boxes whole (`Deui/Nested.lean`). -/

mutual
/-- A form's boxes, filled, are its boxes of what's in its kids' places
filled. -/
theorem Form.box_fill (l : Look) (slots fulls : Array (Box Mark)) (kid : Nat → Option (Box Mark))
    (h : ∀ i : Nat, (slots[i]?.getD (l.line 0 fun _ => [])).fill kid = fulls[i]?.getD (l.line 0 fun _ => [])) :
    ∀ f : Form, (f.box l slots).fill kid = f.box l fulls
  | .text .. | .linkedText .. | .subscript .. | .caption .. | .disclosure .. => by simp only [Form.box, Look.readingToken, Box.text, Box.fill]
  | .wrapped .. => by
    simp only [Form.box, Box.fill, Box.fillEach_eq, List.map_map]
    rfl
  | .line path s face query => by
    simp only [Form.box]
    split
    · have hf : ∀ ls : List String,
          Box.fillEach kid (ls.map (l.textRow face)) = ls.map (l.textRow face) := by
        intro ls
        induction ls with
        | nil => rfl
        | cons x xs ih => simp only [List.map_cons, Box.fillEach, ih]; rfl
      cases hls : splitLines s with
      | nil => simp [Look.line, Box.fill]
      | cons first rest => simp only [List.map_cons, Box.fill, Box.fillEach, hf rest]; rfl
    · simp only [Look.line, Box.fill]
  | .frame => by simp only [Form.box, Look.line, Box.fill]
  | .point => by simp only [Form.box, Look.line, Box.fill]
  | .space _ => by simp only [Form.box, Look.line, Box.fill]
  | .strip _ place => by cases place <;> simp only [Form.box, Box.fill]
  | .panes left right => by
    simp only [Form.box]
    split <;> simp only [Box.fill, Box.fillEach, Form.box_fill l slots fulls kid h left,
      Form.box_fill l slots fulls kid h right]
  | .row parts => by
    simp only [Form.box, Box.fill]
    rw [Form.boxes_fill l slots fulls kid h parts]
  | .flow _ _ parts => by
    simp only [Form.box, Box.fill]
    rw [Form.boxes_fill l slots fulls kid h parts]
  | .col parts gap on => by
    simp only [Form.box]
    rw [← Form.boxes_fill l slots fulls kid h parts, Box.fillEach_eq, ← List.map_drop, ← List.map_take]
    cases (Form.boxes l slots parts).drop on with
    | nil => simp only [List.map_nil, Look.line, Box.fill]
    | cons first rest => simp only [List.map_cons, Box.fill, Box.fillEach_eq]
  | .indent form => by
    simp only [Form.box, Box.fill]
    rw [Form.box_fill l slots fulls kid h form]
  | .center form => by
    simp only [Form.box, Box.fill]
    rw [Form.box_fill l slots fulls kid h form]
  | .rule => by simp only [Form.box, Box.fill]
  | .pad _ form => by
    simp only [Form.box, Box.fill]
    rw [Form.box_fill l slots fulls kid h form]
  | .border form => by
    simp only [Form.box, Box.fill, Box.fillEach]
    rw [Form.box_fill l slots fulls kid h form]
  | .drawing .. => by rfl
  | .alt flat stacked => by
    simp only [Form.box, Box.fill, Box.fillEach]
    rw [Form.box_fill l slots fulls kid h flat, Form.box_fill l slots fulls kid h stacked]
  | .around _ form => by
    simp only [Form.box, Box.fill, Box.fillEach, Look.side]
    rw [Form.box_fill l slots fulls kid h form]
  | .marked _ form => by
    simp only [Form.box, Box.fill]
    rw [Form.box_fill l slots fulls kid h form]
  | .slot i => by
    simp only [Form.box]
    exact h i

theorem Form.boxes_fill (l : Look) (slots fulls : Array (Box Mark)) (kid : Nat → Option (Box Mark))
    (h : ∀ i : Nat, (slots[i]?.getD (l.line 0 fun _ => [])).fill kid = fulls[i]?.getD (l.line 0 fun _ => [])) :
    ∀ fs : List Form, Box.fillEach kid (Form.boxes l slots fs) = Form.boxes l fulls fs
  | [] => rfl
  | f :: fs => by
    simp only [Form.boxes, Box.fillEach]
    rw [Form.box_fill l slots fulls kid h f, Form.boxes_fill l slots fulls kid h fs]
end

mutual
/-- What holds of every slot in what's in a form's kids' places holds of
every slot in its boxes: it has no other. -/
theorem Form.box_every (l : Look) (slots : Array (Box Mark)) (R : Slot → Prop)
    (h : ∀ i : Nat, (slots[i]?.getD (l.line 0 fun _ => [])).Every R) : ∀ f : Form, (f.box l slots).Every R
  | .text .. | .subscript .. | .disclosure .. => by exact Box.every_marked.mpr (Box.every_leaf _ _)
  | .linkedText .. => by exact Box.every_marked.mpr (Box.every_marked.mpr (Box.every_leaf _ _))
  | .wrapped .. => by
    refine Box.every_flow.mpr fun b hb => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    exact Box.every_marked.mpr (Box.every_leaf _ _)
  | .caption .. => by exact Box.every_leaf _ _
  | .line path s face query => by
    simp only [Form.box]
    split
    · cases splitLines s with
      | nil => exact Box.every_marked.mpr (Box.every_leaf _ _)
      | cons first rest =>
        simp only [List.map_cons]
        refine Box.every_marked.mpr (Box.every_column.mpr ⟨by simp, Box.every_marked.mpr (Box.every_leaf _ _), fun b hb => ?_⟩)
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
        exact Box.every_marked.mpr (Box.every_leaf _ _)
    · exact Box.every_marked.mpr (Box.every_marked.mpr (Box.every_leaf _ _))
  | .frame => by exact Box.every_marked.mpr (Box.every_leaf _ _)
  | .point => by simp only [Form.box, Look.line]; exact Box.every_leaf _ _
  | .space _ => by simp only [Form.box, Look.line]; exact Box.every_leaf _ _
  | .strip _ place => by
    cases place with
    | none => simp only [Form.box]; exact Box.every_leaf _ _
    | some _ => exact Box.every_marked.mpr (Box.every_marked.mpr (Box.every_leaf _ _))
  | .panes left right => by
    have a := Form.box_every l slots R h left
    have b := Form.box_every l slots R h right
    simp only [Form.box]
    split <;> simp [Box.every_rowTop, Box.every_marked, Box.every_column, a, b]
  | .row parts => by
    simp only [Form.box]
    exact Box.every_row.mpr (Form.boxes_every l slots R h parts)
  | .flow _ _ parts => by
    simp only [Form.box]
    exact Box.every_flow.mpr (Form.boxes_every l slots R h parts)
  | .col parts gap on => by
    have all := Form.boxes_every l slots R h parts
    simp only [Form.box]
    cases hd : (Form.boxes l slots parts).drop on with
    | nil => simp only [Look.line]; exact Box.every_leaf _ _
    | cons first rest =>
      have dropped : ∀ b ∈ first :: rest, b.Every R := fun b hb =>
        all b (List.mem_of_mem_drop (by rw [hd]; exact hb))
      exact Box.every_column.mpr ⟨fun b hb => all b (List.mem_of_mem_take hb), dropped first (by simp),
        fun b hb => dropped b (by simp [hb])⟩
  | .indent form => by
    simp only [Form.box]
    exact Box.every_pad.mpr (Form.box_every l slots R h form)
  | .center form => by
    simp only [Form.box]
    exact Box.every_center.mpr (Form.box_every l slots R h form)
  | .rule => by exact Box.every_marked.mpr (Box.every_leaf _ _)
  | .pad _ form => by
    simp only [Form.box]
    exact Box.every_pad.mpr (Form.box_every l slots R h form)
  | .border form => by
    simp only [Form.box]
    refine Box.every_layers.mpr fun b hb => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact Box.every_marked.mpr (Box.every_leaf _ _)
    · exact Box.every_pad.mpr (Form.box_every l slots R h form)
  | .drawing .. => by exact Box.every_marked.mpr (Box.every_leaf _ _)
  | .alt flat stacked => by
    simp only [Form.box]
    exact Box.every_either.mpr ⟨fun b hb => by
      rw [List.mem_singleton.mp hb]
      exact Form.box_every l slots R h flat, Form.box_every l slots R h stacked⟩
  | .around _ form => by
    simp only [Form.box, Look.side]
    refine Box.every_row.mpr fun b hb => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact Box.every_marked.mpr (Box.every_leaf _ _)
    · exact Form.box_every l slots R h form
    · exact Box.every_marked.mpr (Box.every_leaf _ _)
  | .marked _ form => by
    simp only [Form.box]
    exact Box.every_marked.mpr (Form.box_every l slots R h form)
  | .slot i => by
    simp only [Form.box]
    exact h i

theorem Form.boxes_every (l : Look) (slots : Array (Box Mark)) (R : Slot → Prop)
    (h : ∀ i : Nat, (slots[i]?.getD (l.line 0 fun _ => [])).Every R) :
    ∀ fs : List Form, ∀ b ∈ Form.boxes l slots fs, b.Every R
  | [] => fun _ hb => by simp [Form.boxes] at hb
  | f :: fs => fun b hb => by
    simp only [Form.boxes, List.mem_cons] at hb
    rcases hb with eq | hb
    · rw [eq]
      exact Form.box_every l slots R h f
    · exact Form.boxes_every l slots R h fs b hb
end

end Progred
