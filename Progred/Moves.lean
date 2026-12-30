import Progred.Page
import Progred.Editing

/-!
The selection moved by what's drawn as boxes: the arrow keys and Tab go
through the stops of the page's pieces, a press goes to what's placed
under the pointer, and the selection's outline goes round its room, with
the caret in the text being typed. The arrows and Tab measure nothing;
only a press, an outline and the caret read where things were placed.

Each reads the pieces it concerns: the keys the piece the selection is
drawn in and the ones beside it, the pointer the piece it's over. In a
piece, Tab and the pointer go only into the values and the groups what
they're after may be in; the arrows use the lines of stops kept with the
piece while its boxes stay the same.

What an occurrence selects, which occurrence a selection is, and what a
key or a press in text does are the editor's as they were
(`Progred/Editing.lean`): `reading` is what its handlers ask of what's
drawn, answered from the boxes.
-/

namespace Progred.Boxed

open Deui Deui.Boxes

inductive Arrow where
  | left | right | up | down
  deriving DecidableEq, Repr

def Arrow.of (to : Arrows Occ) : Arrow → Option Occ
  | .left => to.left
  | .right => to.right
  | .up => to.up
  | .down => to.down

/-- The first piece the selection is drawn in, with the pieces before
it, the nearest first, and the pieces after it. -/
def around (before : List Piece) : List Piece → Option (List Piece × Piece × List Piece)
  | [] => none
  | p :: ps => if p.drawn then some (before, p, ps) else around (p :: before) ps

/-- Search the part's lines once, with the nearest line above and
below to move on to at its ends. -/
def Piece.arrows (here : Piece) (before after : List Piece) : Option (Arrows Occ) :=
  here.stops.between here.isSelected (before.findSome? (fun p => Lines.lastRow p.stops.rows none))
    (after.findSome? (fun p => Lines.firstRow p.stops.rows))

/-- The arrows from the first selected stop are the ones read from the
boxes afresh, with the nearest line on either side of the part. -/
theorem Piece.arrows_eq (here : Piece) (before after : List Piece) :
    here.arrows before after =
      let lines := here.fitted.lines here.selection
      let above := (before.findSome? fun p => (p.fitted.lines p.selection).getLast?).toList
      let below := (after.findSome? fun p => (p.fitted.lines p.selection).head?).toList
      (lines.findSome? (·.find? here.isSelected)).bind fun at_ =>
        arrowsIn at_ none (above ++ lines ++ below) := by
  simp only [Piece.arrows, Lines.between_eq, Lines.firstRow_eq, Lines.lastRow_eq, Option.or_none,
    ← Piece.lines_eq, Piece.lines, arrowsBetween_eq]

/-- The selection moved by an arrow key: Left and Right to the stop
before or after it as they're read, Up and Down to the first stop of the
line above or below. The lines are the pieces' one after another: from
the piece the selection is drawn in they go on to the last line of the
nearest piece above that has one, and the first of the nearest below.
With nothing selected that's drawn, the first stop, or with Left the
last. Arrived at from the left, a line has its caret at its start. -/
def arrowed (m : Model) (page : Page) (arrow : Arrow) (start : Bool := arrow == .right) : Model :=
  match around [] page.pieces with
  | some (before, here, after) =>
    match (here.arrows before after).bind (Arrow.of · arrow) with
    | some to => m.select to start
    | none => m
  | none =>
    let to :=
      if arrow == .left then page.pieces.reverse.findSome? fun p => (Lines.lastRow p.stops.rows none).bind (·.getLast?)
      else page.pieces.findSome? fun p => (Lines.firstRow p.stops.rows).bind (·.head?)
    match to with
    | some to => m.select to start
    | none => m

/-- The selection moved by Tab: to the next place a value can go after
what's selected, in the order the boxes are in, or with `forward` false
the one before. Past the last, nothing is selected. Each piece is asked
for its first such place from a position on, or its last before one
(`Piece.seek`). -/
def tabbed (m : Model) (page : Page) (forward : Bool) : Model :=
  let found :=
    if forward then
      match page.pieces.dropWhile (!·.drawn) with
      | [] => page.pieces.findSome? (·.seek true 0)
      | here :: rest =>
        match here.seek true (here.at_.getD 0 + 1) with
        | some o => some o
        | none => rest.findSome? (·.seek true 0)
    else
      match page.pieces.reverse.dropWhile (!·.drawn) with
      | [] => page.pieces.reverse.findSome? fun p => p.seek false p.marks
      | here :: rest =>
        match here.seek false (here.at_.getD 0) with
        | some o => some o
        | none => rest.findSome? fun p => p.seek false p.marks
  match found with
  | some o => m.select o
  | none => m.change (.select none)

/-- Where the carets stand in a line's text as it's drawn, in pixels of
the screen's from its start. -/
def carets (l : Look) (text : String) : Array Nat := (Font.sans.caretsAt l.size text).map (·.count)

/-- Reading the page a model is laid out as, for the editor's handlers
(`Model.Reading`): whether the selection is drawn, and where the keys
take it. -/
def reading (laid : Model → Page) (l : Look) : Model.Reading where
  carets := Boxed.carets l
  drawn m := (laid m).drawn
  step m forward tab start :=
    let page := laid m
    if tab then tabbed m page forward else arrowed m page (if forward then .right else .left) start
  line m down := arrowed m (laid m) (if down then .down else .up)

/-! ## The pointer -/

/-- The pointer can use a token's text or the rim of a border.
The caller has already checked that the point is inside the box. -/
def accepts (area : PointerArea) (room : Extent) (p : Point) : Bool :=
  match area with
  | .whole | .disclosure => true
  | .token before after =>
    before.count ≤ p.x.count && p.x.count + after.count < room.width.count
  | .border thickness =>
    p.x.count < thickness.count || p.x.count + thickness.count ≥ room.width.count ||
    p.y.count + room.ascent.count < thickness.count || p.y.count + thickness.count ≥ room.descent.count

/-- A label points at its field's value or hole. Keep the label itself
for Ctrl-click, which can pick the key into an open slot. -/
structure PointerHit where
  source : Occ
  target : Occ
  origin : Point
  room : Extent
  disclosure : Bool := false

/-- Labels and diagnostics point to a value in this piece. Only link a
diagnostic when its source is actually drawn and marked as failing. -/
def pointed (piece : Piece) (o : Occ) (origin : Point) (room : Extent) : Option PointerHit := do
  match o.kind with
  | .computed => none
  | .label | .diagnostic =>
    let i ← piece.fitted.find o.path (selected { path := o.path })
    let (mark, at_, extent) ← piece.fitted.placed.roomAt i
    let field ← mark.stop?
    guard (o.kind != .diagnostic || (field.kind == .value && field.failed))
    return ⟨o, field, at_, extent, false⟩
  | _ => return ⟨o, o, origin, room, false⟩

/-- Only a pointer target can claim a press. Take its nearest enclosing
stop, never an enclosing rectangle merely because the point is in it.
Rooms are innermost first. -/
def pointerTarget (piece : Piece) (p : Point) : List (Mark × Point × Extent) → Option PointerHit
  | [] => none
  | (.target area, origin, room) :: rest =>
    if accepts area room (p - origin) then
      rest.findSome? (fun (mark, at_, extent) => mark.stop?.map (·, at_, extent)) |>.bind
        fun (o, at_, extent) =>
          match area with
          | .disclosure => some ⟨o, o, origin, room, true⟩
          | _ => pointed piece o at_ extent
    else none
  | _ :: rest => pointerTarget piece p rest

def hitAt (piece : Piece) (p : Point) : Option PointerHit :=
  pointerTarget piece p (piece.fitted.placed.roomsAt p)

/-- The occurrence selected by a plain click, also previewed on hover. -/
def occAt (piece : Piece) (p : Point) : Option Occ := (hitAt piece p).map (·.target)

/-- How far along a text's room a point is, in pixels of the screen's;
nothing, before it. -/
def alongRoom (origin p : Point) : Nat := (p.x - origin.x).count.toNat

/-- The same rows are used to hit, draw and reveal a multiline caret. -/
structure TextRows where
  top : Offset
  height : Pixels
  step : Pixels

def textRows (l : Look) (origin : Point) : TextRows :=
  let ascent := Font.sans.ascent l.size
  let height := ascent + Font.sans.descent l.size
  ⟨origin.y - ascent, height, height + l.density.px 2⟩

def TextRows.topAt (rows : TextRows) (row : Nat) : Offset :=
  rows.top + Offset.ofDevice (row * rows.step.count)

/-- Monotonic caret positions and target X for clicking or dragging inside
single-line or multi-line text. -/
def textAlong (l : Look) (text : String) (origin p : Point) : Array Nat × Nat :=
  if !text.contains '\n' then (carets l text, alongRoom origin p)
  else
    let lines := splitLines text
    let rows := textRows l origin
    let relY := (p.y - rows.top).count.toNat
    let targetRow := min (lines.length - 1) (relY / rows.step.count)
    let x := alongRoom origin p
    let lineCarets := carets l (lines.getD targetRow "")
    let far : Nat := (lineCarets.back?.getD 0) + 1000000
    let rec build (r : Nat) (acc : Array Nat) : List String → Array Nat
      | [] => acc
      | line :: rest =>
        let cs :=
          if r < targetRow then Array.replicate (line.length + 1) 0
          else if r == targetRow then lineCarets.map (· + 1)
          else Array.replicate (line.length + 1) far
        build (r + 1) (acc ++ cs) rest
    (build 0 #[] lines, x + 1)

private def squared (x y : Int) := x * x + y * y

/-- Distance to the finite stroke, including its ends. Compare squared
distances so even a short diagonal needs no rounding or division. -/
private def nearSegment (p a b : Point) (radius : Int) : Bool :=
  let x := (p.x - a.x).count
  let y := (p.y - a.y).count
  let dx := (b.x - a.x).count
  let dy := (b.y - a.y).count
  let along := x * dx + y * dy
  let lengthSquared := squared dx dy
  let limit := radius * radius
  if along ≤ 0 then decide (squared x y ≤ limit)
  else if lengthSquared ≤ along then decide (squared (x - dx) (y - dy) ≤ limit)
  else
    let cross := x * dy - y * dx
    decide (cross * cross ≤ limit * lengthSquared)

/-- A horizontal ray counts upward and downward crossings in opposite
directions. Include just one end of an edge at a vertex. -/
private def crossing (p a b : Point) : Int :=
  let cross := (b.x - a.x).count * (p.y - a.y).count - (b.y - a.y).count * (p.x - a.x).count
  if a.y.count ≤ p.y.count ∧ p.y.count < b.y.count ∧ 0 < cross then 1
  else if b.y.count ≤ p.y.count ∧ p.y.count < a.y.count ∧ cross < 0 then -1
  else 0

/-- Test the shape in canvas coordinates. Give small dots and thin
strokes a minimum picking radius of three logical units. Labels use
their measured text room. -/
def _root_.Progred.GraphicLink.hits (link : GraphicLink) (p : Point) : Bool :=
  if !link.room.holds (p - link.origin) then false else
  let d := link.density
  let point (x y : Int) : Point := ⟨Look.coordOffset d x, Look.coordOffset d y⟩
  let length (n : Nat) : Int := (Look.coordPixels d n).count
  match link.graphic with
  | .line x y u v thick .. => nearSegment p (point x y) (point u v) (Look.strokeRadius d thick)
  | .circle x y r .. =>
    let delta := p - point x y
    let size := Look.hitRadius d (length r)
    decide (squared delta.x.count delta.y.count ≤ size * size)
  | .rect x y w h round .. =>
    let delta := p - point x y
    let r := min (length round) (min (length w / 2) (length h / 2))
    let inset (q size : Int) := max 0 (max (r - q) (q - (size - r)))
    decide (squared (inset delta.x.count (length w)) (inset delta.y.count (length h)) ≤ r * r)
  | .polyline pts thick .. =>
    let ps := pts.map fun (x, y) => point x y
    let radius := Look.strokeRadius d thick
    (ps.zip ps.tail).any fun (a, b) => nearSegment p a b radius
  | .polygon pts .. =>
    let ps := pts.map fun (x, y) => point x y
    let edges := ps.zip (ps.tail ++ ps.take 1)
    edges.foldl (fun n (a, b) => n + crossing p a b) (0 : Int) != 0
  | .label .. | .raster .. => true

/-- The topmost linked shape at the pointer and its canvas's corner
in page coordinates. Hover and command-click share this lookup. -/
def drawingHit (at_ p : Point) (rooms : List (Mark × Point × Extent)) :
    Option (GraphicLink × Point) :=
  rooms.findSome? fun (mark, origin, _) =>
    match mark with
    | .drawing links =>
      let corner := origin + at_
      let localPoint := p - corner
      (links.find? fun link => link.hits localPoint).map (·, corner)
    | _ => none

/-- The source and page-relative bounds of the hit graphic. -/
def linkUnder (page : Page) (p : Point) : Option (LinkTarget × Point × Extent) := do
  let (at_, piece) ← page.pieceAt p
  let (link, corner) ← drawingHit at_ p (piece.fitted.placed.roomsAt (p - at_))
  return (link.target, link.origin + corner, link.room)

/-- A command-click target is one actually drawn run. A computed
    alternative may draw different arrangements, but never lets a second
    copy of the same address silently choose an occurrence. -/
def textLinkUnder (m : Model) (page : Page) (p : Point) : Option (TextLink × Point × Extent) := do
  let (at_,piece) ← page.pieceAt p
  let hits := (piece.fitted.placed.roomsAt (p - at_)).filterMap fun
    | (.textLink link, origin, room) => some (link, origin + at_, room)
    | _ => none
  let [(link,origin,room)] := hits | none
  guard (LeanData.textLinkAllowed m.doc m.library link)
  let copies := piece.fitted.placed.rooms.filter fun (mark,_,_) =>
    match mark with
    | .textLink other => other.path == link.path
    | _ => false
  guard (copies.length == 1)
  return (link,origin,room)

/-- Enter the existing live text field in its own focus. No projection
    writes or changes its graph, and Back returns to the previous view. -/
def focusTextLink (r : Model.Reading) (m : Model) (page : Page) (p : Point) :
    Option Model := do
  let (link,_,_) ← textLinkUnder m page p
  let loc ← m.doc.location? link.path
  let focus : Display.Focus := ⟨link.path,loc⟩
  guard (m.focus != some focus)
  return m.visit r ⟨some focus,some link.path⟩ (m.here :: m.trail)

/-- Whether an occurrence matches a drawing link target: either its cell
matches `.cell c`, or its path matches `.path p`. -/
def matchesLink (doc : Document) (target : LinkTarget) (o : Occ) : Bool :=
  match target with
  | .cell c =>
    o.cell == some c ||
      match doc.location? o.path with
      | some ⟨.cell c', _⟩ => c' == c
      | _ => false
  | .path p | .choice p _ _ => o.path == p
  | .fieldChoice .. | .fieldAppend .. | .viewControl .. | .orbitControl .. | .producer .. => false

/-- Find the first stop occurrence on the page matching a drawing link target.
Prefers an occurrence inside the target cell's definition (e.g. its value) if
present, falling back to any occurrence of the cell itself. -/
def findLinkOcc (doc : Document) (page : Page) (target : LinkTarget) : Option Occ :=
  match target with
  | .path p | .choice p _ _ =>
    page.pieces.findSome? fun piece => piece.fitted.occs.find? fun o => o.path == p && o.kind != .diagnostic
  | .fieldChoice .. | .fieldAppend .. | .viewControl .. | .orbitControl .. | .producer .. => none
  | .cell c =>
    let inDef := page.pieces.findSome? fun piece =>
      piece.fitted.occs.find? fun o =>
        o.kind == .value &&
          match doc.location? o.path with
          | some ⟨.cell c', steps⟩ => c' == c && (steps == [.key Kinds.value] || steps == [])
          | _ => false
    inDef.orElse fun _ =>
      page.pieces.findSome? fun piece => piece.fitted.occs.find? fun o => o.cell == some c

/-- An observed producer is a stored occurrence, not a reference to an entire
cell. Only a currently projected actual value at that exact location qualifies.
Never choose a fallback by label, ordinal or cell reference. -/
def producerCurrent (m : Model) (source : Location) (revision : Nat) : Bool :=
  revision == m.reviewRevision && (match source.start with | .cell _ => true | .root => false) &&
    ((m.doc.startValue? source.start).bind (·.at? source.steps)).any fun v =>
      v.kind? == some Kinds.call &&
        v.field? Kinds.function == some (.cell (cell! "d770530b658843f487f39d662deedd0f"))

def producerMatches (m : Model) (source : Location) (revision : Nat) (o : Occ) : Bool :=
  o.kind == .value && m.doc.location? o.path == some source &&
    producerCurrent m source revision

def findProducerOcc (m : Model) (page : Page) (source : Location) (revision : Nat) : Option Occ := do
  guard (producerCurrent m source revision)
  let candidates := (page.pieces.flatMap fun piece =>
    piece.fitted.occs.filter (producerMatches m source revision)).eraseDups
  let [only] := candidates | none
  return only

/-- A dedicated read-only producer link wraps the ordinary exact occurrence
selection and remembers its return address in the ordinary Back trail. On a
stale or unresolved source, consume the command press without changing the
trail or falling through to graph editing or other controls. -/
def producerPress (m : Model) (page : Page) (p : Point) : Option Model :=
  match linkUnder page p with
  | some (.producer source revision, _, _) =>
    some <| match findProducerOcc m page source revision with
      | some occurrence =>
        let trail := if m.selection.map (·.path) == some occurrence.path then m.trail
          else m.here :: m.trail
        { m.select occurrence with reveal := true, trail }
      | none => m
  | _ => none

/-- A choice writes only its existing, writable field, and only while the
value in the document matches the one the control was drawn from.
There is one normal, non-typing undo step; no projection has a write effect. -/
def _root_.Progred.Model.cycleAt (m : Model) (path : Path) (expected : Value)
    (values : List Value) : Option Model :=
  if m.doc.writable m.library path && m.doc.at? path == some expected
    then (Choice.next values expected).bind fun next => m.write [.set path next]
    else none

/-- A plain pointer press on a bound drawing choice. This uses the same hit
regions as drawing links, and takes no action on an unbound choice or a source link. -/
def cyclePress (m : Model) (page : Page) (p : Point) (mods : UInt32) : Option Model :=
  if mods == 0 then (linkUnder page p).bind fun (target, _, _) =>
    match target with
    | .choice path expected values => m.cycleAt path expected values
    | _ => none
  else none

/-- The selection after a press at a point. On a line of text it's the
text's: the caret goes where the press was, and a second press selects
the word (`Model.pressedText`). With the command key, the value pressed
is picked into the place that's open for one, a linked drawing shape
jumps to its source cell/path, or a writable number starts 2D scrubbing.
Else what's under the point is selected. A plain press on a drawing choice
cycles its stored field, clearing selection; a press on nothing selects nothing. -/
def pressed (l : Look) (m : Model) (page : Page) (p : Point) (clicks mods : UInt32)
    (sources : Unit → Page := fun _ => page) (device : App.Motion := ⟨p.x.count.toFloat, p.y.count.toFloat⟩) : Model :=
  let command := App.Mods.has mods App.Mods.super || App.Mods.has mods App.Mods.control
  match (if command then (linkUnder page p).bind fun (t, _, _) => findLinkOcc m.doc (sources ()) t else none) with
  | some linkedOcc => { m.select linkedOcc with reveal := true }
  | none =>
    match (page.pieceAt p).bind fun (at_, piece) => (hitAt piece (p - at_)).map fun hit => (at_, piece, hit) with
    | some (at_, piece, hit) =>
      match (if command then (Model.pickAt m hit.source).bind (Model.picked m) else none) with
      | some made => made
      | none =>
        match (if command then Model.scrubStart m hit.source device.x device.y l.density else none) with
        | some made => made
        | none =>
          let along (path : Path) (text : String) : Option (Array Nat × Nat) :=
            (Page.textIn piece path).map fun (origin, _) => textAlong l text origin (p - at_)
          if hit.disclosure then (m.toggleContainer hit.target.path).select hit.target
          else if hit.source.kind == .diagnostic then { m.select hit.target with reveal := true }
          else if hit.source.kind == .label then
            match (if command then hit.source.cell else none) with
            | some c => m.inspectField c
            | none => m.select hit.target
          else (Model.pressedText m along hit.target clicks mods).getD (m.select hit.target)
    | none => (cyclePress m page p mods).getD m |>.change (.select none)

/-- The pointer moved to a point while it's held down in the text being
typed: what's selected of the text follows it (`Model.draggedTo`).
Nothing, if that changes nothing. -/
def dragged (l : Look) (m : Model) (page : Page) (p : Point) : Option Model :=
  m.selection.bind fun sel => sel.editing.bind fun e =>
    (page.selectedText sel.path).bind fun (origin, _) =>
      let (cs, x) := textAlong l (m.typedIn sel e).text origin p
      Model.draggedTo m cs x

/-! ## What's drawn of the selection -/

/-- How something's outlined: a wash under it, a ring round that, so many
halves of a unit wide, or both. -/
structure Outline where
  wash : Option UInt32 := none
  ring : Option UInt32 := none
  halves : Nat := 0

/-- A room's outline: 2 out from it all round, its corners rounded by 4,
washed, and ringed from just outside that inward. It takes no room: it's
drawn under the page. -/
def Outline.shapes (o : Outline) (d : Density) (origin : Point) (room : Extent) : List Shape :=
  let out := d.px 2
  let thick := (d.px o.halves).part 1 2
  let left : Offset := origin.x - out
  let top : Offset := origin.y - room.ascent - out
  let width := room.width + out + out
  let height := room.height + out + out
  (o.wash.map fun wash => Shape.fill (rounded left top width height (d.px 5)) wash).toList ++
    (o.ring.map fun ring => Deui.frame left top width height (d.px 5) thick ring).toList

/-- The outlines of those of some marks' rooms, in a piece at a place,
that are of the occurrences `which` accepts. -/
def outlines (o : Outline) (d : Density) (at_ : Point) (rooms : List (Mark × Point × Extent)) (which : Occ → Bool) :
    List Shape :=
  rooms.flatMap fun (mark, origin, room) =>
    if mark.stop?.any which then o.shapes d (origin + at_) room else []

/-- The cell an occurrence shows, where it's one whose other places are
marked when it's selected or pointed at: a value's, or a label's. -/
def cellOf (o : Occ) : Option CellId := if o.kind == .value || o.kind == .label then o.cell else none

/-- The text being typed, and where it's drawn from the page's top left. -/
def typing (m : Model) (page : Page) : Option (Deui.Field × Point × Extent) :=
  m.selection.bind fun sel => sel.editing.bind fun e =>
    (page.selectedText sel.path).map fun at_ => (m.typedIn sel e, at_)

/-- Where a caret stands along a text as it's drawn, by how many
characters are before it. -/
def caretAlong (l : Look) (text : String) (i : Nat) : Pixels :=
  let carets := Font.sans.caretsAt l.size text
  carets.getD (min i (carets.size - 1)) 0

/-- The caret in the text being typed, and under it a wash on what's
selected of the text: drawn over the text's room, by where HarfBuzz
stands the carets in it. They take no room, and moving the caret lays
nothing out. -/
def caretShapes (l : Look) (wash caret : UInt32) (f : Deui.Field) (origin : Point) (room : Extent) : List Shape :=
  if !f.text.contains '\n' then
    let at_ (i : Nat) : Pixels := caretAlong l f.text i
    let top : Offset := origin.y - room.ascent
    (if f.selecting then [Shape.fill (rectangle (origin.x + at_ f.lo) top (at_ f.hi - at_ f.lo) room.height) wash]
      else []) ++
      [.fill (rectangle (origin.x + at_ f.caret - l.density.px 1) top (l.density.px 2) room.height) caret]
  else
    let lines := splitLines f.text
    let rows := textRows l origin
    let washes : List Shape :=
      if !f.selecting then []
      else
        let (loRow, loCol) := lineColOf f.text f.lo
        let (hiRow, hiCol) := lineColOf f.text f.hi
        (List.range (hiRow - loRow + 1)).map fun dr =>
          let r := loRow + dr
          let line := lines.getD r ""
          let c0 := if r == loRow then loCol else 0
          let c1 := if r == hiRow then hiCol else line.length
          let x0 := caretAlong l line c0
          let x1 :=
            if r < hiRow then max (caretAlong l line c1 + l.density.px 4) (x0 + l.density.px 4)
            else caretAlong l line c1
          Shape.fill (rectangle (origin.x + x0) (rows.topAt r) (x1 - x0) rows.height) wash
    let (cRow, cCol) := lineColOf f.text f.caret
    let cLine := lines.getD cRow ""
    let cx := origin.x + caretAlong l cLine cCol
    washes ++ [.fill (rectangle (cx - l.density.px 1) (rows.topAt cRow) (l.density.px 2) rows.height) caret]

end Progred.Boxed
