import Progred.Editing
import Progred.Entries
import Deui.Redraw
import Deui.Anchored
import Deui.Join
import Deui.Under
import Deui.Drawn

/-!
The editor as a deui app. Its state is the model, and its view is made of
incremental steps, each proved. The model's edits are sorted by what
they're asked of: the definitions, what of the editor's state is drawn,
and the document's parts. Each part keeps its own: what it reaches, its
frames, and how they're laid out; an edit it isn't sensitive to makes
nothing of it. The parts' lines are joined, the window's are found, and
each is a row of the scene: its text, a caret, and a target on each span,
so a click finds what it's on. Under the rows, the selection's wash; over
them, the card of offers for what's being typed.
-/

namespace Progred.Editor

open Progred Deui

def paper : UInt32 := 0xFFFFFF
def wash : UInt32 := 0xC7E2FF
def accent : UInt32 := 0x007AFF
def card : UInt32 := 0xF1F4F9
def chosen : UInt32 := 0xD3E4FF
def mistaken : UInt32 := 0xFFD9D6
def same : UInt32 := 0xE4ECF7
def picked : UInt32 := 0xB3D7FF
/-- What the pointer is on: a faint wash of the accent, and a ring of it,
lighter than the selection's; and fainter still, the other places the cell
it's on is. As the Rust version's hover marks, on white. -/
def hoverWash : UInt32 := 0xEBF4FF
def hoverRing : UInt32 := 0x73B6FF
def hoverSame : UInt32 := 0xF2F8FF

def color : Face → UInt32
  | .ink => 0x212B41
  | .name => 0x145BDB
  | .label => 0x7B3FC7
  | .string => 0xC34100
  | .number => 0x0B6E5A
  | .dim => 0x66738B
  | .delimiter => 0x8D9BB3
  | .result => 0x1A7F37
  | .error => 0xC62828

def px (n : Nat) : Int32 := Int32.ofNat n

/-- Where a place along a line is, in pixels from the window's left. -/
def x (col : Nat) : Int32 := px (Model.margin + col)

/-- How wide a piece of the interface's text is, in pixels. -/
def wide (text : String) : Nat := Deui.Font.sans.width textSize text

/-- A label in the interface's font. -/
def words (x y : Int32) (color : UInt32) (text : String) : Scene := .label x y .sans textSize color text

/-- How tall the interface's text is: its font's ascent and descent. -/
def textHeight : Nat := Deui.Font.sans.height textSize

/-- Where text starts below the top of room for it, to sit in the middle
of the room. -/
def centred (room : Nat) : Int32 := px ((room + 1 - textHeight) / 2)

/-- Where a line's text starts below its row's top. -/
def textTop : Int32 := centred Model.lineHeight

/-- A wash under text along a line, from `col` and `width` wide, in a row
whose top is at `y`: as tall as the text, the tails of its letters
included. -/
def washed (col width : Nat) (color : UInt32) (y : Int32 := 0) : Scene :=
  .fill (x col - 2) (y + textTop) (px width + 4) (px textHeight) color

/-- A ring round text along a line: round the text's whole height and 2
pixels more each way, as the Rust version's highlights are (its
`highlight_outline`). That's taller than the row by a few pixels, which
are drawn under the lines next to it. -/
def ringed (col width : Nat) (thick : Int32) (color : UInt32) (y : Int32 := 0) : Scene :=
  .ring (x col - 4) (y + textTop - 2) (px width + 8) (px textHeight + 4) 4 thick color

/-- As much of the start of a text as fits a width. -/
def fitting (width : Nat) (text : String) : String :=
  let rec go : Nat → String
    | 0 => ""
    | n + 1 => if wide (text.take (n + 1)).toString ≤ width then (text.take (n + 1)).toString else go n
  if wide text ≤ width then text else go text.length

/-- Where a caret stands in a span's text, by how many characters are
before it: in pixels from the span's left. -/
def caretsOf (s : Span) : Nat → Nat :=
  let carets := s.font.carets textSize s.text
  fun i => s.pad + carets.getD (min i (carets.size - 1)) 0

/-- Where a line's spans that `which` picks reach, from the first to the
last: where that starts along the line, and how wide it is, `least` at
least. -/
def extent (placed : List (Nat × Span)) (which : Span → Bool) (least : Nat) : Option (Nat × Nat) :=
  match placed.filter fun p => which p.2 with
  | [] => none
  | first :: rest =>
    let stop := (first :: rest).foldl (fun acc p => max acc (p.1 + measure.width p.2)) first.1
    some (first.1, max least (stop - first.1))

/-- A line's spans that `which` picks, as one wash from the first to the
last; or, with `ringed`, as their bounds' outline. -/
def span (placed : List (Nat × Span)) (which : Span → Bool) (least : Nat) (color : UInt32) (ringed : Bool := false) :
    List Scene :=
  match extent placed which least with
  | none => []
  | some (col, width) =>
    if ringed then [Editor.ringed col width 2 color] else [washed col width color]

/-- One line, as a row's parts, from the row's top left: what an
evaluation's error is about on red, the text, an outline for each empty
frame, as tall as the text, and a target on each span that shows
something, tagged with where the span is in the line. -/
def lineParts (line : Line) : List Scene :=
  let placed := line.placed
  let errors := span placed (fun s => (s.occ.map (·.failed)).getD false) 0 mistaken
  let texts := placed.filterMap fun (col, s) =>
    if s.text.trimAscii.isEmpty then none
    else some (Scene.label (x (col + s.pad)) textTop s.font textSize (color s.face) s.text)
  let frames := placed.filterMap fun (col, s) =>
    if s.frame then some (Scene.ring (x col) textTop (px (measure.width s)) (px textHeight) 4 1 (color .dim))
    else none
  let targets := placed.zipIdx.filterMap fun ((col, s), i) =>
    if s.occ.isSome && s.shown then
      some (Scene.target (x col) 0 (px (measure.width s)) (px Model.lineHeight) (i + 1).toUInt32)
    else none
  errors ++ texts ++ frames ++ targets

/-- What's washed over the lines: where the selection is, the text being
typed there with its caret and where what's selected of it is anchored,
and the cell it's on. -/
structure Paint where
  selection : Option (Path × Stage)
  typing : Option Deui.Field
  marked : Option CellId
  deriving DecidableEq

def paint (m : Model) : Paint :=
  ⟨m.selection.map fun sel => (sel.path, sel.stage),
    m.selection.bind fun sel => sel.editing.map (m.typedIn sel), m.selectedCell⟩

/-- Whether a span shows what the pointer is on, given the occurrence
there: a label is itself, apart from what it labels; anything else is what
a press there would select. -/
def hovered (h : Occ) (s : Span) : Bool :=
  match s.occ with
  | some o =>
    if h.kind == .label then o.kind == .label && o.path == h.path
    else (Model.selectionOf h).any fun sel => Display.covers sel o
  | none => false

/-- The occurrence the pointer is on, found among the lines the window
shows by where the pointer is, and whether it shows on more than one of
them. None while a menu or a prompt is up or the pointer is dragging
through a text, none where a press would select nothing, and none on what's
selected already. It's worked out from where the pointer is each time, and
not kept: scrolled or edited under a pointer that hasn't moved, the lines
say what it's on now. -/
def hoverAt (m : Model) (rows : List (Placed Line)) : Option (Occ × Bool) :=
  if m.menu.isSome || m.prompt.isSome || m.drag.isSome then none
  else
    m.pointer.bind fun (px_, py) =>
      (rows.find? fun r => r.top ≤ (py : Int) && (py : Int) < r.top + Model.lineHeight).bind fun r =>
        (r.row.placed.find? fun (col, s) =>
            s.occ.isSome && s.shown && Model.margin + col ≤ px_ &&
              px_ < Model.margin + col + measure.width s).bind fun (_, s) =>
          s.occ.bind fun o =>
            (Model.selectionOf o).bind fun sel =>
              let selected := o.kind != .label &&
                m.selection.any fun now => now.path == sel.path && now.stage == sel.stage
              if selected then none
              else some (o, (rows.filter fun r => r.row.cells.any (hovered o)).length > 1)

/-- A mark the pointer makes on one of the window's lines: a wash of what
it's on, a ring round that, or a fainter wash of another place the cell
it's on is. -/
inductive HoverKind where
  | wash | ring | alike
  deriving DecidableEq

/-- A mark, where it is in the window: the line's top, and from where
along the line, how wide. -/
structure HoverMark where
  top : Int
  col : Nat
  width : Nat
  kind : HoverKind
  deriving DecidableEq

def HoverMark.scene (k : HoverMark) : Scene :=
  let y := Int32.ofInt k.top
  match k.kind with
  | .wash => washed k.col k.width hoverWash y
  | .ring => ringed k.col k.width 1 hoverRing y
  | .alike => washed k.col k.width hoverSame y

/-- The marks of what the pointer is on, over the lines the window shows:
on one line, washed and ringed; on several, washed only, as a selection of
several is. And where it's on a cell, the other places that cell is, but
for the selection's own and its marks. -/
def hoverMarks (m : Model) (rows : List (Placed Line)) : List HoverMark :=
  match hoverAt m rows with
  | none => []
  | some (h, block) =>
    let marked := m.selectedCell
    let selected (s : Span) : Bool :=
      match m.selection, s.occ with
      | some sel, some o => Display.covers sel o
      | _, _ => false
    rows.flatMap fun r =>
      if !(r.row.cells.any fun s => hovered h s || (h.cell.isSome && (s.occ.bind (·.cell)) == h.cell)) then []
      else
        let placed := r.row.placed
        let alike := placed.filterMap fun (col, s) =>
          match s.occ with
          | some o =>
            if !hovered h s && !selected s && !s.text.isEmpty && (o.kind == .value || o.kind == .label) &&
                h.cell.isSome && o.cell == h.cell && o.cell != marked then
              some (⟨r.top, col, measure.width s, .alike⟩ : HoverMark)
            else none
          | none => none
        let own : List HoverMark := match extent placed (hovered h) 8 with
          | some (col, width) => ⟨r.top, col, width, .wash⟩ :: (if block then [] else [⟨r.top, col, width, .ring⟩])
          | none => []
        alike ++ own

/-- The caret in a line's text, and what's selected of the text on a wash
under it: drawn over the span that shows the text (`Line.textSpan`), by
where HarfBuzz stands the carets in it. -/
def caretParts (line : Line) (path : Path) (f : Deui.Field) : List Scene :=
  match line.textSpan path f.text with
  | some (col, s) =>
    let at_ := caretsOf s
    (if f.selecting then
        [Scene.fill (x (col + at_ f.lo)) textTop (px (at_ f.hi - at_ f.lo)) (px textHeight) picked]
      else []) ++
      [Scene.fill (x (col + at_ f.caret) - 1) textTop 2 (px textHeight) accent]
  | none => []

/-- A line's washes: the selection's, and a mark on the other places the
selected cell is. A value selected whole is washed. Where there's a caret,
the caret is the selection, and what's selected is what's selected of the
text: the text's bounds are outlined, to show where it ends, and not
washed, as the Rust version's are. The caret is drawn here, and not with
the line's text: moved, it draws this again, and lays nothing out. -/
def washParts (p : Paint) (line : Line) : List Scene :=
  if p.selection.isNone && p.marked.isNone then []
  else
    let placed := line.placed
    let selected (s : Span) : Bool :=
      match p.selection, s.occ with
      | some (path, stage), some o => Display.covers { path, stage } o
      | _, _ => false
    let others := placed.filterMap fun (col, s) =>
      match s.occ with
      | some o =>
        if !selected s && !s.text.isEmpty && (o.kind == .value || o.kind == .label) && o.cell.isSome &&
            o.cell == p.marked then
          some (washed col (measure.width s) same)
        else none
      | none => none
    let typed := match p.selection, p.typing with
      | some (path, _), some f => caretParts line path f
      | _, _ => []
    others ++ span placed selected 8 (if p.typing.isSome then accent else wash) p.typing.isSome ++ typed

/-! ## The view -/

def rowHeight (_ : Line) : Nat := Model.lineHeight

def rowScene (line : Line) : Scene := .group 0 0 (lineParts line)

def washScene (p : Paint) (line : Line) : Scene := .group 0 0 (washParts p line)

/-- The editor's state is the model, edited by what changed: something the
view reads, or the rest. -/
abbrev edits : EditStructure := ⟨Model, Model.Edit, Model.Edit.apply⟩

/-- What the view reads of a state that changes were made to is those
changes made to what it read. -/
theorem read_changes (cs : List Change) (s : Model) :
    (run edits (cs.map .change) s).toRead = cs.foldl (fun r c => c.read r) s.toRead := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih => exact ih (c.apply s)

/-- A model's edits say all that a handler did to it. Made to the state
the model was taken up from, they give the model, whole: nothing the
handler changed is left out of them, and nothing's in them it didn't do.
What the view reads can't differ, since a model holds the proof that it's
what was read at the start with the changes noted made to it
(`Model.noted`); and the rest is sent as it is. -/
theorem emitted_all (s m : Model) (h : m.base = s.toRead) : run edits m.emitted s = m.taken := by
  show run edits (m.log.reverse.map Model.Edit.change ++ [.rest m.taken]) s = _
  rw [run_append]
  have read : (run edits (m.log.reverse.map .change) s).toRead = m.toRead := by
    rw [read_changes, List.foldl_reverse, ← h]
    exact m.noted.symm
  show ({ m.taken with toRead := (run edits (m.log.reverse.map .change) s).toRead, log := [],
                       base := (run edits (m.log.reverse.map .change) s).toRead, noted := rfl } : Model) = m.taken
  simp only [read]
  rfl

/-- And a model taken up was taken up from itself: what a handler is
given, changed by `change`, a step, or by setting the rest, keeps where it
started, so its edits say all it did (`emitted_all`). -/
theorem taken_base (s : Model) : s.taken.base = s.toRead := rfl

/-- A table of definitions. -/
abbrev Cells := Std.ExtTreeMap CellId Value

abbrev cellsEdits : EditStructure := ⟨Cells, Model.CellsEdit, Model.CellsEdit.apply⟩

/-- What every part is drawn under: what of the editor's state is drawn,
and the definitions, edited by which were written. -/
abbrev Under : EditStructure := prod (latest Display.Seen) (runs cellsEdits)

/-- A line's edits: it's replaced. -/
abbrev LineEdits : EditStructure := whole (plain Line)

/-- A part's lines, edited as a list. -/
abbrev PartLines : EditStructure := runs (Lists.editStructure LineEdits)

/-- The model; what the parts are drawn under; and the document's parts,
edited by which were: what the model's edits say, sorted by what they're
asked of. -/
abbrev Source : EditStructure := prod (latest Model) (prod Under (runs (Lists.editStructure Entries.Parts)))

/-- The parts' edits for a run of the model's, each from the model before it. -/
def source.parts (m : Model) : List Model.Edit → List (Lists.Edit.of Entries.Parts)
  | [] => []
  | e :: t => Entries.edits m e ++ source.parts (e.apply m) t

def source : Inc (runs edits) Source :=
  ⟨fun m => (m, (m.seen, m.doc.cells), Display.entries m.doc.root),
   fun m es => (run edits es m, ((run edits es m).seen, es.flatMap Model.Edit.cells?), source.parts m es)⟩

theorem source_ok : source.ok := by
  intro m es
  have cells : ∀ (es : List Model.Edit) (m : Model),
      run cellsEdits (es.flatMap Model.Edit.cells?) m.doc.cells = (run edits es m).doc.cells := by
    intro es
    induction es with
    | nil => intro m; rfl
    | cons e t ih =>
      intro m
      show run cellsEdits (e.cells? ++ t.flatMap Model.Edit.cells?) m.doc.cells = _
      rw [run_append]
      have step : run cellsEdits e.cells? m.doc.cells = (Model.Edit.apply e m).doc.cells := by
        cases e with
        | rest _ => rfl
        | change c =>
          cases c with
          | write l w =>
            obtain ⟨start, steps⟩ := l
            cases start <;> cases steps <;> rfl
          | _ => rfl
      rw [step]
      exact ih _
  have parts : ∀ (es : List Model.Edit) (m : Model),
      Lists.patch Entries.Parts (source.parts m es) (Display.entries m.doc.root) =
        Display.entries (run edits es m).doc.root := by
    intro es
    induction es with
    | nil => intro m; rfl
    | cons e t ih =>
      intro m
      have step : run (Lists.editStructure Entries.Parts) (Entries.edits m e) (Display.entries m.doc.root) =
          Display.entries (e.apply m).doc.root := Entries.edits_ok m e
      exact (run_append (Lists.editStructure Entries.Parts) _ _ _).trans
        ((congrArg (run (Lists.editStructure Entries.Parts) _) step).trans (ih _))
  show ((run edits es m, ((run edits es m).seen, run cellsEdits (es.flatMap Model.Edit.cells?) m.doc.cells),
      Lists.patch Entries.Parts (source.parts m es) (Display.entries m.doc.root)) :
        Model × (Display.Seen × Cells) × List Display.Entry) =
    (run edits es m, ((run edits es m).seen, (run edits es m).doc.cells), Display.entries (run edits es m).doc.root)
  rw [cells, parts]

/-! ### A part -/

/-- A part's lines, by derivative (`Progred/Derived/`): its value as a
tree, each node's own doc, the layout, the rows. -/
def part : Cached (prod Under Entries.Parts) PartLines := Derived.part

theorem part_ok : part.ok := Derived.part_ok

/-- What a part gives from nothing is its lines. -/
theorem part_lines (seen : Display.Seen) (cells : Cells) (entry : Display.Entry) :
    (part.f ((seen, cells), entry)).1 = Derived.partLines seen cells entry := rfl

/-! ### The parts -/

/-- The model, and the document laid out: each part's lines. -/
abbrev Laid : EditStructure := prod (latest Model) (runs (Lists.editStructure PartLines))

/-- An edit of what the parts are drawn under that changes nothing. -/
def idle (u : Display.Seen × Cells) : Display.Seen × List Model.CellsEdit := (u.1, [])

/-- Whether an edit of what the parts are drawn under changes nothing of
it: then no part is asked. -/
def quiet (u : Display.Seen × Cells) (d : Display.Seen × List Model.CellsEdit) : Bool :=
  Display.still u.1 d.1 && d.2.isEmpty

/-- The document laid out, as an incremental function of the model: each
part is given the edits, and makes of them what it's sensitive to. -/
def layout : Cached (runs edits) Laid :=
  compose (cached source) (Cached.second (Lists.mapUnder part idle quiet))

theorem layout_ok : layout.ok :=
  compose_ok _ _ (cached_ok _ source_ok)
    (Cached.second_ok _ (Lists.mapUnder_ok part idle quiet part_ok (fun _ => rfl)
      (fun u d h x => by
        obtain ⟨seen, cells⟩ := u
        obtain ⟨seen', ces⟩ := d
        simp only [quiet, Bool.and_eq_true, List.isEmpty_iff] at h
        obtain ⟨hs, hc⟩ := h
        have e := Display.eq_of_still seen seen' hs
        subst hc
        show part.f ((seen', cells), x) = part.f ((seen, cells), x)
        rw [e])))

/-- How far the lines' top is above the window's top: they start under
the menu bar. -/
def offset (m : Model) : Int := (m.scroll : Int) - (Model.bar + Model.margin)

/-- The model, and the lines of the document's parts, joined. -/
abbrev Lines : EditStructure := prod (latest Model) (runs (Lists.editStructure LineEdits))

/-- The parts' lines, joined: a line of a part edited is that line of the
whole edited. -/
def lines : Cached Laid Lines := Cached.second (cached (Lists.join LineEdits))

theorem lines_ok : lines.ok := Cached.second_ok _ (cached_ok _ (Lists.join_ok LineEdits))

/-- The lines, at the scroll offset. -/
def placedRows : Inc Lines (runs (Lists.Scrolled.At.edits LineEdits)) :=
  Lists.Scrolled.At.inc LineEdits (Inc.onSecond Inc.identity) (fun (a : Model × List Line) => offset a.1)

/-- The model, and the lines a window shows, placed. -/
abbrev Visible : EditStructure := prod (latest Model) (runs (Drawing.editStructure Line))

/-- The lines a window of a height shows. -/
def visible (height : Nat) : Cached Lines Visible :=
  Cached.carrying (fun (m : Model) => m)
    (compose (cached placedRows)
      (compose (Lists.Scrolled.anchored LineEdits rowHeight)
        (cached (Lists.Scrolled.view.inc LineEdits rowHeight height))))

theorem visible_ok (height : Nat) : (visible height).ok :=
  Cached.carrying_ok _ _
    (compose_ok _ _ (cached_ok _ (Lists.Scrolled.At.inc_ok _ _ _ (Inc.onSecond_ok _ Inc.identity_ok)))
      (compose_ok _ _ (Lists.Scrolled.anchored_ok _ _) (cached_ok _ (Lists.Scrolled.view_inc_ok _ _ _))))

/-- The lines' text, each a row of the scene. -/
def textLayer : Cached Visible (runs sceneEdits) := cached (Inc.onSecond (Drawing.inc rowScene))

/-- The lines' washes for a selection, under their text; with nothing
selected, nothing. -/
def washes (p : Paint) : Cached Visible (runs sceneEdits) :=
  if p.selection.isNone && p.marked.isNone then still (.group 0 0 [])
  else cached (Inc.onSecond (Drawing.inc (washScene p)))

theorem washes_ok (p : Paint) : (washes p).ok := by
  unfold washes
  split
  · exact still_ok _
  · exact cached_ok _ (Inc.onSecond_ok _ (Drawing.inc_ok (washScene p)))

/-- The lines' washes, under their text: drawn again when the selection
moves, and else following the lines as the text does. -/
def washLayer : Cached Visible (runs sceneEdits) :=
  keyed (fun (a : Model × List (Placed Line)) => paint a.1) washes

/-- What the pointer is on, marked under the washes: a few rectangles,
drawn again when they'd be different ones, by the pointer moving onto
something else or the lines moving under it, and at no other time. The
marks are worked out from where the pointer is and the lines the window
shows; what the pointer is on is kept nowhere. -/
def hoverLayer : Cached Visible (runs sceneEdits) :=
  keyed (fun (a : Model × List (Placed Line)) => hoverMarks a.1 a.2)
    fun marks => still (.group 0 0 (marks.map (·.scene)))

/-- How many lines an edit changes before the window's lines are worked
out afresh, not edit by edit: an edit that large costs more that way. -/
def manyLines : Nat := 64

/-- How many lines an edit of the parts changes. -/
def changed : List (Lists.Edit.of PartLines) → Nat
  | [] => 0
  | .update _ es :: rest => es.length + changed rest
  | .insert _ lines :: rest => lines.length + changed rest
  | .delete _ :: rest => manyLines + changed rest

/-- The window's lines, whatever its height: a new height shows them anew,
and so does an edit of many lines at once. -/
def rowsLayer : Cached Laid (runs sceneEdits) :=
  keyed (fun (a : Model × List (List Line)) => a.1.height)
    (fun height => compose lines (compose (visible height) (layers (layers hoverLayer washLayer) textLayer)))
    (fun _ (d : Model × List (Lists.Edit.of PartLines)) => decide (changed d.2 > manyLines))

theorem rowsLayer_ok : rowsLayer.ok :=
  keyed_ok _ _ _ fun height =>
    compose_ok _ _ lines_ok
      (compose_ok _ _ (visible_ok height)
        (layers_ok _ _ (layers_ok _ _ (keyed_ok _ _ _ fun _ => still_ok _) (keyed_ok _ _ _ washes_ok))
          (cached_ok _ (Inc.onSecond_ok _ (Drawing.inc_ok rowScene)))))

/-- The span that shows the text being typed, with its line and where it
starts along it. It's on the line the selection starts on. -/
def typingSpan (m : Model) (l : Model.Layout) : Option (Nat × Nat × Span) :=
  m.selection.bind fun sel => sel.editing.bind fun e =>
    (l.here m).bind fun (b, here) =>
      (l.parts[b]?).bind fun lines =>
        (lines[here.line]?).bind fun line =>
          (line.textSpan sel.path (m.typedIn sel e).text).map fun (col, s) => (l.lineOf b + here.line, col, s)

/-- Where the caret is: its line and column. It's on the line the
selection starts on. -/
def caretAt (m : Model) (l : Model.Layout) : Option (Nat × Nat) :=
  (typingSpan m l).bind fun (line, col, s) =>
    m.selection.bind fun sel => sel.editing.map fun e => (line, col + caretsOf s (m.typedIn sel e).caret)

/-- The card of offers, under the caret: up to 8, the chosen one marked. -/
def offersCard (m : Model) (l : Model.Layout) : List Scene :=
  match m.selection.bind (·.editing) with
  | some e =>
    let offers := if e.picker then Model.offers m else []
    if offers.isEmpty then []
    else match caretAt m l with
      | some (line, col) =>
        let from_ := if e.choice ≥ 8 then e.choice - 7 else 0
        let shown := (offers.drop from_).take 8
        let name (o : Model.Offer) : String := if o.isNew then "new " ++ o.text else o.text
        let width := shown.foldl (fun acc o => max acc (wide (name o) + wide o.detail + 40)) 220
        let top := px (Model.bar + Model.margin + (line + 1) * Model.lineHeight) - px m.scroll
        let rows := (List.range shown.length).zip shown |>.flatMap fun (i, o) =>
          let y := px (i * Model.lineHeight)
          let index := from_ + i
          (if index == e.choice then [Scene.fill 0 y (px width) (px Model.lineHeight) chosen] else []) ++
            [words 8 (y + textTop) (color (if o.isNew then .dim else .ink)) (name o),
             words (px width - px (wide o.detail + 8)) (y + textTop) (color .dim) o.detail,
             .target 0 y (px width) (px Model.lineHeight) (Model.offerTag + index.toUInt32)]
        [.group (x col) top
          ([Scene.fill (-1) (-1) (px width + 2) (px (shown.length * Model.lineHeight) + 2) (color .delimiter),
            .fill 0 0 (px width) (px (shown.length * Model.lineHeight)) card] ++ rows)]
      | none => []
  | none => []

/-- The card of offers, drawn again whenever anything changes: it's small. -/
def cardLayer : Cached Laid (runs sceneEdits) :=
  Redraw.redraw (ca := Laid) fun (a : Model × List (List Line)) => offersCard a.1 ⟨a.2⟩

/-! ### The menu bar -/

def barColor : UInt32 := 0xF1F4F9

/-- What the menu bar is drawn from: the window's width, the menu that's
open with the entry the pointer or the keys are on, which of its commands
can be done, and the document's file, by its name, with whether the
document differs from it. -/
structure MenuShown where
  width : Nat
  opened : Option (Nat × Option Nat)
  enabled : List Bool
  name : String
  dirty : Bool
  deriving DecidableEq

/-- A file's name, without the folders it's in. -/
def nameOf (file : String) : String := (file.splitOn "/").getLastD file

def menuShown (m : Model) : MenuShown :=
  ⟨m.width, m.menu, match m.menu with
    | some (menu, _) => Model.menuEnabled m menu
    | none => [],
   (m.file.map nameOf).getD "untitled", m.dirty⟩

/-- A heading's width, and where each heading starts. -/
def headingWidth (menu : Menu) : Nat := wide menu.label + 18

def headingAt (i : Nat) : Nat := ((Menu.all.take i).map headingWidth).foldl (· + ·) 4

/-- An open menu: a card under its heading, a row for each command with
its key at the right, the one the pointer or the keys are on marked, those
that can't be done dimmed and without a target, and a line between
groups. -/
def menuCard (menu : Menu) (cursor : Option Nat) (enabled : List Bool) : List Scene :=
  let width := px ((menu.commands.map fun c => wide c.label + wide c.shortcutLabel + 52).foldl max 140)
  let gap : Nat := 9
  -- Each entry's top, and its place among the commands.
  let rows := menu.entries.foldl (fun (acc : List (Menu.Entry × Nat × Nat) × Nat × Nat) e =>
    match e with
    | .command _ => (acc.1 ++ [(e, acc.2.1, acc.2.2)], acc.2.1 + Model.lineHeight, acc.2.2 + 1)
    | .separator => (acc.1 ++ [(e, acc.2.1, acc.2.2)], acc.2.1 + gap, acc.2.2)) ([], 4, 0)
  let height := px (rows.2.1 + 4)
  [Scene.fill (-1) (-1) (width + 2) (height + 2) (color .delimiter),
   .fill 0 0 width height card,
   .target (-1) (-1) (width + 2) (height + 2) (Menu.tag + Menu.popupTag.toUInt32)] ++
    rows.1.flatMap fun (e, top, k) =>
      let y := px top
      match e with
      | .separator => [Scene.fill 6 (y + 4) (width - 12) 1 (color .delimiter)]
      | .command c =>
        let can := enabled.getD k false
        (if cursor == some k && can then [Scene.fill 2 y (width - 4) (px Model.lineHeight) chosen] else []) ++
          [words 10 (y + textTop) (color (if can then .ink else .delimiter)) c.label,
           words (width - px (wide c.shortcutLabel + 10)) (y + textTop) (color (if can then .dim else .delimiter))
             c.shortcutLabel] ++
          (if can then [Scene.target 0 y width (px Model.lineHeight) (Menu.tag + (Menu.entryTag + k).toUInt32)] else [])

/-- The menu bar, across the window's top, over the document: a heading
for each menu, and under the heading of the one that's open, its card. At
the right, the file's name, with a dot before it when the document has
changes that aren't saved. -/
def menuScene (s : MenuShown) : Scene :=
  let nameAt := s.width - min s.width (wide s.name + 14)
  let name :=
    if nameAt < headingAt Menu.all.length + 28 then []
    else
      (if s.dirty then [Scene.fill (px nameAt - 14) 10 7 7 (color .dim)] else []) ++
        [words (px nameAt) (centred Model.bar) (color .dim) s.name]
  let headings := (List.range Menu.all.length).zip Menu.all |>.flatMap fun (i, menu) =>
    let x := px (headingAt i)
    let w := px (headingWidth menu)
    (if s.opened.map (·.1) == some i then [Scene.fill x 2 w (px Model.bar - 5) chosen] else []) ++
      [words (x + 9) (centred Model.bar) (color .ink) menu.label,
       .target x 0 w (px Model.bar) (Menu.tag + i.toUInt32)]
  let opened := match s.opened with
    | some (i, cursor) =>
      match Menu.all[i]? with
      | some menu => [Scene.group (px (headingAt i)) (px Model.bar) (menuCard menu cursor s.enabled)]
      | none => []
    | none => []
  .group 0 0
    ([Scene.fill 0 0 (px s.width) (px Model.bar) barColor,
      .fill 0 (px Model.bar - 1) (px s.width) 1 (color .delimiter),
      .target 0 0 (px s.width) (px Model.bar) (Menu.tag + Menu.barTag.toUInt32)] ++ name ++ headings ++ opened)

/-- The menu bar, drawn again when what it's drawn from changes, and
otherwise left as it is. -/
def menuLayer : Cached Laid (runs sceneEdits) :=
  keyed (fun (a : Model × List (List Line)) => menuShown a.1) fun s => still (menuScene s)

/-! ### A prompt -/

/-- What a prompt is drawn from: the window's width, and what's asked. -/
structure PromptShown where
  width : Nat
  prompt : Option Prompt
  deriving DecidableEq

/-- A button, by its top left: its name on a card, and a target. The one
that Return takes is marked. -/
def button (x_ y : Nat) (label : String) (tag : Nat) (main : Bool) : List Scene :=
  let w := px (wide label + 24)
  let h := px (Model.lineHeight + 4)
  [Scene.fill (px x_ - 1) (px y - 1) (w + 2) (h + 2) (color .delimiter),
   .fill (px x_) (px y) w h (if main then chosen else paper),
   words (px (x_ + 12)) (px y + centred (Model.lineHeight + 4)) (color .ink) label,
   .target (px x_) (px y) w h (Prompt.tag + tag.toUInt32)]

/-- A prompt's card in a window: how wide it is, and where its left is. -/
def cardSpan (width : Nat) : Nat × Nat :=
  let w := min 620 (width - 2 * Model.margin)
  (w, (width - w) / 2)

/-- What's inside a prompt's card stands in from its sides by this. -/
def cardPad : Nat := 14

/-- The path a prompt is asking for, in a card `w` wide: where its carets
stand, the character the stretch that's shown starts at, which is where
what's before the caret first fits, and the room there is to show it in. -/
def pathStretch (w : Nat) (typed : Deui.Field) : Array Nat × Nat × Nat :=
  let room := w - 2 * cardPad - 12
  let carets := Deui.Font.sans.carets textSize typed.text
  let at_ (i : Nat) : Nat := carets.getD (min i (carets.size - 1)) 0
  (carets, ((List.range (typed.caret + 1)).find? fun i => at_ typed.caret - at_ i ≤ room).getD typed.caret, room)

/-- Where a point `x` across the window is along the whole of the path a
prompt is asking for, with where its carets stand. -/
def pathAlong (width : Nat) (typed : Deui.Field) (x : Nat) : Array Nat × Nat :=
  let (w, left) := cardSpan width
  let (carets, from_, _) := pathStretch w typed
  (carets, x - (left + cardPad + 5) + carets.getD (min from_ (carets.size - 1)) 0)

/-- A prompt's card, under the menu bar and across the window's middle;
none, for what the platform is asking in a dialog of its own. A path's has
what it's for, the path typed so far with the caret in it,
what went wrong with the last one given, and its two buttons; one that
asks whether to lose changes has the question and its two. A path longer
than the card shows the stretch the caret is in. -/
def promptScene (s : PromptShown) : Scene :=
  match s.prompt with
  | none => .group 0 0 []
  | some p =>
    let (w, left) := cardSpan s.width
    let top := Model.bar + 48
    let pad := cardPad
    let frame (h : Nat) (inside : List Scene) : Scene :=
      .group (px left) (px top)
        ([Scene.fill (-1) (-1) (px w + 2) (px h + 2) (color .delimiter), .fill 0 0 (px w) (px h) card] ++ inside)
    -- The two buttons, at the card's right: the one that goes on, then Cancel.
    let buttons (y : Nat) (accept : String) : List Scene :=
      let cancelAt := w - pad - (wide "Cancel" + 24)
      let acceptAt := cancelAt - 10 - (wide accept + 24)
      button acceptAt y accept Prompt.acceptTag true ++ button cancelAt y "Cancel" Prompt.cancelTag false
    match p with
    | .path saving typed problem =>
      let (carets, from_, room) := pathStretch w typed
      let at_ (i : Nat) : Nat := carets.getD (min i (carets.size - 1)) 0
      let within (i : Nat) : Nat := min room (at_ i - at_ from_)
      let shown := fitting room (typed.text.drop from_).toString
      let field := 36
      let inField := centred (Model.lineHeight + 6)
      frame 138
        ([words (px pad) 10 (color .ink) (if saving then "Save the document as" else "Open a file"),
          .fill (px pad - 1) (px field - 1) (px (w - 2 * pad) + 2) (px (Model.lineHeight + 6) + 2) (color .delimiter),
          .fill (px pad) (px field) (px (w - 2 * pad)) (px (Model.lineHeight + 6)) paper,
          .fill (px (pad + 5 + within typed.lo)) (px field + inField) (px (within typed.hi - within typed.lo))
            (px textHeight) picked,
          words (px (pad + 5)) (px field + inField) (color .ink) shown,
          .fill (px (pad + 4 + within typed.caret)) (px field + inField) 2 (px textHeight) accent,
          .target (px pad) (px field) (px (w - 2 * pad)) (px (Model.lineHeight + 6))
            (Prompt.tag + Prompt.fieldTag.toUInt32)] ++
          (match problem with
            | some e => [words (px pad) (px (field + Model.lineHeight + 12)) (color .error) (fitting (w - 2 * pad) e)]
            | none => []) ++
          buttons 98 (if saving then "Save" else "Open"))
    | .discard _ true =>
      frame 86
        ([words (px pad) 12 (color .ink) "Discard the changes that aren't saved?"] ++
          buttons 46 "Discard")
    -- Asked by the platform, in its own box or dialog: nothing's drawn here.
    | .discard _ false | .file _ _ _ => .group 0 0 []

/-- A prompt, drawn again when what's asked changes, and otherwise left as
it is. -/
def promptLayer : Cached Laid (runs sceneEdits) :=
  keyed (fun (a : Model × List (List Line)) => (⟨a.1.width, a.1.prompt⟩ : PromptShown)) fun s => still (promptScene s)

/-- The view: the document laid out, its window's lines, the card over
them, the menu bar over those, and a prompt over all. -/
def view : Cached (runs edits) (runs sceneEdits) :=
  compose layout (layers rowsLayer (layers cardLayer (layers menuLayer promptLayer)))

/-- The view's derivative is correct: its scene edits take the scene on
screen to the view of the edited model. -/
theorem view_ok : view.ok :=
  compose_ok _ _ layout_ok
    (layers_ok _ _ rowsLayer_ok
      (layers_ok _ _ (Redraw.redraw_ok _)
        (layers_ok _ _ (keyed_ok _ _ _ fun _ => still_ok _) (keyed_ok _ _ _ fun _ => still_ok _))))

/-! ## What the view keeps -/

/-- The model and its layout, as the view keeps them. -/
def laidOf (c : view.Cache) : Model × List (List Line) :=
  let kept : layout.Cache × (rowsLayer.Cache × (((Model × List (List Line)) × Nat) × (menuLayer.Cache × promptLayer.Cache))) := c
  kept.2.2.1.1

/-- The layout of the model an edit is passing through, from what the view
keeps for the one it began from: the edits the model has come to so far
are run through the layout's derivative, and only what they touch is laid
out. -/
def relaid (c : view.Cache) (m : Model) : Model.Layout :=
  let kept : layout.Cache × (rowsLayer.Cache × (((Model × List (List Line)) × Nat) × (menuLayer.Cache × promptLayer.Cache))) := c
  let made : (Model × List (Lists.Edit.of PartLines)) × layout.Cache := layout.df kept.1 m.emitted
  ⟨Lists.patch PartLines made.1.2 kept.2.2.1.1.2⟩

/-- What the view keeps for a model is the model and its layout. -/
theorem laidOf_view (m : Model) : laidOf (view.f m).2 = (m, Derived.docLines m.doc m.seen) := by
  show (m, (Display.entries m.doc.root).map fun x => (part.f ((m.seen, m.doc.cells), x)).1) = _
  rfl

/-- And the layout it gives of a model passing through is the layout of the
model those edits make, as if worked out from nothing. -/
theorem relaid_view (m m' : Model) : relaid (view.f m).2 m' = Model.Layout.of (run edits m'.emitted m) := by
  have h := congrArg (fun r => r.1.2) (layout_ok m m'.emitted)
  have e := laidOf_view (run edits m'.emitted m)
  have e2 : (layout.f (run edits m'.emitted m)).1.2 = Derived.docLines (run edits m'.emitted m).doc
      (run edits m'.emitted m).seen := congrArg Prod.snd e
  exact congrArg (fun ps : List (List Line) => (⟨ps⟩ : Model.Layout)) (h.trans e2)

/-! ## Events -/

/-- What a click does: on an offer, takes it; on a span, selects the
occurrence it shows, found by the line it's on and where it is in it. -/
def clicked (l : Model.Layout) (m : Model) (h : Hit) (at_ : Nat) (clicks mods : UInt32) : Model :=
  if h.tag ≥ Model.offerTag then Model.clickedOffer m (h.tag - Model.offerTag).toNat
  else
    match h.path with
    | 0 :: 0 :: 1 :: row :: _ =>
      -- The window's first row is the line the scroll offset falls in.
      let first := (offset m).toNat / Model.lineHeight
      match l.lineAt (first + row) with
      | some (lines, i) =>
        -- The span pressed, among its line's; a press on a line of text
        -- is the text's.
        match lines[i]? with
        | some line =>
          match (line.placed[h.tag.toNat - 1]?).bind (·.2.occ) with
          | some o =>
            if h.tag == 0 then m
            else
              -- With the command key, the value pressed is picked into the
              -- place that's open for one; with none open, it's a press.
              let command := App.Mods.has mods App.Mods.super || App.Mods.has mods App.Mods.control
              match (if command then (Model.pickAt m o).bind (Model.picked m) else none) with
              | some made => made
              | none => (Model.pressedText m line o (at_ - Model.margin) clicks mods).getD (m.select o)
          | none => m
        | none => m
      | none => m
    | _ => m

/-- What an event does while a prompt is asking: the keys and what's typed
are the prompt's, a press is on one of its buttons or does nothing, and
the window can still be resized. -/
def asked (m : Model) (p : Prompt) (scene : Scene) : App.Event → Option Model
  | .text t => some (Model.promptTyped m t)
  | .key code true mods => some (Model.promptKey m p code mods)
  | .press px_ py 0 true clicks mods =>
    (scene.hit (App.coordinate px_) (App.coordinate py)).bind fun h =>
      if h.tag == Prompt.tag + Prompt.fieldTag.toUInt32 then
        match p with
        | .path _ typed _ =>
          let (carets, x) := pathAlong m.width typed (App.coordinate px_).toNatClampNeg
          some (Model.promptFieldPressed m carets x clicks mods)
        | _ => none
      else if h.tag ≥ Prompt.tag then some (Model.promptPressed m p (h.tag - Prompt.tag).toNat)
      else none
  | .press _ _ 0 false _ _ => if m.drag.isSome then some { m with drag := none } else none
  | .move px_ _ =>
    match p with
    | .path _ typed _ =>
      let (carets, x) := pathAlong m.width typed (App.coordinate px_).toNatClampNeg
      Model.promptFieldDragged m carets x
    | _ => none
  | .resize w h => some (m.change (.size w.toNat h.toNat))
  | _ => none

/-- What an event does with no prompt asking. While a menu is open the keys
and the pointer are its own: a press off it closes it, and does nothing
else. -/
def unasked (here : Model.Layout) (laid : Model → Model.Layout) (m : Model) (scene : Scene) : App.Event → Option Model
  | .text t =>
    match m.menu with
    | some (menu, cursor) =>
      -- Space takes the entry, as Return does.
      if t == " " then cursor.map fun entry => Model.menuTaken (.ofLines laid) m menu entry else none
    | none => some { t.foldl (fun m c => Model.placed (.ofLines laid) m (m.typed c)) m with reveal := true }
  | .key code true mods =>
    match Model.menuKey (.ofLines laid) m code with
    | some made => some made
    | none => some { Model.key (.ofLines laid) m code mods with reveal := true }
  | .press px_ py 0 true clicks mods =>
    match scene.hit (App.coordinate px_) (App.coordinate py) with
    | some h =>
      if h.tag ≥ Menu.tag then some (Model.menuPressed (.ofLines laid) m (h.tag - Menu.tag).toNat)
      else if m.menu.isSome then some (Model.menuClosed m)
      else some (clicked here m h (App.coordinate px_).toNatClampNeg clicks mods)
    | .none => some (if m.menu.isSome then Model.menuClosed m else m.change (.select .none))
  | .press _ _ 0 false _ _ => if m.drag.isSome then some { m with drag := none } else none
  | .move px_ py =>
    -- Where the pointer is, while it's over the document: not on the bar,
    -- a menu or an offer. What it's on there is the view's to find.
    let hit := scene.hit (App.coordinate px_) (App.coordinate py)
    let pointer : Option (Nat × Nat) :=
      if hit.any fun h => h.tag ≥ Model.offerTag then none
      else some ((App.coordinate px_).toNatClampNeg, (App.coordinate py).toNatClampNeg)
    let still := pointer == m.pointer
    let m : Model := if still then m else { m with pointer }
    if m.drag.isSome then
      -- The pointer held down in the text being typed: what's selected
      -- follows it.
      ((typingSpan m here).bind fun (_, col, s) =>
        Model.draggedTo m s ((App.coordinate px_).toNatClampNeg - (Model.margin + col))) <|>
        (if still then none else some m)
    else if m.menu.isNone then (if still then none else some m)
    else
      let on := hit.bind fun h => if h.tag ≥ Menu.tag then some (h.tag - Menu.tag).toNat else none
      let moved := Model.menuMoved m on
      if moved.menu == m.menu && still then none else some moved
  | .leave => if m.pointer.isSome then some { m with pointer := none } else none
  | .scroll _ _ _ dy =>
    let lines := here.lineCount
    let all := lines * Model.lineHeight + 2 * Model.margin + Model.bar
    let most := all - min m.height all
    let step := 3 * Model.lineHeight
    some (m.change (.scroll (if dy > 0 then m.scroll - min m.scroll step else min most (m.scroll + step))))
  | .resize w h => some (m.change (.size w.toNat h.toNat))
  | _ => none

/-- What an event does to the model, given its layout, and the layout of
any model; nothing, for an event the editor doesn't answer. -/
def event (here : Model.Layout) (laid : Model → Model.Layout) (m : Model) (scene : Scene) (e : App.Event) :
    Option Model :=
  match m.prompt with
  | some p => asked m p scene e
  | none => unasked here laid m scene e

/-- A state whose selection isn't drawn, with the selection rested on the
nearest thing above it that is, in the layout of the state that makes; or,
if nothing above is drawn either, with nothing selected. -/
def landed (kept : view.Cache) (m : Model) (sel : Selection) : Model :=
  let rested := Model.restDrawn (.ofLines (relaid kept)) m.taken sel.path.dropLast
  if ((relaid kept rested).here (run edits rested.emitted m)).isSome then rested
  else m.taken.selecting none

/-- What follows a state's edits, from what the view keeps for it. A
selection that the layout doesn't draw is landed where it's drawn, and
scrolled to; and a selection an event asked to be revealed is scrolled to. -/
def settle (m : Model) (kept : view.Cache) : List Model.Edit :=
  let l : Model.Layout := ⟨(laidOf kept).2⟩
  match m.selection, l.here m with
  | some sel, none =>
    let found := landed kept m sel
    (Model.revealed (relaid kept found) { found with reveal := false }).emitted
  | _, at_ => if m.reveal then (Model.revealedAt l { m.taken with reveal := false } at_).emitted else []

def app : App.App edits where
  view := view
  respond m scene kept e :=
    match event ⟨(laidOf kept).2⟩ (relaid kept) m.taken scene e with
    | some made => (Model.caretIn made).emitted
    | none => []
  settle := settle

/-! ## The selection is always somewhere that's drawn -/

/-- What the layout reads of the state a model's edits make is what the
changes it noted make of it: the rest doesn't touch it. -/
theorem laidFrom_emitted (x s : Model) :
    (run edits x.emitted s).laidFrom = (run edits (x.log.reverse.map .change) s).laidFrom := by
  show (run edits (x.log.reverse.map Model.Edit.change ++ [.rest x.taken]) s).laidFrom = _
  rw [run_append]
  rfl

/-- Scrolling to the selection changes nothing the layout reads. -/
theorem laidFrom_revealedAt (l : Model.Layout) (x s : Model) (at_ : Option (Nat × Model.Spot)) :
    (run edits (Model.revealedAt l x at_).emitted s).laidFrom = (run edits x.emitted s).laidFrom := by
  have scrolled : ∀ n, (run edits (x.change (.scroll n)).emitted s).laidFrom = (run edits x.emitted s).laidFrom := by
    intro n
    rw [laidFrom_emitted, laidFrom_emitted]
    show (run edits ((Change.scroll n :: x.log).reverse.map Model.Edit.change) s).laidFrom = _
    rw [List.reverse_cons, List.map_append, run_append]
    rfl
  cases at_ with
  | none => rfl
  | some found =>
    obtain ⟨b, here⟩ := found
    show (run edits (Model.scrolledTo l x b here).emitted s).laidFrom = _
    unfold Model.scrolledTo
    dsimp only
    split
    · exact scrolled _
    · split
      · exact scrolled _
      · rfl

/-- A state landed has its selection somewhere drawn, or nothing selected. -/
theorem landed_grounded (s : Model) (sel : Selection) :
    (run edits (landed (view.f s).2 s sel).emitted s).grounded := by
  unfold landed
  dsimp only
  split
  · rename_i drawn
    rw [relaid_view] at drawn
    exact fun _ => drawn
  · intro some
    cases some

/-- Settling leaves the selection somewhere that's drawn, whatever state
it's given: where the layout the view keeps doesn't draw it, it's landed
where the layout of the state that makes does, or nothing's selected. -/
theorem settle_grounded (s : Model) : (run edits (settle s (view.f s).2) s).grounded := by
  have kept : (⟨(laidOf (view.f s).2).2⟩ : Model.Layout) = Model.Layout.of s := by rw [laidOf_view]; rfl
  unfold settle
  simp only [kept]
  split
  · rename_i sel _ _
    refine Model.grounded_same ?_ (landed_grounded s sel)
    have quiet : ∀ x : Model, (run edits ({ x with reveal := false } : Model).emitted s).laidFrom =
        (run edits x.emitted s).laidFrom :=
      fun x => (laidFrom_emitted _ s).trans (laidFrom_emitted x s).symm
    exact ((laidFrom_revealedAt _ _ s _).trans (quiet _)).symm
  · rename_i undrawn
    have was : s.grounded := by
      intro some
      cases hs : s.selection with
      | none => rw [hs] at some; cases some
      | some sel =>
        cases hh : (Model.Layout.of s).here s with
        | none => exact absurd hh (undrawn sel hs)
        | some _ => rfl
    split
    · refine Model.grounded_same ?_ was
      have quiet : (run edits ({ s.taken with reveal := false } : Model).emitted s).laidFrom = s.laidFrom :=
        laidFrom_emitted _ s
      exact ((laidFrom_revealedAt _ _ s _).trans quiet).symm
    · exact was

/-- So after any edits, an event's or from outside, the selection is
somewhere that's drawn, if it was before them. -/
theorem applied_grounded (m : App.Model app) (es : List Model.Edit) (h : App.shows app m)
    (g : m.state.grounded) : (App.applied app m es).1.state.grounded :=
  App.applied_keeps app view_ok Model.grounded settle_grounded m es h g

/-- And after any run of events. -/
theorem play_grounded (es : List App.Event) (m : App.Model app) (h : App.shows app m)
    (g : m.state.grounded) : (App.play app m es).state.grounded :=
  App.play_keeps app view_ok Model.grounded settle_grounded es m h g

/-- At launch it is, with nothing selected. -/
theorem start_grounded (s : Model) (none : s.selection = none) : (App.start app s).state.grounded := by
  intro some
  rw [show (App.start app s).state.selection = s.selection from rfl, none] at some
  cases some

end Progred.Editor
