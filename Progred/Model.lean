import Progred.Derived.Part
import Progred.Menu
import Deui.Lists

/-!
The editor's state: the document, the selection, folds, what evaluations
gave, and undo. Every change has one that takes it back, worked out from
the model before it's made; a write keeps those, and undo makes them, so
it costs what it undoes. Navigation goes by what's drawn: the occurrences
of the layout, part by part, in reading order.
-/

namespace Progred

/-- A change to what the view reads of the editor's state. Each says what
changed, so what's drawn can ask whether it matters to it: a cell's
definition; an entry of the root notebook, written or taken away, by
where it is among the entries, or set at its position, which says where
among them it goes; the whole root, or the whole document; the
selection; the folds; what evaluations and projections gave; the scroll and
the window's size. -/
inductive Change where
  | cell (c : CellId) (definition : Option Value)
  | entry (i : Nat) (value : Value)
  /-- An entry written at a path within it: a value there, or none. -/
  | entryAt (i : Nat) (rel : List Step) (value : Option Value)
  /-- An entry set at a position: added there, or put in place of the one
  there. -/
  | entryIn (position : Position) (value : Value)
  | entryOut (i : Nat)
  | root (r : Option Value)
  /-- The root written at a path within it. -/
  | rootAt (rel : List Step) (value : Option Value)
  | document (d : Document)
  | select (s : Option Selection)
  | folds (fs : List (Path × Bool))
  | results (rs : List (Value × Outcome))
  | layouts (ls : Shared (List (Value × Value × Value)))
  | scroll (n : Nat)
  | size (width height : Nat)

/-- What the view reads of the editor's state. A `Change` changes it, and
nothing else does. -/
structure Read where
  doc : Document := {}
  library : Library := Builtin.library
  selection : Option Selection := none
  folds : List (Path × Bool) := []
  /-- What evaluations gave, by expression; `stale` when the document has
  changed since they ran. -/
  results : List (Value × Outcome) := []
  /-- What projections that are functions gave, held as one object so
  parts compare it at once. -/
  layouts : Shared (List (Value × Value × Value)) := ⟨[]⟩
  /-- The window, in pixels, and how far the view is scrolled down. -/
  width : Nat := 900
  height : Nat := 700
  scroll : Nat := 0

namespace Model

/-- Entries with the value of the one at `i` replaced. -/
def replaceAt (items : Elements) (i : Nat) (v : Value) : Elements := items.modifyAt (fun _ => v) i

/-- Entries with the value of the one at `i` written at a path within it. -/
def writtenAt (items : Elements) (i : Nat) (rel : List Step) (w : Option Value) : Elements :=
  items.modifyAt (·.written rel w) i

/-- A root notebook with its entries replaced. -/
def withEntries (root : Option Value) (items : Elements) : Option Value :=
  match root with
  | some (.record fields) =>
    some (.record (fields.mapValues fun l v => if l == Kinds.entries then Value.list items else v))
  | other => other

/-- The root after a change to its notebook's entries, if it's a notebook. -/
def entriesChanged (root : Option Value) (f : Elements → Elements) : Option Value :=
  match Display.notebookEntries? root with
  | some items => withEntries root (f items)
  | none => root

end Model

/-- What the view reads, with a change made to it. -/
def Change.read : Change → Read → Read
  | .cell c v, m => { m with doc := { m.doc with cells := Model.defined m.doc.cells c v } }
  | .entry i v, m =>
    { m with doc := { m.doc with root := Model.entriesChanged m.doc.root (fun items => Model.replaceAt items i v) } }
  | .entryAt i rel w, m =>
    { m with doc := { m.doc with root := Model.entriesChanged m.doc.root (fun items => Model.writtenAt items i rel w) } }
  | .rootAt rel w, m => { m with doc := { m.doc with root := m.doc.root.map fun v => v.written rel w } }
  | .entryIn p v, m =>
    { m with doc := { m.doc with root := Model.entriesChanged m.doc.root (fun items => items.set p trivial v) } }
  | .entryOut i, m =>
    { m with doc := { m.doc with
        root := Model.entriesChanged m.doc.root (fun items => items.eraseAt (fun _ _ _ _ => trivial) i) } }
  | .root r, m => { m with doc := { m.doc with root := r } }
  | .document d, m => { m with doc := d }
  | .select s, m => { m with selection := s }
  | .folds fs, m => { m with folds := fs }
  | .results rs, m => { m with results := rs }
  | .layouts ls, m => { m with layouts := ls }
  | .scroll n, m => { m with scroll := n }
  | .size w h, m => { m with width := w, height := h }

/-- The editor's state: what the view reads of it (`Read`), and the rest,
which is set freely. -/
structure Model extends Read where
  stale : Bool := true
  /-- What takes back each step that was made, latest first: its changes,
  in the order to make them. And what makes again each step taken back. -/
  undo : List (List Change) := []
  redo : List (List Change) := []
  /-- Whether the last write was typing in a line, which the next
  keystroke's write joins rather than adding an undo step. -/
  typingRun : Bool := false
  /-- While the pointer, pressed in a line of text, is still down: the
  place in the text it was pressed at, and which press of a row that was.
  Moving it selects, by words after a second press. -/
  drag : Option (Nat × Nat) := none
  /-- Where the pointer is in the window, in pixels, while it's over the
  document. What it's on isn't kept: the view finds that, from this and
  the lines the window shows. -/
  pointer : Option (Nat × Nat) := none
  /-- Fresh cell ids, minted outside and used as new cells are made. -/
  ids : List CellId := []
  /-- The file the document is from, or was last saved to; none, for one
  that's new. And whether the document differs from it. -/
  file : Option String := none
  dirty : Bool := false
  /-- A file asked to be written to, and one asked to be opened. -/
  saveAsked : Option String := none
  openAsked : Option String := none
  /-- What the window is asking, if anything. -/
  prompt : Option Prompt := none
  /-- Text waiting to go to the clipboard, and whether a paste was asked. -/
  copied : Option String := none
  pasteAsked : Bool := false
  /-- Whether the selection is to be scrolled into the window, once it's
  laid out. -/
  reveal : Bool := false
  /-- The menu that's open, by its place in the bar, and the entry of it
  the pointer or the keys are on, counting its commands. -/
  menu : Option (Nat × Option Nat) := none
  /-- Whether quitting was asked. -/
  quitAsked : Bool := false
  /-- The changes made since the model was last taken up, latest first:
  what its edits are. -/
  log : List Change := []
  /-- What the view read of the model when it was taken up. -/
  base : Read := toRead
  /-- That what the view reads is what it read when the model was taken
  up, with the changes noted since made to it. So what the view reads
  can't be set, only changed by `change` or a step, which note the change:
  `{ m with selection := … }` isn't a model, there being no proof of this
  for it. -/
  noted : toRead = log.foldr (fun c r => c.read r) base := by rfl

namespace Model

/-- A line's height, in pixels, and the margin. -/
def lineHeight : Nat := 22
def margin : Nat := 16
/-- The menu bar's height, at the window's top; the document is under it. -/
def bar : Nat := 26

def shown (m : Model) : Shown :=
  { doc := m.doc, library := m.library, selection := m.selection, folds := m.folds, results := m.results,
    layouts := m.layouts.val }

/-- How wide a line can be, in pixels: the window's width within its
margins, by eights, so that a window being dragged wider isn't laid out
again at every pixel. -/
def ribbon (m : Model) : Nat := max 240 ((m.width - 2 * margin) / 8 * 8)

/-- The value at a path. -/
def at? (m : Model) (path : Path) : Option Value := m.doc.find? m.library path

/-- The cell the selection is on: the cell selected, or the one whose name
is. -/
def selectedCell (m : Model) : Option CellId :=
  m.selection.bind fun sel =>
    if sel.stage != .edge then none
    else
      let cellAt (path : Path) : Option CellId :=
        match m.at? path with
        | some (.cell c) => some c
        | _ => none
      (cellAt sel.path).orElse fun _ =>
        if sel.path.length ≥ 2 && sel.path.drop (sel.path.length - 2) == [.follow, .key Kinds.name] then
          cellAt (sel.path.take (sel.path.length - 2))
        else none

/-- What of the state the parts are drawn with. -/
def seen (m : Model) : Display.Seen :=
  let selection := m.selection.filter Display.drawnSelection
  -- The label of a field being given a value, which its record doesn't hold yet.
  let named := match selection with
    | some sel =>
      if sel.stage == .pending then
        match sel.path.getLast? with
        | some (.key l) => ((m.doc.definition? l).map fun d => (l, d)).toList
        | _ => []
      else []
    | none => []
  { selection, folds := m.folds, results := m.results, layouts := m.layouts, named, ribbon := m.ribbon }

/-! ## Changes

What the view reads of a model (`Read`) is changed by a `Change`, which the
model notes; the rest is set freely. A model's edits are the changes it
noted, then the rest: so the state the app holds, which is those edits
applied, is the model the handler made (`Editor.emitted_all`). A model holds
the proof that what the view reads of it is what was read when it was taken
up with the changes noted made to it (`noted`), so one of those fields set
directly doesn't compile. -/

/-- A model with a change made to what the view reads, taken up anew: the
app's state, which an edit is made to. -/
def _root_.Progred.Change.apply (c : Change) (m : Model) : Model :=
  { m with toRead := c.read m.toRead, log := [], base := c.read m.toRead, noted := rfl }

/-- The model changed, the change noted. Not for other files: what they
change is an aside (`change`) or a step (`enact`). -/
private def noting (m : Model) (c : Change) : Model :=
  { m with toRead := c.read m.toRead, log := c :: m.log, noted := by rw [List.foldr_cons, ← m.noted] }

/-- Whether a change is to the document. Those are made as steps, which
can be taken back; the rest, the selection, the folds, what Lean gave, the
scroll and the window's size, are made outright. -/
def _root_.Progred.Change.ofDocument : Change → Bool
  | .select _ | .folds _ | .results _ | .layouts _ | .scroll _ | .size _ _ => false
  | _ => true

/-- The model with a change that isn't to the document, the change noted.
A change to the document doesn't go here: it wouldn't be a step, and no
step back would know of it. -/
def change (m : Model) (c : Change) (_aside : c.ofDocument = false := by rfl) : Model := m.noting c

/-- An edit of the model: a change to what the layout and the window of
lines read, or the rest of it. What's drawn over those, the card of offers,
the menu bar and a prompt, is drawn from the model whole, and again when
what it reads of it is different, so it reads the rest too. -/
inductive Edit where
  | change (c : Change)
  | rest (m : Model)

def Edit.apply : Edit → Model → Model
  | .change c, m => c.apply m
  | .rest new, m => { new with toRead := m.toRead, log := [], base := m.toRead, noted := rfl }

/-- The model taken up to be changed: nothing noted yet. -/
def taken (m : Model) : Model := { m with log := [], base := m.toRead, noted := rfl }

/-- The edits that a model changed from one taken up comes to: the changes
it noted, in order, then the rest. -/
def emitted (m : Model) : List Edit := m.log.reverse.map .change ++ [.rest m.taken]

/-- The changes that a document written at a path comes to: where the write
landed says which. In a cell, the cell's definition. In an entry of the root
notebook, that entry: written at the path within it, if that's all that
changed of it; else written whole, added or taken away. Elsewhere under the
root, the root, written at the path or whole. With no path, or one that
leads nowhere, the document. -/
def written (old new : Document) (at_ : Option Path) : List Change :=
  match at_.bind old.location? with
  | none => [.document new]
  | some ⟨.cell c, _⟩ => [.cell c new.cells[c]?]
  | some ⟨.root, steps⟩ =>
    match steps, Display.notebookEntries? old.root, Display.notebookEntries? new.root with
    | .key k :: .element p :: rel, some was, some now =>
      if k == Kinds.entries then
        match was.indexOf? p, now.get? p with
        | some i, some v =>
          -- The write within the entry, if the entry is as that write leaves it.
          match rel, (was.nth? i).map (·.2) with
          | r :: rest, some before =>
            let w := v.at? (r :: rest)
            if equal (before.written (r :: rest) w) v then [.entryAt i (r :: rest) w] else [.entry i v]
          | _, _ => [.entry i v]
        | none, some v => [.entryIn p v]
        | some i, none => [.entryOut i]
        | none, none => [.root new.root]
      else [.root new.root]
    | r :: rest, none, none =>
      -- A root that isn't a notebook, written within.
      let w := new.root.bind (·.at? (r :: rest))
      if equal (old.root.map fun v => v.written (r :: rest) w) new.root then [.rootAt (r :: rest) w]
      else [.root new.root]
    | _, _, _ => [.root new.root]

/-- The change that takes a change back, from the model it's about to be
made to. A change within the root is taken back by a change within it:
an entry replaced or written within by what it was, an entry added by its
taking away where it lands, one taken away by its adding, and a root
written within by what was at the path. Nothing is looked at afterwards
to see that it gives the root back: `back_ok` says it does. -/
def back (m : Model) (c : Change) : Change :=
  let entry (i : Nat) : Option (Position × Value) := (Display.notebookEntries? m.doc.root).bind (·.nth? i)
  match c with
  | .cell k _ => .cell k m.doc.cells[k]?
  | .entry i _ =>
    match entry i with
    | some (_, v) => .entry i v
    | none => .root m.doc.root
  | .entryAt i rel _ =>
    match entry i with
    | some (_, v) => .entryAt i rel (v.at? rel)
    | none => .root m.doc.root
  | .entryIn p _ =>
    match Display.notebookEntries? m.doc.root with
    | some items =>
      match items.get? p with
      -- An entry put where there was one is that one put back.
      | some old => .entryIn p old
      -- Where the entry lands is where it's taken away from.
      | none => .entryOut (items.landing p).1
    | none => .root m.doc.root
  | .entryOut i =>
    match entry i with
    | some (p, v) => .entryIn p v
    | none => .root m.doc.root
  | .root _ => .root m.doc.root
  | .rootAt rel _ => .rootAt rel (m.doc.root.bind (·.at? rel))
  | .document _ => .document m.doc
  | .select _ => .select m.selection
  | .folds _ => .folds m.folds
  | .results _ => .results m.results
  | .layouts _ => .layouts m.layouts
  | .scroll _ => .scroll m.scroll
  | .size _ _ => .size m.width m.height

/-- Changes made one after another, with what takes them back, the latest
first. -/
private def changing (m : Model) (changes : List Change) : Model × List Change :=
  changes.foldl (fun (made : Model × List Change) c => (made.1.noting c, made.1.back c :: made.2)) (m, [])

/-- Whether a change is within the root: it leaves the definitions, the
selection and the folds as they are. -/
def _root_.Progred.Change.inRoot : Change → Bool
  | .entry .. | .entryAt .. | .entryIn .. | .entryOut .. | .root _ | .rootAt .. => true
  | _ => false

/-- Whether a change `h`, made after `changes`, leaves nothing of them, by
which place each is of. It's so where `h` writes the one place they
wrote: the same cell's definition, the same steps within the same entry
or within the root, the same entry whole; and where `h` is the root
whole and they were within it. Nothing is looked at: `covers_sameDoc`
says it's so of these, and for the rest it isn't taken to be so. -/
def covers (changes : List Change) (h : Change) : Bool :=
  match changes, h with
  | [.cell a _], .cell b _ => a == b
  | [.entryAt i rel _], .entryAt j rel' _ => i == j && rel == rel' && !rel.isEmpty
  | [.entry i _], .entry j _ => i == j
  | [.entryAt i _ _], .entry j _ => i == j
  | [.rootAt rel _], .rootAt rel' _ => rel == rel' && !rel.isEmpty
  | changes, .root _ => changes.all (·.inRoot)
  | _, _ => false

/-- A selection at rest, as a step taken back or made again leaves it:
nothing being typed. A place open for a value stays open, since there may
be no value there to rest on; anything else is the value at its path. -/
def _root_.Progred.Selection.rested (sel : Selection) : Selection :=
  if sel.stage == .pending then { sel with editing := none } else { path := sel.path }

/-- A change with the selection it makes at rest. -/
def _root_.Progred.Change.rested : Change → Change
  | .select sel => .select (sel.map (·.rested))
  | c => c

/-- The model with changes made, as a step that can be taken back, unless
it joins a run of typing. The step is what takes the changes back, then
the selection and the folds as they were. A run of typing is one step:
a keystroke that joins it leaves the run's step as it is where the step's
first change leaves nothing of the keystroke (`covers`), as it does when
both write the one place; and where it doesn't, what takes the keystroke
back goes before the step. -/
def enact (m : Model) (changes : List Change) (typing : Bool := false) : Model :=
  let made := m.changing changes
  let undo :=
    match typing && m.typingRun, m.undo with
    | true, step :: rest =>
      (if step.head?.any (covers changes) then step else made.2 ++ step) :: rest
    | _, steps =>
      (made.2 ++ [.select (m.selection.map (·.rested)), .folds m.folds]) :: steps
  { made.1 with redo := [], stale := true, dirty := true, typingRun := typing, undo }

/-- The model with a new document, as a step. `at_` is the path the
document was written at, and `also` are cells written besides. -/
def write (m : Model) (doc : Document) (typing : Bool := false) (at_ : Option Path := none)
    (also : List CellId := []) : Model :=
  m.enact ((also.map fun c => Change.cell c doc.cells[c]?) ++ written m.doc doc at_) typing

/-- A step taken back, or made again: its changes made, and the step that
does the opposite, which rests the selection where it was. -/
private def stepped (m : Model) (step : List Change) : Model × List Change :=
  let made := m.changing step
  ({ made.1 with stale := true, dirty := true, typingRun := false }, made.2.map Change.rested)

/-- What a model's edit does to its definitions. -/
def Edit.cells? : Edit → List CellsEdit
  | .change (.cell c v) => [.set c v]
  | .change (.document d) => [.all d.cells]
  | _ => []

def undone (m : Model) : Model :=
  match m.undo with
  | step :: rest =>
    let made := m.stepped step
    { made.1 with undo := rest, redo := made.2 :: m.redo }
  | [] => m

def redone (m : Model) : Model :=
  match m.redo with
  | step :: rest =>
    let made := m.stepped step
    { made.1 with redo := rest, undo := made.2 :: m.undo }
  | [] => m

/-- The model with another document in place of its own: a new one, or one
read from a file. Nothing is selected or folded, and it's scrolled to the
top. This isn't a step, and there are none to take back after it: the
steps there were are of the document that's gone. -/
def opened (m : Model) (doc : Document) (file : Option String) : Model :=
  let made := [Change.document doc, .select none, .folds [], .scroll 0].foldl noting m
  { made with undo := [], redo := [], typingRun := false, stale := true, dirty := false, file }

/-- A document opened is the model's document, with nothing selected and no
steps to take back or make again. -/
theorem opened_doc (m : Model) (doc : Document) (file : Option String) :
    (m.opened doc file).doc = doc ∧ (m.opened doc file).selection = none ∧
      (m.opened doc file).undo = [] ∧ (m.opened doc file).redo = [] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### A change taken back

The root notebook's entries changed, and changed back. -/

theorem entries_ne_isa : (Kinds.entries == Kinds.isa) = false := by decide

/-- A value is a notebook with entries: its kind is notebook, and its
entries field is that list. -/
theorem notebook_iff (v : Value) (items : Elements) :
    Display.notebookEntries? (some v) = some items ↔
      v.kind? = some Kinds.notebook ∧ v.field? Kinds.entries = some (.list items) := by
  simp only [Display.notebookEntries?]
  constructor
  · intro h
    by_cases hk : (v.kind? == some Kinds.notebook) = true
    · simp only [hk, ite_true] at h
      cases hf : v.field? Kinds.entries with
      | none => simp [hf] at h
      | some w =>
        cases w with
        | list its =>
          simp only [hf, Option.some.injEq] at h
          exact ⟨by simpa using hk, by rw [h]⟩
        | cell _ => simp [hf] at h
        | blob _ => simp [hf] at h
        | record _ => simp [hf] at h
    · simp [hk] at h
  · intro ⟨hk, hf⟩
    simp [hk, hf]

/-- A root notebook with its entries replaced is a notebook with those
entries. -/
theorem notebookEntries_withEntries (root : Option Value) (old items : Elements)
    (h : Display.notebookEntries? root = some old) :
    Display.notebookEntries? (withEntries root items) = some items := by
  cases root with
  | none => simp [Display.notebookEntries?] at h
  | some v =>
    obtain ⟨hk0, hf0⟩ := (notebook_iff v old).mp h
    cases v with
    | record fields =>
      let g : CellId → Value → Value := fun l v => if l == Kinds.entries then Value.list items else v
      -- The kind is read as it was, and the entries are the new ones.
      have hk : (fields.mapValues g).get? Kinds.isa = fields.get? Kinds.isa := by
        rw [Ordered.get?_mapValues]
        cases fields.get? Kinds.isa with
        | none => rfl
        | some x =>
          simp only [Option.map, g, show (Kinds.isa == Kinds.entries) = false by decide]
          rfl
      have he : (fields.mapValues g).get? Kinds.entries = some (Value.list items) := by
        have was : fields.get? Kinds.entries = some (.list old) := hf0
        rw [Ordered.get?_mapValues, was]
        simp [g]
      have hkind : (Value.record (fields.mapValues g)).kind? = some Kinds.notebook := by
        rw [← hk0]
        simp only [Value.kind?, Value.field?, hk]
      show Display.notebookEntries? (some (Value.record (fields.mapValues g))) = some items
      exact (notebook_iff _ items).mpr ⟨hkind, by simp only [Value.field?, he]⟩
    | cell _ => simp [Value.field?] at hf0
    | blob _ => simp [Value.field?] at hf0
    | list _ => simp [Value.field?] at hf0

/-- Entries replaced, and replaced again, are the second ones. -/
theorem withEntries_withEntries (root : Option Value) (a b : Elements) :
    withEntries (withEntries root a) b = withEntries root b := by
  cases root with
  | none => rfl
  | some v =>
    cases v with
    | record fields =>
      simp only [withEntries, Ordered.mapValues_mapValues]
      congr
      funext l v
      by_cases h : (l == Kinds.entries) = true <;> simp [h]
    | cell _ => rfl
    | blob _ => rfl
    | list _ => rfl

/-- A root notebook with its entries replaced by the ones it has is the
root. -/
theorem withEntries_self (root : Option Value) (items : Elements)
    (h : Display.notebookEntries? root = some items) : withEntries root items = root := by
  cases root with
  | none => rfl
  | some v =>
    obtain ⟨_, hf⟩ := (notebook_iff v items).mp h
    cases v with
    | record fields =>
      have was : fields.get? Kinds.entries = some (.list items) := hf
      simp only [withEntries]
      rw [Ordered.mapValues_same]
      intro l v here
      by_cases e : (l == Kinds.entries) = true
      · rw [eq_of_beq e, was] at here
        cases here
        simp [e]
      · simp [e]
    | cell _ => rfl
    | blob _ => rfl
    | list _ => rfl

/-- **The entries changed, then changed back, are the root as it was.**
Whatever the two changes are, if the second gives the entries the first
was made to. -/
theorem entriesChanged_back (root : Option Value) (items : Elements) (f g : Elements → Elements)
    (h : Display.notebookEntries? root = some items) (hfg : g (f items) = items) :
    entriesChanged (entriesChanged root f) g = root := by
  have first : entriesChanged root f = withEntries root (f items) := by simp only [entriesChanged, h]
  rw [first]
  simp only [entriesChanged, notebookEntries_withEntries root items (f items) h, withEntries_withEntries, hfg]
  exact withEntries_self root items h

/-- The entries changed twice are changed the second way, where the second
change leaves nothing of the first. -/
theorem entriesChanged_twice (root : Option Value) (f g : Elements → Elements)
    (hfg : ∀ items, g (f items) = g items) :
    entriesChanged (entriesChanged root f) g = entriesChanged root g := by
  cases h : Display.notebookEntries? root with
  | none => simp only [entriesChanged, h]
  | some items =>
    have first : entriesChanged root f = withEntries root (f items) := by simp only [entriesChanged, h]
    rw [first]
    simp only [entriesChanged, notebookEntries_withEntries root items (f items) h, withEntries_withEntries, hfg, h]

/-- **Taking a change back gives the root, the selection and the folds as
they were.** By what the change and the one that takes it back are, with
nothing compared: a write within a value is taken back by writing what
was there (`Value.written_back`), and an entry added by taking it away
where it landed. -/
theorem back_ok (m : Model) (c : Change) :
    ((m.back c).apply (c.apply m)).doc.root = m.doc.root ∧
      ((m.back c).apply (c.apply m)).selection = m.selection ∧
      ((m.back c).apply (c.apply m)).folds = m.folds := by
  cases c with
  | cell k v => exact ⟨rfl, rfl, rfl⟩
  | entry i v =>
    simp only [back]
    split
    · next p old found =>
      refine ⟨?_, rfl, rfl⟩
      cases hn : Display.notebookEntries? m.doc.root with
      | none => simp [hn] at found
      | some items =>
        simp only [hn, Option.bind_some] at found
        show entriesChanged (entriesChanged m.doc.root fun items => replaceAt items i v)
          (fun items => replaceAt items i old) = m.doc.root
        refine entriesChanged_back _ items _ _ hn ?_
        simp only [replaceAt, Ordered.modifyAt_modifyAt]
        exact Ordered.modifyAt_same _ items i (p, old) found rfl
    · exact ⟨rfl, rfl, rfl⟩
  | entryAt i rel w =>
    simp only [back]
    split
    · next p old found =>
      refine ⟨?_, rfl, rfl⟩
      cases hn : Display.notebookEntries? m.doc.root with
      | none => simp [hn] at found
      | some items =>
        simp only [hn, Option.bind_some] at found
        show entriesChanged (entriesChanged m.doc.root fun items => writtenAt items i rel w)
          (fun items => writtenAt items i rel (old.at? rel)) = m.doc.root
        refine entriesChanged_back _ items _ _ hn ?_
        simp only [writtenAt, Ordered.modifyAt_modifyAt]
        exact Ordered.modifyAt_same _ items i (p, old) found (Value.written_back rel old w)
    · exact ⟨rfl, rfl, rfl⟩
  | entryIn p v =>
    simp only [back]
    split
    · next items hn =>
      split
      · next old had =>
        refine ⟨?_, rfl, rfl⟩
        show entriesChanged (entriesChanged m.doc.root fun items => items.set p trivial v)
          (fun items => items.set p trivial old) = m.doc.root
        refine entriesChanged_back _ items _ _ hn ?_
        rw [Ordered.set_set, Ordered.set_get items p trivial old had]
      · next had =>
        refine ⟨?_, rfl, rfl⟩
        show entriesChanged (entriesChanged m.doc.root fun items => items.set p trivial v)
          (fun its => its.eraseAt (fun _ _ _ _ => trivial) (items.landing p).1) = m.doc.root
        exact entriesChanged_back _ items _ _ hn (Ordered.eraseAt_set items p trivial v _ had)
    · exact ⟨rfl, rfl, rfl⟩
  | entryOut i =>
    simp only [back]
    split
    · next p old found =>
      refine ⟨?_, rfl, rfl⟩
      cases hn : Display.notebookEntries? m.doc.root with
      | none => simp [hn] at found
      | some items =>
        simp only [hn, Option.bind_some] at found
        show entriesChanged (entriesChanged m.doc.root fun items => items.eraseAt (fun _ _ _ _ => trivial) i)
          (fun items => items.set p trivial old) = m.doc.root
        exact entriesChanged_back _ items _ _ hn (Ordered.set_eraseAt items i p trivial old _ found)
    · exact ⟨rfl, rfl, rfl⟩
  | root r => exact ⟨rfl, rfl, rfl⟩
  | rootAt rel w =>
    refine ⟨?_, rfl, rfl⟩
    show (m.doc.root.map fun v => v.written rel w).map (fun v => v.written rel (m.doc.root.bind (·.at? rel))) =
      m.doc.root
    cases m.doc.root with
    | none => rfl
    | some v => exact congrArg some (Value.written_back rel v w)
  | document d => exact ⟨rfl, rfl, rfl⟩
  | select sel => exact ⟨rfl, rfl, rfl⟩
  | folds fs => exact ⟨rfl, rfl, rfl⟩
  | results rs => exact ⟨rfl, rfl, rfl⟩
  | layouts ls => exact ⟨rfl, rfl, rfl⟩
  | scroll n => exact ⟨rfl, rfl, rfl⟩
  | size w h => exact ⟨rfl, rfl, rfl⟩

/-- And every cell's definition as it was. -/
theorem back_cells (m : Model) (c : Change) (x : CellId) :
    ((m.back c).apply (c.apply m)).doc.cells[x]? = m.doc.cells[x]? := by
  cases c with
  | cell k v =>
    show (defined (defined m.doc.cells k v) k m.doc.cells[k]?)[x]? = m.doc.cells[x]?
    by_cases h : x = k
    · subst h
      cases m.doc.cells[x]? <;> simp [defined]
    · rw [defined_other _ _ _ _ h, defined_other _ _ _ _ h]
  | entry i v => simp only [back]; repeat (first | rfl | split)
  | entryAt i rel w => simp only [back]; repeat (first | rfl | split)
  | entryIn p v => simp only [back]; repeat (first | rfl | split)
  | entryOut i => simp only [back]; repeat (first | rfl | split)
  | rootAt rel w => rfl
  | root r => rfl
  | document d => rfl
  | select sel => rfl
  | folds fs => rfl
  | results rs => rfl
  | layouts ls => rfl
  | scroll n => rfl
  | size w h => rfl

/-! ### Steps taken back, and made again -/

/-- Two models with the same document and folds: the same root, and each
cell defined the same. -/
def sameDoc (a b : Model) : Prop :=
  a.doc.root = b.doc.root ∧ (∀ x : CellId, a.doc.cells[x]? = b.doc.cells[x]?) ∧ a.folds = b.folds

theorem sameDoc.refl (a : Model) : a.sameDoc a := ⟨rfl, fun _ => rfl, rfl⟩

theorem sameDoc.symm {a b : Model} (h : a.sameDoc b) : b.sameDoc a :=
  ⟨h.1.symm, fun x => (h.2.1 x).symm, h.2.2.symm⟩

theorem sameDoc.trans {a b c : Model} (h : a.sameDoc b) (g : b.sameDoc c) : a.sameDoc c :=
  ⟨h.1.trans g.1, fun x => (h.2.1 x).trans (g.2.1 x), h.2.2.trans g.2.2⟩

/-- A change made to models with the same document gives the same
document. -/
theorem apply_sameDoc (c : Change) {a b : Model} (h : a.sameDoc b) : (c.apply a).sameDoc (c.apply b) := by
  obtain ⟨root, cells, folds⟩ := h
  cases c with
  | cell k v =>
    refine ⟨root, fun x => ?_, folds⟩
    show (defined a.doc.cells k v)[x]? = (defined b.doc.cells k v)[x]?
    by_cases e : x = k
    · subst e
      rw [defined_self, defined_self]
    · rw [defined_other _ _ _ _ e, defined_other _ _ _ _ e, cells]
  | entry i v =>
    refine ⟨?_, cells, folds⟩
    show entriesChanged a.doc.root _ = entriesChanged b.doc.root _
    rw [root]
  | entryAt i rel w =>
    refine ⟨?_, cells, folds⟩
    show entriesChanged a.doc.root _ = entriesChanged b.doc.root _
    rw [root]
  | entryIn p v =>
    refine ⟨?_, cells, folds⟩
    show entriesChanged a.doc.root _ = entriesChanged b.doc.root _
    rw [root]
  | entryOut i =>
    refine ⟨?_, cells, folds⟩
    show entriesChanged a.doc.root _ = entriesChanged b.doc.root _
    rw [root]
  | root r => exact ⟨rfl, cells, folds⟩
  | rootAt rel w =>
    refine ⟨?_, cells, folds⟩
    show a.doc.root.map _ = b.doc.root.map _
    rw [root]
  | document d => exact ⟨rfl, fun _ => rfl, folds⟩
  | select sel => exact ⟨root, cells, folds⟩
  | folds fs => exact ⟨root, cells, rfl⟩
  | results rs => exact ⟨root, cells, folds⟩
  | layouts ls => exact ⟨root, cells, folds⟩
  | scroll n => exact ⟨root, cells, folds⟩
  | size w h => exact ⟨root, cells, folds⟩

/-- Whatever selection it makes. -/
theorem rested_sameDoc (c : Change) {a b : Model} (h : a.sameDoc b) :
    (c.apply a).sameDoc (c.rested.apply b) := by
  cases c with
  | select sel => exact h
  | _ => exact apply_sameDoc _ h

/-- A change taken back gives the document and the folds as they were. -/
theorem back_sameDoc (m : Model) (c : Change) : ((m.back c).apply (c.apply m)).sameDoc m :=
  ⟨(back_ok m c).1, back_cells m c, (back_ok m c).2.2⟩

/-- Changes made are each made in turn. -/
theorem changing_model (cs : List Change) (m : Model) :
    (m.changing cs).1 = cs.foldl noting m := by
  have go : ∀ (cs : List Change) (made : Model × List Change),
      (cs.foldl (fun (made : Model × List Change) c => (made.1.noting c, made.1.back c :: made.2)) made).1 =
        cs.foldl noting made.1 := by
    intro cs
    induction cs with
    | nil => exact fun _ => rfl
    | cons c cs ih => exact fun made => ih _
  exact go cs (m, [])

/-- Two runs of changes made are the first made, then the second. -/
theorem changing_append (xs ys : List Change) (m : Model) :
    (m.changing (xs ++ ys)).1 = ((m.changing xs).1.changing ys).1 := by
  rw [changing_model, changing_model, changing_model, List.foldl_append]

/-- What takes changes back is what takes back the first, after what
takes back the rest. -/
theorem changing_cons (c : Change) (cs : List Change) (m : Model) :
    m.changing (c :: cs) = (((m.noting c).changing cs).1, ((m.noting c).changing cs).2 ++ [m.back c]) := by
  have go : ∀ (cs : List Change) (made : Model × List Change),
      cs.foldl (fun (made : Model × List Change) c => (made.1.noting c, made.1.back c :: made.2)) made =
        ((made.1.changing cs).1, (made.1.changing cs).2 ++ made.2) := by
    intro cs
    induction cs with
    | nil => exact fun _ => by simp [changing]
    | cons c cs ih =>
      intro made
      show cs.foldl _ (made.1.noting c, made.1.back c :: made.2) = _
      rw [ih]
      show _ = ((cs.foldl _ (made.1.noting c, [made.1.back c])).1, (cs.foldl _ (made.1.noting c, [made.1.back c])).2 ++ made.2)
      rw [ih (made.1.noting c, [made.1.back c])]
      simp
  exact go cs (m.noting c, [m.back c])

/-- Changes made to models with the same document give the same
document, whatever selections they make. -/
theorem changing_sameDoc (cs : List Change) : ∀ {a b : Model}, a.sameDoc b →
    (a.changing cs).1.sameDoc (b.changing (cs.map Change.rested)).1 := by
  induction cs with
  | nil => exact fun h => h
  | cons c cs ih =>
    intro a b h
    rw [changing_model, changing_model]
    show (cs.foldl noting (a.noting c)).sameDoc ((cs.map Change.rested).foldl noting (b.noting c.rested))
    rw [← changing_model, ← changing_model]
    exact ih (rested_sameDoc c h)

/-- And the same changes, the same document. -/
theorem changing_sameDoc' (cs : List Change) : ∀ {a b : Model}, a.sameDoc b →
    (a.changing cs).1.sameDoc (b.changing cs).1 := by
  induction cs with
  | nil => exact fun h => h
  | cons c cs ih =>
    intro a b h
    rw [changing_model, changing_model]
    show (cs.foldl noting (a.noting c)).sameDoc (cs.foldl noting (b.noting c))
    rw [← changing_model, ← changing_model]
    exact ih (apply_sameDoc c h)

/-- Changes made, and then what takes them back, give the document and
the folds as they were. -/
theorem changing_back (cs : List Change) : ∀ m : Model,
    ((m.changing cs).1.changing (m.changing cs).2).1.sameDoc m := by
  induction cs with
  | nil => exact fun m => sameDoc.refl m
  | cons c cs ih =>
    intro m
    have e := changing_cons c cs m
    have model : (m.changing (c :: cs)).1 = ((m.noting c).changing cs).1 := by rw [e]
    have backs : (m.changing (c :: cs)).2 = ((m.noting c).changing cs).2 ++ [m.back c] := by rw [e]
    rw [model, backs, changing_append]
    show ((((m.noting c).changing cs).1.changing ((m.noting c).changing cs).2).1.noting (m.back c)).sameDoc m
    have made : (m.noting c).sameDoc (c.apply m) := ⟨rfl, fun _ => rfl, rfl⟩
    have last : ∀ x : Model, (x.noting (m.back c)).sameDoc ((m.back c).apply x) := fun _ => ⟨rfl, fun _ => rfl, rfl⟩
    exact (last _).trans ((apply_sameDoc (m.back c) ((ih (m.noting c)).trans made)).trans (back_sameDoc m c))

/-- A model taking a step back is the step's changes made. -/
theorem undone_step (m : Model) (step : List Change) (rest : List (List Change)) (h : m.undo = step :: rest) :
    m.undone = { (m.stepped step).1 with undo := rest, redo := (m.stepped step).2 :: m.redo } := by
  unfold undone
  rw [h]

theorem redone_step (m : Model) (step : List Change) (rest : List (List Change)) (h : m.redo = step :: rest) :
    m.redone = { (m.stepped step).1 with redo := rest, undo := (m.stepped step).2 :: m.undo } := by
  unfold redone
  rw [h]

/-- A step made, and taken back, gives the document and the folds as they
were, the selection at rest where it was, and the steps there were to take
back. A step that joins a run of typing isn't one of its own: that's
`typing` while the model's in such a run. -/
theorem enact_undone (m : Model) (changes : List Change) (typing : Bool)
    (own : (typing && m.typingRun) = false) :
    (m.enact changes typing).undone.sameDoc m ∧
      (m.enact changes typing).undone.selection = m.selection.map (·.rested) ∧
      (m.enact changes typing).undone.undo = m.undo := by
  have step : (m.enact changes typing).undo =
      ((m.changing changes).2 ++ [.select (m.selection.map (·.rested)), .folds m.folds]) :: m.undo := by
    simp only [enact, own]
  rw [undone_step _ _ _ step]
  have run := changing_append (m.changing changes).2 [.select (m.selection.map (·.rested)), .folds m.folds]
    (m.enact changes typing)
  refine ⟨?_, ?_, rfl⟩
  · show ((m.enact changes typing).changing
      ((m.changing changes).2 ++ [.select (m.selection.map (·.rested)), .folds m.folds])).1.sameDoc m
    rw [run]
    have made : (m.enact changes typing).sameDoc (m.changing changes).1 := ⟨rfl, fun _ => rfl, rfl⟩
    have back := (changing_sameDoc' (m.changing changes).2 made).trans (changing_back changes m)
    exact ⟨back.1, back.2.1, rfl⟩
  · show ((m.enact changes typing).changing
      ((m.changing changes).2 ++ [.select (m.selection.map (·.rested)), .folds m.folds])).1.selection = _
    rw [run]
    rfl

/-- Changes within the root leave the definitions and the folds as they
were. -/
theorem inRoot_read (c : Change) (h : c.inRoot = true) (r : Read) :
    (c.read r).doc.cells = r.doc.cells ∧ (c.read r).folds = r.folds := by
  cases c <;> first | exact ⟨rfl, rfl⟩ | cases h

theorem inRoot_changing (cs : List Change) : ∀ (m : Model), cs.all (·.inRoot) = true →
    (m.changing cs).1.doc.cells = m.doc.cells ∧ (m.changing cs).1.folds = m.folds := by
  induction cs with
  | nil => exact fun _ _ => ⟨rfl, rfl⟩
  | cons c cs ih =>
    intro m h
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [changing_model]
    show (cs.foldl noting (m.noting c)).doc.cells = _ ∧ (cs.foldl noting (m.noting c)).folds = _
    rw [← changing_model]
    have rest := ih (m.noting c) h.2
    have one := inRoot_read c h.1 m.toRead
    exact ⟨rest.1.trans one.1, rest.2.trans one.2⟩

/-- **Where a change covers the changes made before it, making it gives
the document it would have given without them.** By which place each is
of, with nothing compared: a write made twice is the second write
(`Value.written_written`). -/
theorem covers_sameDoc (m : Model) (changes : List Change) (h : Change) (c : covers changes h = true) :
    ((m.changing changes).1.noting h).sameDoc (m.noting h) := by
  unfold covers at c
  split at c
  · next a v b w =>
    have same : a = b := by simpa using c
    subst same
    refine ⟨rfl, fun x => ?_, rfl⟩
    show (defined (defined m.doc.cells a v) a w)[x]? = (defined m.doc.cells a w)[x]?
    by_cases e : x = a
    · subst e
      rw [defined_self, defined_self]
    · rw [defined_other _ _ _ _ e, defined_other _ _ _ _ e, defined_other _ _ _ _ e]
  · next i rel a j rel' b =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at c
    obtain ⟨⟨rfl, rfl⟩, some⟩ := c
    refine ⟨?_, fun _ => rfl, rfl⟩
    show entriesChanged (entriesChanged m.doc.root fun items => writtenAt items i rel a)
      (fun items => writtenAt items i rel b) = entriesChanged m.doc.root fun items => writtenAt items i rel b
    refine entriesChanged_twice _ _ _ fun items => ?_
    simp only [writtenAt, Ordered.modifyAt_modifyAt, Value.written_written rel some]
  · next i v j w =>
    have same : i = j := by simpa using c
    subst same
    refine ⟨?_, fun _ => rfl, rfl⟩
    show entriesChanged (entriesChanged m.doc.root fun items => replaceAt items i v)
      (fun items => replaceAt items i w) = entriesChanged m.doc.root fun items => replaceAt items i w
    refine entriesChanged_twice _ _ _ fun items => ?_
    simp only [replaceAt, Ordered.modifyAt_modifyAt]
  · next i rel a j w =>
    have same : i = j := by simpa using c
    subst same
    refine ⟨?_, fun _ => rfl, rfl⟩
    show entriesChanged (entriesChanged m.doc.root fun items => writtenAt items i rel a)
      (fun items => replaceAt items i w) = entriesChanged m.doc.root fun items => replaceAt items i w
    refine entriesChanged_twice _ _ _ fun items => ?_
    simp only [replaceAt, writtenAt, Ordered.modifyAt_modifyAt]
  · next rel a rel' b =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at c
    obtain ⟨rfl, some⟩ := c
    refine ⟨?_, fun _ => rfl, rfl⟩
    show (m.doc.root.map fun v => v.written rel a).map (fun v => v.written rel b) =
      m.doc.root.map fun v => v.written rel b
    cases m.doc.root with
    | none => rfl
    | some v => exact congrArg Option.some (Value.written_written rel some v a b)
  · have kept := inRoot_changing changes m c
    refine ⟨rfl, fun x => ?_, ?_⟩
    · show (m.changing changes).1.doc.cells[x]? = m.doc.cells[x]?
      rw [kept.1]
    · exact kept.2
  · cases c

/-- A keystroke that joins a run of typing leaves what taking the run back
gives: the document and the folds that a step back gave before the
keystroke, a step back gives after it, and the steps there are to take
back after that are the same. With `write_undone` for the run's first
keystroke: a run of typing taken back gives the document as it was before
the run. -/
theorem enact_joined (m : Model) (changes : List Change) (step : List Change) (rest : List (List Change))
    (run : m.typingRun = true) (h : m.undo = step :: rest) :
    (m.enact changes true).undone.sameDoc m.undone ∧ (m.enact changes true).undone.undo = m.undone.undo := by
  have made : (m.enact changes true).sameDoc (m.changing changes).1 := ⟨rfl, fun _ => rfl, rfl⟩
  rw [undone_step m step rest h]
  by_cases c : step.head?.any (covers changes) = true
  · have joined : (m.enact changes true).undo = step :: rest := by
      simp only [enact, run, h, Bool.and_self, c, ite_true]
    rw [undone_step _ _ _ joined]
    refine ⟨?_, rfl⟩
    show ((m.enact changes true).changing step).1.sameDoc (m.changing step).1
    cases step with
    | nil => simp at c
    | cons first more =>
      have covered : covers changes first = true := by simpa using c
      rw [changing_model, changing_model]
      show (more.foldl noting ((m.enact changes true).noting first)).sameDoc (more.foldl noting (m.noting first))
      rw [← changing_model, ← changing_model]
      have one : ((m.enact changes true).noting first).sameDoc ((m.changing changes).1.noting first) :=
        ⟨rfl, fun _ => rfl, rfl⟩
      exact changing_sameDoc' more (one.trans (covers_sameDoc m changes first covered))
  · have joined : (m.enact changes true).undo = ((m.changing changes).2 ++ step) :: rest := by
      simp only [enact, run, h, Bool.and_self, c]
      rfl
    rw [undone_step _ _ _ joined]
    refine ⟨?_, rfl⟩
    show ((m.enact changes true).changing ((m.changing changes).2 ++ step)).1.sameDoc (m.changing step).1
    rw [changing_append]
    exact changing_sameDoc' step ((changing_sameDoc' (m.changing changes).2 made).trans (changing_back changes m))

/-- So a document written, and the write taken back, gives the document
as it was. -/
theorem write_undone (m : Model) (doc : Document) (typing : Bool) (at_ : Option Path) (also : List CellId)
    (own : (typing && m.typingRun) = false) :
    (m.write doc typing at_ also).undone.sameDoc m ∧
      (m.write doc typing at_ also).undone.selection = m.selection.map (·.rested) ∧
      (m.write doc typing at_ also).undone.undo = m.undo :=
  enact_undone m _ typing own

/-- A step taken back, and made again, gives the document and the folds
as they were before it was taken back. -/
theorem undone_redone (m : Model) (step : List Change) (rest : List (List Change)) (h : m.undo = step :: rest) :
    m.undone.redone.sameDoc m := by
  rw [undone_step m step rest h]
  rw [redone_step _ ((m.stepped step).2) m.redo rfl]
  show (({ (m.stepped step).1 with undo := rest, redo := (m.stepped step).2 :: m.redo } : Model).changing
    ((m.changing step).2.map Change.rested)).1.sameDoc m
  have taken : (m.changing step).1.sameDoc
      ({ (m.stepped step).1 with undo := rest, redo := (m.stepped step).2 :: m.redo } : Model) :=
    ⟨rfl, fun _ => rfl, rfl⟩
  exact (changing_sameDoc (m.changing step).2 taken).symm.trans (changing_back step m)

/-- And a step made again, and taken back, as they were before it was
made again. -/
theorem redone_undone (m : Model) (step : List Change) (rest : List (List Change)) (h : m.redo = step :: rest) :
    m.redone.undone.sameDoc m := by
  rw [redone_step m step rest h]
  rw [undone_step _ ((m.stepped step).2) m.undo rfl]
  show (({ (m.stepped step).1 with redo := rest, undo := (m.stepped step).2 :: m.undo } : Model).changing
    ((m.changing step).2.map Change.rested)).1.sameDoc m
  have made : (m.changing step).1.sameDoc
      ({ (m.stepped step).1 with redo := rest, undo := (m.stepped step).2 :: m.undo } : Model) :=
    ⟨rfl, fun _ => rfl, rfl⟩
  exact (changing_sameDoc (m.changing step).2 made).symm.trans (changing_back step m)

/-- A fresh cell id, and the model without it. -/
def fresh (m : Model) : CellId × Model :=
  match m.ids with
  | id :: rest => (id, { m with ids := rest })
  | [] => (default, m)

/-! ## What's drawn, in reading order -/

/-- The document laid out: its parts' lines, one part under another. -/
structure Layout where
  parts : List (List Line)

/-- Where a span is, within its part: its line, its place among the line's
spans, and how far along the line it starts, in pixels. -/
structure Spot where
  line : Nat
  index : Nat
  col : Nat
  deriving Inhabited, Repr

/-- A line's spans from a place on, each with its place and column, that
`p` accepts. -/
def spansFrom (l : Line) (from_ : Nat) (p : Span → Bool) : List (Nat × Nat × Span) :=
  let rec go (index col : Nat) : List Span → List (Nat × Nat × Span)
    | [] => []
    | s :: rest =>
      if index ≥ from_ && p s then (index, col, s) :: go (index + 1) (col + measure.width s) rest
      else go (index + 1) (col + measure.width s) rest
  go 0 l.indent l.cells

/-- The first span that `p` accepts, in lines counted from `line`, from a
place in the first of them on: found without reading past it. -/
def firstSpan (p : Span → Bool) : Nat → Nat → List Line → Option (Spot × Span)
  | _, _, [] => none
  | line, from_, l :: rest =>
    match (spansFrom l from_ p).head? with
    | some (index, col, s) => some (⟨line, index, col⟩, s)
    | none => firstSpan p (line + 1) 0 rest

/-- The last span that `p` accepts, in lines given last first, the first of
them counted `line` and read only before a place in it. -/
def lastSpan (p : Span → Bool) : Nat → Option Nat → List Line → Option (Spot × Span)
  | _, _, [] => none
  | line, before, l :: rest =>
    let found := (spansFrom l 0 p).filter fun x => before.all (x.1 < ·)
    match found.getLast? with
    | some (index, col, s) => some (⟨line, index, col⟩, s)
    | none => lastSpan p (line - 1) none rest

/-- Whether a span is where an occurrence that `want` accepts starts. -/
def startOf (want : OccKind → Bool) (s : Span) : Bool :=
  s.start && (s.occ.map fun o => want o.kind).getD false

/-- Each occurrence that's drawn in a part, where it starts, in reading
order. -/
def stops (lines : List Line) : List (Spot × Occ) :=
  lines.zipIdx.flatMap fun (l, i) =>
    (spansFrom l 0 (startOf fun _ => true)).filterMap fun (index, col, s) => s.occ.map fun o => (⟨i, index, col⟩, o)

namespace Layout

/-- The document's layout, worked out from nothing. -/
def of (m : Model) : Layout := ⟨Derived.docLines m.doc m.seen⟩

def lineCount (l : Layout) : Nat := l.parts.foldl (fun n p => n + p.length) 0

/-- The line a part starts at. -/
def lineOf (l : Layout) (part : Nat) : Nat :=
  (l.parts.take part).foldl (fun n p => n + p.length) 0

/-- The part a line is in, and the line within it. -/
def lineAt (l : Layout) (line : Nat) : Option (List Line × Nat) := Id.run do
  let mut rest := line
  for p in l.parts do
    if rest < p.length then return some (p, rest)
    rest := rest - p.length
  return none

/-- The lines, as plain text. -/
def plain (l : Layout) : List String :=
  l.parts.flatMap fun p => p.map (·.plain)

end Layout

/-- Whether an occurrence is the selection's. -/
def isSelected (sel : Selection) (o : Occ) : Bool :=
  o.path == sel.path &&
    match sel.stage, o.kind with
    | .edge, .value | .edge, .hole | .pending, .hole | .pending, .insertion | .label, .fieldEnd => true
    | _, _ => false

/-- The selection an occurrence gives when chosen: a value rests; a place
with no value opens, to be typed into. -/
def selectionOf (o : Occ) : Option Selection :=
  let picker : Editing := .query (.of "")
  match o.kind with
  | .value | .label => some { path := o.path }
  | .hole | .insertion => some { path := o.path, stage := .pending, editing := some picker }
  | .fieldEnd => some { path := o.path, stage := .label, editing := some picker }
  | .computed | .entryPoint => none

/-- Whether a value is drawn as a line that's typed in place, and its text. -/
def lineOf (v : Value) : Option String :=
  match v with
  | .record fields =>
    if fields.size != 2 then none
    else match v.text?, v.u64?, v.f64? with
      | some s, _, _ => some s
      | _, some n, _ => some (toString n)
      | _, _, some x => some (Display.number x)
      | _, _, _ => none
  | _ => none

/-- The text being typed in at a selection, with the caret and what's
selected of it. A query's and a draft's are their own. A line's is the
document's, read here and kept nowhere else, with the caret within it. -/
def typedIn (m : Model) (sel : Selection) : Editing → Deui.Field
  | .query typed _ | .draft typed => typed
  | .line caret anchor _ =>
    let text := ((m.at? sel.path).bind lineOf).getD ""
    { text, caret := min caret text.length, anchor := min anchor text.length }

/-- The caret in a line of the document's is in the document's text. -/
theorem typedIn_line (m : Model) (sel : Selection) (caret anchor : Nat) (rested : Bool) :
    (m.typedIn sel (.line caret anchor rested)).text = ((m.at? sel.path).bind lineOf).getD "" := rfl

/-- And within it, whatever the document has come to have there. -/
theorem typedIn_line_ok (m : Model) (sel : Selection) (caret anchor : Nat) (rested : Bool) :
    (m.typedIn sel (.line caret anchor rested)).ok := ⟨Nat.min_le_right _ _, Nat.min_le_right _ _⟩

/-- A selection as it's made: a line that's selected has the caret in it.
There's no line selected with no caret, as there's a record or a list
selected whole: a selection resting on a text, a number or a name that can
be written is typing in it, the caret at its end, or at its start, with
nothing done in it yet (`Editing.rested`). The Rust version's line is so
too, by the editor it gives a selected line that has none. -/
def withCaret (m : Model) (sel : Selection) (start : Bool := false) : Selection :=
  if sel.editing.isNone && sel.stage == .edge && m.doc.writable m.library sel.path then
    match (m.at? sel.path).bind lineOf with
    | some text => { sel with editing := some (.line (if start then 0 else text.length) (rested := true)) }
    | none => sel
  else sel

/-- The positions of the root notebook's entries, in order. -/
def entryPositions (m : Model) : List Position :=
  ((Display.notebookEntries? m.doc.root).map (·.toList.map (·.1))).getD []

/-- Where an entry being added at a path is anchored, if the path is among
the root notebook's entries: the entry it's before, or the entries' end. -/
def anchorFor (m : Model) (path : Path) : Option Path :=
  if path.dropLast == Display.entriesPath then
    match path.getLast? with
    | some (.element p) =>
      some (((m.entryPositions.find? fun q => Position.lt p q).map Display.entryAt).getD Display.entriesPath)
    | _ => none
  else none

def select (m : Model) (o : Occ) (start : Bool := false) : Model :=
  match o.kind with
  | .entryPoint =>
    -- A place to add an entry: its position is between the entry before
    -- and the one it's before, or after the last.
    let positions := m.entryPositions
    let new : Position :=
      match o.path.getLast? with
      | some (.element q) => Position.between ((positions.takeWhile fun p => Position.lt p q).getLast?) (some q)
      | _ => Position.between positions.getLast? none
    { m.change (.select (some { path := Display.entriesPath ++ [.element new], stage := .pending,
                                editing := some (.query (.of "")), anchor := some o.path })) with
      typingRun := false }
  | _ =>
    match selectionOf o with
    | some sel => { m.change (.select (some (m.withCaret sel start))) with typingRun := false }
    | none => m

/-- The part a selection is drawn in: the one its path is in, or the one
that draws the entry being added. -/
def partOf (m : Model) (sel : Selection) : Option Nat :=
  match Display.notebookEntries? m.doc.root with
  | none => some 0
  | some items =>
    let among (path : Path) : Option Nat :=
      match path with
      | [.key k] => if k == Kinds.entries then some items.size else none
      | .key k :: .element p :: _ => if k == Kinds.entries then items.indexOf? p else none
      | _ => none
    (if sel.path.length ≥ 2 then among sel.path else none).orElse fun _ => sel.anchor.bind among

/-- Where the selection is drawn: its part, and where it starts there. -/
def Layout.here (l : Layout) (m : Model) : Option (Nat × Spot) :=
  m.selection.bind fun sel =>
    (m.partOf sel).bind fun b =>
      (l.parts[b]?).bind fun lines =>
        (firstSpan (fun s => s.start && (s.occ.map (isSelected sel)).getD false) 0 0 lines).map fun found =>
          (b, found.1)

def isPlace (k : OccKind) : Bool := k == .value || k == .hole
def isTabStop (k : OccKind) : Bool := k == .hole || k == .insertion || k == .fieldEnd || k == .entryPoint

/-- The nearest occurrence after or before a place that `want` accepts: in
the same part, else in the parts that follow, or come before. From no
place, the first of the document, or the last. It reads on from the place
until it finds one. -/
def Layout.next (l : Layout) (from_ : Option (Nat × Spot)) (forward : Bool) (want : OccKind → Bool) :
    Option Occ :=
  let p := startOf want
  -- The first of the parts that has one, in the order they're given.
  let others (parts : List (List Line)) : Option (Spot × Span) :=
    parts.findSome? fun lines =>
      if forward then firstSpan p 0 0 lines else lastSpan p (lines.length - 1) none lines.reverse
  let found :=
    match from_ with
    | some (b, at_) =>
      ((l.parts[b]?).bind fun lines =>
        if forward then firstSpan p at_.line (at_.index + 1) (lines.drop at_.line)
        else lastSpan p at_.line (some at_.index) (lines.take (at_.line + 1)).reverse).orElse
        fun _ => others (if forward then l.parts.drop (b + 1) else (l.parts.take b).reverse)
    | none => others (if forward then l.parts else l.parts.reverse)
  found.bind (·.2.occ)

/-- The selection moved to the next or previous thing drawn. Arrived at
a line, the caret is at its end, or with `start` at its start. -/
def step (laid : Model → Layout) (m : Model) (forward : Bool) (want : OccKind → Bool := isPlace)
    (start : Bool := false) : Model :=
  let l := laid m
  match l.next (l.here m) forward want with
  | some o => m.select o start
  | none => if want .insertion then m.change (.select none) else m

/-- The places on the first of some lines that has any. -/
def placesOn : List Line → List (Nat × Nat × Span)
  | [] => []
  | l :: rest =>
    match spansFrom l 0 (startOf isPlace) with
    | [] => placesOn rest
    | found => found

/-- The selection moved to the nearest line above or below with something
on it, to what starts nearest the column it's at. -/
def stepLine (laid : Model → Layout) (m : Model) (down : Bool) : Model :=
  let l := laid m
  match l.here m with
  | none => m.step laid true
  | some (b, here) =>
    match l.parts[b]? with
    | none => m
    | some lines =>
      let away (col : Nat) : Nat := if col < here.col then here.col - col else col - here.col
      let nearest (found : List (Nat × Nat × Span)) : Option Occ :=
        match found with
        | [] => none
        | first :: rest =>
          (rest.foldl (fun best x => if away x.2.1 < away best.2.1 then x else best) first).2.2.occ
      let within := placesOn (if down then lines.drop (here.line + 1) else (lines.take here.line).reverse)
      let target := (nearest within).orElse fun _ =>
        (if down then l.parts.drop (b + 1) else (l.parts.take b).reverse).findSome? fun other =>
          nearest (placesOn (if down then other else other.reverse))
      match target with
      | some o => m.select o
      | none => m

/-- The scroll that keeps a line of a part in the window. -/
def scrolledTo (l : Layout) (m : Model) (b : Nat) (here : Spot) : Model :=
  let top := (l.lineOf b + here.line) * lineHeight
  let room := m.height - bar - 2 * margin
  if top < m.scroll then m.change (.scroll top)
  else if top + lineHeight > m.scroll + room then m.change (.scroll (top + lineHeight - room))
  else m

/-- The scroll that keeps the selection's line in the window, given where
a layout draws it. -/
def revealedAt (l : Layout) (m : Model) : Option (Nat × Spot) → Model
  | none => m
  | some (b, here) => scrolledTo l m b here

/-- The scroll that keeps the selection's line in the window. -/
def revealed (l : Layout) (m : Model) : Model := revealedAt l m (l.here m)

/-! ## The selection is somewhere that's drawn -/

/-- If something's selected, the model's layout draws it somewhere. -/
def grounded (m : Model) : Prop := m.selection.isSome → ((Layout.of m).here m).isSome

/-- What the layout, and where the selection is in it, read of a model. -/
def laidFrom (m : Model) :=
  (m.doc, m.selection, m.folds, m.results, m.layouts, m.width)

/-- Models the layout reads the same of have the same layout, and the
selection in the same place in it. -/
theorem here_same {a b : Model} (h : a.laidFrom = b.laidFrom) :
    (Layout.of a).here a = (Layout.of b).here b := by
  obtain ⟨⟨doc, library, selection, folds, results, layouts, width, height, scroll⟩⟩ := a
  obtain ⟨⟨doc', library', selection', folds', results', layouts', width', height', scroll'⟩⟩ := b
  simp only [laidFrom, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

theorem grounded_same {a b : Model} (h : a.laidFrom = b.laidFrom) (g : a.grounded) : b.grounded := by
  intro some
  have sel : a.selection = b.selection := congrArg (fun r => r.2.1) h
  rw [← here_same h]
  exact g (sel ▸ some)

end Model

end Progred
