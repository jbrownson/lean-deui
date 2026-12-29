import Progred.Window
import Progred.Projection
import Progred.Protocol
import Progred.Storage
import Progred.Evaluation
import Progred.ProjectionFields

/-!
# Progred's Specification Surface

The laws here state what the editor does, how much of a document an
edit can change, and what the incremental view must agree with.
`Progred/Axioms.lean` checks their axioms in the default build.
-/

namespace Progred.Spec

open Deui Deui.Boxes Progred

abbrev stopItems := ViewLaws.stopItems
abbrev boxStops := ViewLaws.boxStops
abbrev StopsConsistent := ViewLaws.StopsConsistent

/-- Giving positions to an unnumbered list in a file preserves all its
elements in order and produces strictly increasing keys. -/
theorem position_import (vs : List GidText.Syn) :
    ∃ ps, GidText.positioned (vs.map fun v => (none, v)) = .ok ps ∧
      ps.map Prod.snd = vs ∧ (ps.map Prod.fst).Pairwise (fun a b => compare a b = .lt) := by
  refine ⟨(Position.spread vs.length).zip vs, ?_, List.map_snd_zip (by simp), ?_⟩
  · cases vs <;> simp [GidText.positioned, GidText.positions?, List.map_map, Function.comp_def]
  · rw [List.map_fst_zip (by simp)]
    exact Position.spread_ordered _

/-- A file that binds a name twice must fail before any reference can be
resolved against the wrong cell. -/
theorem duplicate_binder (f : GidText.File) (others : List (String × CellId))
    (duplicate : ¬ (f.binders.map Prod.fst).Nodup) : (f.document others).isOk = false := by
  simp [GidText.File.document, duplicate]
  rfl

private theorem set_in_gap (before after : List (Position × Value)) (p : Position) (v : Value)
    (left : ∀ x ∈ before, compare x.1 p = .lt)
    (right : ∀ x ∈ after, compare p x.1 = .lt) :
    Sorted.set (before ++ after) p v = before ++ (p, v) :: after := by
  induction before with
  | nil => exact Sorted.set_before after p v right
  | cons x xs ih =>
    obtain ⟨k, w⟩ := x
    have gt : compare p k = .gt := Std.OrientedCmp.gt_of_lt (left _ (List.mem_cons_self ..))
    simp [Sorted.set, gt, ih (fun x h => left x (List.mem_cons_of_mem _ h))]

/-- Inserting at any gap adds exactly one element there. All previous
values and their addresses survive, including the ones on either side. -/
theorem insert_preserves (items : Elements) (before after : List (Position × Value))
    (atGap : items.toList = before ++ after) (v : Value) :
    let p := Position.between (before.getLast?.map Prod.fst) (after.head?.map Prod.fst)
    (items.set p trivial v).toList = before ++ (p, v) :: after := by
  have sorted := items.ascending
  rw [atGap, List.pairwise_append] at sorted
  obtain ⟨earlier, later, across⟩ := sorted
  have gap := Position.between_strict (before.getLast?.map Prod.fst) (after.head?.map Prod.fst) (by
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hb
    exact across x (List.mem_of_mem_getLast? hx) y (List.mem_of_mem_head? hy))
  dsimp only
  rw [Ordered.toList_set, atGap]
  apply set_in_gap
  · intro x hx
    cases h : before.getLast? with
    | none => simp [List.getLast?_eq_none_iff.mp h] at hx
    | some y =>
      have lt := gap.1 y.1 (by simp [h])
      rw [h] at lt
      obtain ⟨ys, e⟩ := List.getLast?_eq_some_iff.mp h
      rw [e, List.pairwise_append] at earlier
      simp only [e, List.mem_append, List.mem_singleton] at hx
      rcases hx with mem | rfl
      · exact Std.TransCmp.lt_trans (earlier.2.2 x mem y (by simp)) lt
      · exact lt
  · intro x hx
    cases after with
    | nil => cases hx
    | cons y ys =>
      have lt := gap.2 y.1 rfl
      rcases List.mem_cons.mp hx with rfl | mem
      · exact lt
      · exact Std.TransCmp.lt_trans lt ((List.pairwise_cons.mp later).1 x mem)

/-! ## 1. Whole-Event Document, Undo & Safety Laws (`Window.step`) -/

/-- An atomic event preserves the document and both stacks, pushes a
step, extends a typing run, moves between undo and redo, or starts a new
document. The history is checked as the documents reached at every depth.
A text event here carries at most one character. -/
theorem accounted (w : Boxed.Window) (e : App.Event) (hs : Laws.single e) :
    Laws.Accounted w.m (w.step e).m :=
  (Laws.step_invariants w e hs).1

/-- **A run of typing always has a step to join**: whenever `typingRun` is
set, the undo stack is non-empty, preserved by every atomic event. -/
theorem run_joins (w : Boxed.Window) (e : App.Event) (hs : Laws.single e)
    (h : w.m.typingRun = true → w.m.undo ≠ []) :
    (w.step e).m.typingRun = true → (w.step e).m.undo ≠ [] :=
  (Laws.step_invariants w e hs).2.1 h

/-- **Moving leaves the document**: arrows, Home, End, Escape, pointer
moves (when not scrubbing a number), releases, scroll, leave, resize, and
density never modify `doc`. -/
theorem moving_doc (w : Boxed.Window) (e : App.Event) (hm : Laws.moves e = true)
    (hns : w.m.scrub = none) :
    (w.step e).m.doc = w.m.doc :=
  Laws.moving_doc w e hm hns

/-- Undo as a key takes exactly one document from the past and puts
the current document on the front of the future. -/
theorem undo_history (w : Boxed.Window) (hq : Laws.quiet w) (hne : w.m.undo ≠ []) :
    let next := (w.step (Laws.ctrl 'z')).m
    w.m.past = next.doc :: next.past ∧ next.future = w.m.doc :: w.m.future :=
  Laws.undo_history w hq hne

/-- Redo as a key takes exactly one document from the future and puts
the current document on the front of the past. -/
theorem redo_history (w : Boxed.Window) (hq : Laws.quiet w) (hne : w.m.redo ≠ []) :
    let next := (w.step (Laws.ctrl 'z' true)).m
    w.m.future = next.doc :: next.future ∧ next.past = w.m.doc :: w.m.past :=
  Laws.redo_history w hq hne

/-- **Undo, then redo, as keys, gives the document back**. -/
theorem undo_redo (w : Boxed.Window) (hq : Laws.quiet w) (hne : w.m.undo ≠ []) :
    ((w.step (Laws.ctrl 'z')).step (Laws.ctrl 'z' true)).m.sameDoc w.m :=
  Laws.undo_redo w hq hne

/-- **Settling leaves the document**. -/
theorem settled_doc (w : Boxed.Window) : w.settled.m.doc = w.m.doc :=
  Laws.settled_doc w

/-- **No quitting with unsaved changes, unasked**: when the document is
dirty and no prompt is asking, no atomic event sets `quitAsked`. -/
theorem asked_first (w : Boxed.Window) (e : App.Event) (hs : Laws.single e)
    (hd : w.m.dirty = true) (hp : w.m.prompt = none) (hq : w.m.quitAsked = false) :
    (w.step e).m.quitAsked = false :=
  (Laws.step_invariants w e hs).2.2.1 hd hp hq

/-- A window close request on a dirty document asks before quitting,
even with a menu open. An existing prompt remains modal. -/
theorem close_dirty (w : Boxed.Window) (hd : w.m.dirty = true) (hp : w.m.prompt = none)
    (hq : w.m.quitAsked = false) :
    let m := (w.step .close).m
    m.doc = w.m.doc ∧ m.dirty = true ∧ m.quitAsked = false ∧ m.prompt = some (.discard .quit false) :=
  Laws.close_dirty w hd hp hq

/-- **A menu and a prompt are never both open**, preserved by every atomic event. -/
theorem one_open (w : Boxed.Window) (e : App.Event) (hs : Laws.single e)
    (h : w.m.menu = none ∨ w.m.prompt = none) :
    (w.step e).m.menu = none ∨ (w.step e).m.prompt = none :=
  (Laws.step_invariants w e hs).2.2.2 h

/-- **Library cells are write-protected under `Document.set`**: setting a value
at any writable path leaves every library cell's entry in `d.cells` untouched. -/
theorem writable_set_library (d d' : Document) (lib : Library) (path : Path) (v : Value) (c : CellId)
    (hwr : d.writable lib path = true) (hset : d.set path v = some d')
    (hlib : lib.any (·.1 == c) = true) :
    d'.cells[c]? = d.cells[c]? :=
  Laws.writable_set_library d d' lib path v c hwr hset hlib

/-- **Library cells are write-protected under `Document.delete`**: deleting at
any writable path leaves every library cell's entry in `d.cells` untouched. -/
theorem writable_delete_library (d d' : Document) (lib : Library) (path : Path) (c : CellId)
    (hwr : d.writable lib path = true) (hdel : d.delete path = some d')
    (hlib : lib.any (·.1 == c) = true) :
    d'.cells[c]? = d.cells[c]? :=
  Laws.writable_delete_library d d' lib path c hwr hdel hlib

/-- A single accepted write puts precisely its requested value at its
resolved location, including deletion and defining a cell. -/
theorem write_here (m made : Model) (w : Model.Write) (typing : Bool) (l : Location) (v : Option Value)
    (h : m.write [w] typing = some made) (hp : w.place? m.doc = some (l, v)) :
    made.doc.valueAt l = v :=
  Model.write_here m made w typing l v h hp

/-- A step preserves every stored place separate from all its writes.
Each path is resolved in the document left by the preceding writes. -/
theorem write_apart (m made : Model) (ws : List Model.Write) (typing : Bool)
    (places : List (Location × Option Value)) (other : Location)
    (h : m.write ws typing = some made) (hp : Model.Write.places? m.doc ws = some places)
    (ha : ∀ p ∈ places, p.1.apart other) : made.doc.valueAt other = m.doc.valueAt other :=
  Model.write_apart m made ws typing places other h hp ha

/-- Replacing a field value leaves it under the same key and preserves
that key's definition. The field must be outside the definition itself,
since a graph can have a field keyed by its own enclosing cell. -/
theorem field_value_keeps_key (m : Model) (parent : Path) (key : CellId) (v : Value)
    (start : Start) (steps : TreePath)
    (existing : m.selection.bind (·.labelAt (parent ++ [.key key])) = none)
    (field : m.doc.location? (parent ++ [.key key]) = some ⟨start, steps ++ [.key key]⟩)
    (lands : m.doc.lands ⟨start, steps ++ [.key key]⟩ = true) (outside : start ≠ .cell key) :
    let after := (m.put (parent ++ [.key key]) v).doc
    after.valueAt ⟨start, steps ++ [.key key]⟩ = some v ∧
    after.definition? key = m.doc.definition? key := by
  let path := parent ++ [Step.key key]
  let here : Location := ⟨start, steps ++ [.key key]⟩
  have label : m.labelWrites path = [] := by simp [Model.labelWrites, path, existing]
  have place : (Model.Write.set path v).place? m.doc = some (here, some v) := by
    simp [Model.Write.place?, Model.Write.along, path, field, lands, here]
  have places : Model.Write.places? m.doc [.set path v] = some [(here, some v)] := by
    simp [Model.Write.places?, place]
  obtain ⟨made, written⟩ : ∃ made, m.write [.set path v] = some made := by
    simp [Model.write, places]
  have result : (m.put path v).doc = made.doc := by
    rw [Model.put, label, List.nil_append, written]
    exact ((Laws.unfolded_fold made path).trans (Laws.settle_fold _ _ _)).doc
  rw [show (m.put (parent ++ [.key key]) v).doc = made.doc from result]
  refine ⟨Model.write_here _ _ _ _ _ _ written place, ?_⟩
  have kept := Model.write_apart m made _ _ _ ⟨.cell key, []⟩ written places (by
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact Or.inl outside)
  have whole (d : Document) : d.valueAt ⟨.cell key, []⟩ = d.definition? key := by
    simp only [Document.valueAt, Document.startValue?]
    cases d.definition? key <;> rfl
  rwa [whole, whole] at kept

/-- Selecting a cell reference gives no text caret in its displayed name.
This holds at either end of the selection and for any projection. -/
theorem reference_no_caret (m : Model) (path : Path) (c : CellId) (start : Bool)
    (ref : m.at? path = some (.cell c)) :
    (m.withCaret {path} start).editing = none := by
  unfold Model.withCaret
  split <;> simp [ref, Model.lineOf]

/-- An explicit rename updates only the name bytes of one definition.
References keep their identities through any number of hops. -/
theorem rename_preserves_references (m : Model) (c : CellId) (old name : String)
    (editable : Graph.editableName? m c = some old) (different : name ≠ old)
    (nonempty : name.trimAscii.isEmpty = false) :
    let after := (m.renameDefinition c name).doc
    (∃ v changed, m.doc.definition? c = some v ∧
      v.set [.key Kinds.name, .key Kinds.bytes] (.blob name.toUTF8.toList) = some changed ∧
      after = { m.doc with cells := m.doc.cells.insert c changed }) ∧
    ∀ path id, m.doc.at? path = some (.cell id) → after.at? path = some (.cell id) :=
  Laws.rename_preserves_references m c old name editable different nonempty

/-! ## 2. Selection, Escape & Scroll Laws -/

/-- Within a fixed layout, Tab advances past the current mark and
Shift+Tab moves before it. Drawing a field more than once cannot cause a
cycle. A notebook entry point creates a fresh path and is excluded. -/
theorem tab_progress (p : Boxed.Piece) (forward : Bool) (i : Nat) (o : Occ) (sel : Selection)
    (found : p.seek forward (if forward then i + 1 else i) = some o)
    (atSel : Model.selectionOf o = some sel) :
    ∃ j, (Boxed.Piece.of p.fitted (some sel)).at_ = some j ∧
      (if forward then i < j else j < i) := by
  cases forward <;> exact Boxed.Piece.seek_progress p _ _ _ _ found atSel

/-- Every value offer remains reachable with its original edit, including
offers which would introduce a type error. As soon as a search is typed,
even the order is exactly the one given by the ordinary name search. -/
theorem picker_edits (m : Model) (sel : Selection) (f : Deui.Field) (i : Option Nat)
    (selected : m.selection = some sel) (query : sel.editing = some (.query f i))
    (value : sel.stage ≠ .label) :
    let ordinary := m.valueOffers sel.path f.text
    m.offers.Perm ordinary ∧ (f.text.isEmpty = false → m.offers = ordinary) := by
  simp only [Model.offers, selected, query, beq_iff_eq, value, ↓reduceIte]
  exact ⟨Model.rankedOffers_perm .., Model.rankedOffers_typed _ _ _⟩

/-- Return takes the explicitly selected offer, even row zero on a blank
query. The action belongs to the row the picker actually shows. -/
theorem return_chosen (r : Model.Reading) (m : Model) (sel : Selection)
    (f : Deui.Field) (i : Nat) (o : Model.Offer) (selected : m.selection = some sel)
    (query : sel.editing = some (.query f (some i))) (row : m.offers[i]? = some o) :
    m.key r Model.keyReturn 0 = o.take m := by
  unfold Model.key Model.shortcut?
  rw [selected]
  dsimp only
  rw [query]
  change m.commit = o.take m
  obtain ⟨path, stage, editing, anchor, newLabel⟩ := sel
  change editing = _ at query
  subst editing
  simp only [Model.commit, selected, Editing.choice, Editing.chosen, Option.getD_some, row]

/-- If taking the typed choice opens a visible picker, Tab leaves the
selection there. It cannot skip the first argument of a new call. -/
theorem tab_opens_picker (r : Model.Reading) (m : Model) (sel : Selection)
    (f : Deui.Field) (i : Option Nat) (selected : m.selection = some sel)
    (query : sel.editing = some (.query f i)) (typed : f.text.isEmpty = false)
    (opened : m.commit.selection.any (fun s => s.editing.any (·.picker)) = true)
    (visible : r.drawn m.commit = true) :
    Model.key r m Model.keyTab 0 = m.commit := by
  unfold Model.key Model.shortcut?
  rw [selected]
  dsimp only
  rw [query]
  change (if true && !f.text.isEmpty then Model.tabAfterCommit r m.commit true else _) = _
  simp only [typed, Bool.not_false, Bool.and_self, ↓reduceIte, Model.tabAfterCommit, opened, visible]

/-- **Space folds the standard containers.** It never begins a replacement
query, edits the contents or makes an undo step. A record in Raw has
the same controls even when its kind normally projects differently. -/
theorem container_space (m : Model) (path : Path) (v : Value)
    (selected : m.selection = some { path }) (atPath : m.at? path = some v)
    (standard : (∃ items, v = .list items) ∨
      ∃ fields, v = .record fields ∧ (v.kind? = none ∨ m.preset = .raw)) :
    let made := m.typed ' '
    Display.containerClosed made.seen.folds path = !Display.containerClosed m.seen.folds path ∧
      made.doc = m.doc ∧ made.selection = m.selection ∧ made.undo = m.undo ∧ made.redo = m.redo := by
  have step : m.typed ' ' = m.toggleContainer path := by
    rcases standard with ⟨_, rfl⟩ | ⟨_, rfl, h | h⟩
    · simp [Model.typed, selected, atPath, Model.foldableHere]
    · simp [Model.typed, selected, atPath, Model.foldableHere, Model.foldable, h]
    · simp [Model.typed, selected, atPath, Model.foldableHere, Model.foldable, Preset.projected, h]
  rw [step]
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  change Display.containerClosed (Display.visibleFolds (m.toggleContainer path).paneFolds m.selection (m.toggleContainer path).sectionAt) path = _
  unfold Model.toggleContainer
  rw [Model.folding_current]
  simp [selected, Display.visibleFolds, Display.containerClosed, Display.reveals]

/-- Ctrl+Up closes a foldable container and Ctrl+Down opens it. Asking
again leaves the model alone. Neither direction edits the document. -/
theorem container_direction (r : Model.Reading) (m : Model) (path : Path) (v : Value) (closed : Bool)
    (selected : m.selection = some { path }) (atPath : m.at? path = some v)
    (supported : m.foldableHere v = true) :
    let made := Model.key r m (if closed then Model.keyUp else Model.keyDown) App.Mods.control
    Display.containerClosed made.seen.folds path = closed ∧ made.doc = m.doc ∧
      made.selection = m.selection ∧ made.undo = m.undo ∧ made.redo = m.redo ∧
      (Display.containerClosed m.seen.folds path = closed → made = m) := by
  have dispatch : Model.key r m (if closed then Model.keyUp else Model.keyDown) App.Mods.control =
      m.setFold closed := by cases closed <;> rfl
  have target : m.foldTarget? closed =
      (if Display.containerClosed m.seen.folds path = closed then none else some path) := by
    cases v <;> simp [Model.foldTarget?, selected, atPath, Model.foldableHere] at supported ⊢
    all_goals by_cases h : Display.containerClosed m.seen.folds path = closed <;>
      simp [supported, guard, h, Option.bind] <;> rfl
  dsimp only
  rw [dispatch, Model.setFold, target]
  by_cases h : Display.containerClosed m.seen.folds path = closed
  · rw [ite_eq_left h]
    exact ⟨h, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · rw [ite_eq_right h]
    refine ⟨?_, rfl, rfl, rfl, rfl, fun eq => (h eq).elim⟩
    change Display.containerClosed (Display.visibleFolds (m.folding _).paneFolds m.selection
      (m.folding _).sectionAt) path = _
    rw [Model.folding_current]
    simp [selected, Display.visibleFolds, Display.containerClosed, Display.reveals]

/-- **Space folds a selected section.** Only its visibility changes.
The document, selection, undo and redo stacks stay as they were. -/
theorem section_space (m : Model) (path : Path) (fields : Record)
    (selected : m.selection = some { path }) (_all : m.preset = .all)
    (atPath : m.at? path = some (.record fields))
    (_kind : (Value.record fields).kind? = some Kinds.section_)
    (supported : m.foldableHere (.record fields) = true) :
    let made := m.typed ' '
    Display.containerClosed made.seen.folds path = !Display.containerClosed m.seen.folds path ∧
      made.doc = m.doc ∧ made.selection = m.selection ∧ made.undo = m.undo ∧ made.redo = m.redo := by
  have step : m.typed ' ' = m.toggleContainer path := by
    simp [Model.typed, selected, atPath, supported]
  rw [step]
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  change Display.containerClosed (Display.visibleFolds (m.toggleContainer path).paneFolds m.selection (m.toggleContainer path).sectionAt) path = _
  unfold Model.toggleContainer
  rw [Model.folding_current]
  simp [selected, Display.visibleFolds, Display.containerClosed, Display.reveals]

/-- **A selection inside a section always sees its body.** Even a
resting selection or a text caret reveals the path through every
folded section on the way to it. -/
theorem section_revealed (m : Model) (s : Selection) (path : Path)
    (selected : m.selection = some s)
    (inside : path ++ [Step.key Kinds.sectionBody] <+: s.path) :
    Display.containerClosed m.seen.folds path = false := by
  change Display.containerClosed (Display.visibleFolds m.paneFolds m.selection m.sectionAt) path = false
  rw [selected]
  have absent : (Display.visibleFolds m.paneFolds (some s) m.sectionAt).find? (·.1 == path) = none := by
    rw [List.find?_eq_none]
    intro f hf equal
    have h := (List.mem_filter.mp hf).2
    obtain ⟨suffix, hs⟩ := inside
    have starts : path <+: s.path := ⟨[Step.key Kinds.sectionBody] ++ suffix, by simp [← hs]⟩
    have reveal : Display.reveals s path m.sectionAt = true := by
      rw [Display.reveals, List.isPrefixOf_iff_prefix.mpr starts, ← hs, List.append_assoc, List.drop_left]
      simp
    simp [eq_of_beq equal, reveal] at h
  rw [Display.containerClosed, absent]
  rfl

/-- Folding keeps the title's stops and removes the body's, including
the place for a missing body. The triangle adds no extra keyboard stop. -/
theorem section_stops (w : Derived.View) (path : Path) (fields : List (CellId × Value)) :
    stopItems (Boxed.section_ w path fields) =
      stopItems (Boxed.nameAt w path fields "section") ++
        if w.containerClosed then [] else stopItems (Boxed.at_ w path fields Kinds.sectionBody) := by
  cases h : w.containerClosed <;>
    simp [Boxed.section_, h, stopItems, ViewLaws.stopItems, ViewLaws.stopItemsAll]

/-- **The triangle toggles the section it points to.** It selects the
section even if the click came from inside a temporarily revealed body. -/
theorem section_press (l : Look) (m : Model) (page : Boxed.Page) (p origin : Point)
    (piece : Boxed.Piece) (hit : Boxed.PointerHit)
    (atPiece : page.pieceAt p = some (origin, piece))
    (found : Boxed.hitAt piece (p - origin) = some hit)
    (arrow : hit.disclosure = true) :
    Boxed.pressed l m page p 1 0 = (m.toggleContainer hit.target.path).select hit.target := by
  have plain : (App.Mods.has 0 App.Mods.super || App.Mods.has 0 App.Mods.control) = false := by decide
  simp [Boxed.pressed, plain, atPiece, found, arrow]

/-- Clicking a linked diagnostic selects and reveals its source without
editing the document or consuming an undo or redo step. -/
theorem diagnostic_press (l : Look) (m : Model) (page : Boxed.Page) (p origin : Point)
    (piece : Boxed.Piece) (hit : Boxed.PointerHit)
    (atPiece : page.pieceAt p = some (origin, piece))
    (found : Boxed.hitAt piece (p - origin) = some hit)
    (message : hit.source.kind = .diagnostic) (text : hit.disclosure = false) :
    let made := Boxed.pressed l m page p 1 0
    made = { m.select hit.target with reveal := true } ∧ made.doc = m.doc ∧
      made.undo = m.undo ∧ made.redo = m.redo := by
  have plain : (App.Mods.has 0 App.Mods.super || App.Mods.has 0 App.Mods.control) = false := by decide
  have unchanged := Laws.select_silent m hit.target
  simp [Boxed.pressed, plain, atPiece, found, text, message, unchanged.doc, unchanged.undo, unchanged.redo]

/-- A completion list that fits between the menu bar and the bottom
of the window stays entirely within those bounds. -/
theorem offers_visible (bar height card : Pixels) (above below : Offset)
    (fits : bar + card ≤ height) :
    let top := Boxed.Window.offerTop bar height above below card
    bar.count ≤ top.count ∧ (top + card).count ≤ height.count := by
  simp only [Pixels.le_def, Pixels.count_add] at fits
  simp only [Boxed.Window.offerTop, Offset.count_add, Offset.count_sub, Offset.count_ofDevice]
  omega

/-- **A press selects what's under it**: with no menu or prompt open, pressing
on a non-entryPoint occurrence in the active pane outside overlays selects its
path whenever that selection is drawn. -/
theorem press_selects (w : Boxed.Window) (x y : Float) (at_ : Point) (piece : Boxed.Piece) (o : Occ)
    (sel : Selection)
    (hq : Laws.quiet w) (hactive : w.inOtherPane (App.pointAt x y) = false)
    (hcard : w.laid.targetAt (App.pointAt x y) = none)
    (hpiece : w.presented.pieceAt (App.pointAt x y - w.origin) = some (at_, piece))
    (hocc : Boxed.occAt piece (App.pointAt x y - w.origin - at_) = some o)
    (hne : o.kind ≠ .entryPoint) (hsel : Model.selectionOf o = some sel)
    (hdrawn : w.reading.drawn (Boxed.pressed w.look w.m w.presented (App.pointAt x y - w.origin) 1 0) = true) :
    (w.step (.press x y 0 true 1 0)).m.selection.map (·.path) = some sel.path :=
  Laws.press_selects w x y at_ piece o sel hq hactive hcard hpiece hocc hne hsel hdrawn

/-- **A press on nothing selects nothing**. -/
theorem press_nothing (w : Boxed.Window) (x y : Float)
    (hq : Laws.quiet w) (hactive : w.inOtherPane (App.pointAt x y) = false)
    (hcard : w.laid.targetAt (App.pointAt x y) = none)
    (hoff : ((w.presented.pieceAt (App.pointAt x y - w.origin)).bind fun (at_, piece) =>
      Boxed.occAt piece (App.pointAt x y - w.origin - at_)) = none) :
    (w.step (.press x y 0 true 1 0)).m.selection = none :=
  Laws.press_nothing w x y hq hactive hcard hoff

/-- **Hover previews selection.** When a selectable occurrence is
highlighted, a plain click there selects its path whenever the result
is drawn. A field label previews the value or hole it leads to. -/
theorem hover_selects (w : Boxed.Window) (x y : Float) (o : Occ) (origin : Point) (room : Extent)
    (sel : Selection) (selectable : Model.selectionOf o = some sel)
    (pointer : w.pointer = some (App.pointAt x y))
    (hover : w.hovered w.laid = some (.occurrence o origin room))
    (drawn : w.reading.drawn (Boxed.pressed w.look w.m w.presented (App.pointAt x y - w.origin) 1 0) = true) :
    (w.step (.press x y 0 true 1 0)).m.selection.map (·.path) = some o.path :=
  Laws.hover_selects w x y o origin room sel selectable pointer hover drawn

/-- **Whitespace belongs to no value.** If no pointer target covers a point,
even nested selection outlines enclosing it give the pointer nothing to
select. A plain press there clears the selection by `press_nothing`. -/
theorem whitespace (piece : Boxed.Piece) (p : Point) (sound : piece.fitted.placed.sound = true)
    (gap : ∀ area origin room, (Mark.target area, origin, room) ∈ piece.fitted.placed.rooms →
      room.holds (p - origin) = true → Boxed.accepts area room (p - origin) = false) :
    Boxed.occAt piece p = none :=
  Laws.whitespace piece p sound gap

private theorem markedCaptionText_no_target (owner : Occ) (stop : Bool) (font : Font)
    (size : Pixels) (color : UInt32) (text : String) (given : Extent)
    (piece : Boxed.Piece) (p : Point) :
    Boxed.pointerTarget piece p
      ((Box.marked (Mark.occ owner stop) (Box.text font size color text)).place given |>.roomsAt p) = none := by
  simp only [Box.text, Box.place, Box.natural, Bool.false_eq_true, ↓reduceIte, Placed.roomsAt]
  split <;> rfl

/-- Text a projection supplies through `words` or `faint` gives the
pointer no target, even when the enclosing value is selectable. -/
theorem caption_no_target (look : CellId → Option Value) (w : Derived.View) (path : Path) (fields : List (CellId × Value))
    (l : Look) (kids : Array (Box Mark)) (owner : Occ) (text : String)
    (given : Extent) (piece : Boxed.Piece) (p : Point) :
    let hit (n : Node) :=
      let form := Form.marked owner (Boxed.layout look w path fields n)
      Boxed.pointerTarget piece p (((form.box l kids).place given).roomsAt p)
    hit (.words text) = none ∧ hit (.faint text) = none := by
  constructor <;>
    simp only [Boxed.layout, Form.box] <;>
    apply markedCaptionText_no_target

/-- An authored heading introduces no pointer target, just like prose or
faint captions: only the actual editable value slots can own a press. -/
theorem heading_no_target (look : CellId → Option Value) (w : Derived.View) (path : Path)
    (fields : List (CellId × Value)) (l : Look) (kids : Array (Box Mark)) (owner : Occ)
    (text : String) (primary : Bool) (given : Extent) (piece : Boxed.Piece) (p : Point) :
    let form := Form.marked owner (Boxed.layout look w path fields (.heading text primary))
    Boxed.pointerTarget piece p (((form.box l kids).place given).roomsAt p) = none := by
  cases primary <;>
    simp only [Boxed.layout, Form.box, Bool.false_eq_true, ↓reduceIte] <;>
    apply markedCaptionText_no_target

/-- **Escape, four times, leaves everything**: from any window state,
four Escape presses leave nothing selected, no menu open, and no prompt asking. -/
theorem escape_leaves (w : Boxed.Window) :
    let left := (List.replicate 4 (Laws.plainKey Model.keyEscape)).foldl Boxed.Window.step w
    left.m.selection = none ∧ left.m.menu = none ∧ left.m.prompt = none :=
  Laws.escape_leaves w

/-- **The scroll stays within the page**, after any event, if it was before. -/
theorem scroll_within (w : Boxed.Window) (e : App.Event)
    (h : w.scroll = w.within w.page w.scroll) :
    (w.step e).scroll = (w.step e).within (w.step e).page (w.step e).scroll :=
  Laws.scroll_within w e h

/-- When a replacement document opens at the top, neither pane keeps
the previous document's horizontal or vertical scroll. -/
theorem reset_panes (w : Boxed.Window) :
    let fresh := w.scrolledTo true false
    fresh.scroll = 0 ∧ fresh.across = 0 ∧ fresh.otherScroll = 0 ∧ fresh.otherAcross = 0 := by
  let a := w.scrolled 0 0
  have offsets (b : Boxed.Window) (y x : Offset) :
      (b.scrolled y x).scroll = y ∧ (b.scrolled y x).across = x := by
    unfold Boxed.Window.scrolled
    split
    · next eq => exact ⟨eq.1.symm, eq.2.symm⟩
    · exact ⟨rfl, rfl⟩
  have start : a.scroll = 0 ∧ a.across = 0 := offsets w 0 0
  refine ⟨(offsets a _ _).1.trans ?_, (offsets a _ _).2.trans ?_, rfl, rfl⟩
  · change a.withinHeight a.layout.height a.scroll = 0
    rw [start.1]
    apply Offset.ext
    simp [Boxed.Window.withinHeight]
    omega
  · change a.withinWidth a.across = 0
    rw [start.2]
    rfl

/-- **After a key, the selection shows**: with no menu or prompt open before
or after a key press, the selection as drawn, including any movement of
its panes, lies inside the viewport whenever it fits with space around it. -/
theorem key_shows (w : Boxed.Window) (code mods : UInt32)
    (hq : Laws.quiet w) (hq' : Laws.quiet (w.step (.key code true mods))) :
    Laws.shows (w.step (.key code true mods)) :=
  Laws.key_shows w code mods hq hq'

/-- **After text input, the selection shows**: with no menu or prompt open,
the selection as drawn lies inside the viewport whenever it fits with
space around it. -/
theorem text_shows (w : Boxed.Window) (t : String) (hq : Laws.quiet w) :
    Laws.shows (w.step (.text t)) :=
  Laws.text_shows w t hq

/-- **A pinned field stays put.** If pinning already shows the whole
selection and the scroll is still within the page, revealing it leaves
the vertical scroll alone. This also holds for nested panes. -/
theorem reveal_stays (w : Boxed.Window) (at_ here : Point) (room : Extent)
    (selected : w.page.selectedRoom = some (at_, room))
    (drawn : w.presented.selectedRoom = some (here, room)) (moved : at_.y ≠ here.y)
    (inside : w.scroll.count ≤ ((w.margin : Offset) + here.y - room.ascent).count ∧
      ((w.margin : Offset) + here.y + room.descent).count ≤ w.scroll.count + (w.height - w.bar).count)
    (within : w.scroll = w.within w.page w.scroll) : w.revealing.scroll = w.scroll :=
  Laws.reveal_stays w at_ here room selected drawn moved inside within

/-- Moving vertically at the last counted column leaves the displayed
number and accumulated offset intact, without a write or an undo step. -/
theorem scrub_vertical (m : Model) (sc : Scrub) (y : Float) (active : m.scrub = some sc) :
    let next := sc.travel [⟨sc.motion.previousX, y⟩]
    let after := (m.scrubTo [⟨sc.motion.previousX, y⟩]).getD m
    next.bits = sc.motion.bits ∧ next.offset = sc.motion.offset ∧
      after.doc = m.doc ∧ after.undo = m.undo ∧ after.dirty = m.dirty := by
  have same : ∀ t : ScrubMotion, t = sc.travel [⟨sc.motion.previousX, y⟩] →
      t.bits = sc.motion.bits ∧ t.offset = sc.motion.offset ∧ t.changed = sc.motion.changed := by
    intro t ht
    subst t
    simp [Scrub.travel, Scrub.advance]
    split <;> exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hb, ho, hc⟩ := same _ rfl
  refine ⟨hb, ho, ?_⟩
  simp only [Model.scrubTo, active, Option.bind_some, Model.scrubCommit, hb, hc, beq_self_eq_true,
    Bool.and_self, ↓reduceIte]
  split <;> exact ⟨rfl, rfl, rfl⟩

/-- Batch boundaries do not change the value, precision or unused
fraction of a step carried into the next motion. -/
theorem scrub_batches (sc : Scrub) (first rest : List Deui.App.Motion) :
    sc.travel (first ++ rest) = ({ sc with motion := sc.travel first } : Scrub).travel rest := by
  simp only [Scrub.travel, List.foldl_append]
  rfl

/-- After any batches of a drag, either there was no write at all or
one Undo restores the exact pre-press document and folds. -/
theorem scrub_drag_single_undo (m pressed : Model) (o : Occ) (x y : Float) (d : Density)
    (batches : List (List Deui.App.Motion)) (start : m.scrubStart o x y d = some pressed) :
    let final := batches.foldl (fun cur pts => (cur.scrubTo pts).getD cur) pressed
    if final.typingRun then final.undo.length = m.undo.length + 1 ∧ final.undone.sameDoc m
    else final.undo = m.undo ∧ final.sameDoc m :=
  Laws.scrub_drag_single_undo m pressed o x y d batches start

/-- **Command-clicking a linked drawing graphic jumps to its source**: pressing
with Ctrl/Cmd on a linked shape selects its source occurrence, sets
`reveal = true`, and leaves `doc` untouched. -/
theorem link_press_selects (l : Look) (m : Model) (page : Boxed.Page) (p : Point) (clicks mods : UInt32)
    (sources : Unit → Boxed.Page) (target : LinkTarget) (at_ : Point) (room : Extent) (linkedOcc : Occ)
    (hcmd : (App.Mods.has mods App.Mods.super || App.Mods.has mods App.Mods.control) = true)
    (hlink : Boxed.linkUnder page p = some (target, at_, room))
    (hfind : Boxed.findLinkOcc m.doc (sources ()) target = some linkedOcc) :
    let made := Boxed.pressed l m page p clicks mods sources
    made = { m.select linkedOcc with reveal := true } ∧ made.doc = m.doc :=
  Laws.link_press_selects l m page p clicks mods sources target at_ room linkedOcc hcmd hlink hfind

/-! ## 3. Text & Multi-Line Editing Laws -/

/-- **A text is written as typed**: retyping any text literal in the
document writes its exact UTF-8 bytes so reading `text?` back returns `f.text`. -/
theorem text_written (m : Model) (sel : Selection) (f : Deui.Field)
    (htext : ((m.doc.at? sel.path).bind (·.text?)).isSome = true) :
    ((Model.retype m sel f).at? sel.path).bind (·.text?) = some f.text :=
  Laws.text_written m sel f htext

/-- Typing in an existing text edits the selected line and leaves every
stored place separate from its bytes untouched. The location can be in
a definition reached by any number of references. -/
theorem typed_text (w : Boxed.Window) (sel : Selection) (e : Editing) (c : Char)
    (hq : Laws.quiet w) (hs : w.m.selection = some sel) (he : sel.editing = some e) (line : e.picker = false)
    (ht : ((w.m.doc.at? sel.path).bind (·.text?)).isSome = true) :
    let doc := (w.step (.text c.toString)).m.doc
    let f := (w.m.typedIn sel e).put c.toString
    (doc.find? w.m.library sel.path).bind (·.text?) = some f.text ∧
      ∀ here other, w.m.doc.location? (sel.path ++ [.key Kinds.bytes]) = some here →
        here.apart other → doc.valueAt other = w.m.doc.valueAt other :=
  Laws.typed_text w sel e c hq hs he line ht

/-- Every blob displayed by the editor reads back as exactly those bytes,
including empty blobs and leading zeros. -/
theorem blob_spelling (bytes : List UInt8) :
    Model.parseBlob? (GidText.hex bytes) = some bytes := by
  simp [Model.parseBlob?, GidText.hex, GidText.Tok.chars, Hex.bytes?_bytesChars]

/-- An incomplete byte cannot replace the stored blob. -/
theorem blob_incomplete (m : Model) (path : Path) (bytes : List UInt8) (s : String)
    (atPath : m.at? path = some (.blob bytes)) (bad : Model.parseBlob? s = none) :
    m.writeLine path s = m := by
  simp [Model.writeLine, Model.lineWrites, atPath, Value.text?, Value.u64?, Value.f64?, bad]
  <;> rfl

/-- An integer can be offered as a u64 exactly when it parses and fits.
In particular, an oversized input never wraps to a smaller integer. -/
theorem integer_range (s : String) (n : Nat) :
    Model.parseNat? s = some n ↔ s.toNat? = some n ∧ n < UInt64.size := by
  unfold Model.parseNat?
  cases s.toNat? with
  | none => simp
  | some k =>
    by_cases h : k < UInt64.size
    · simp [Option.filter, h]
      intro e
      exact e ▸ h
    · simp [Option.filter, h]
      intro e
      exact e ▸ Nat.le_of_not_gt h

/-- Editing an integer to a signed or fractional number changes the
kind and the payload together. If either write fails, neither sticks. -/
theorem decimal_edit (m : Model) (path : Path) (v : Value) (n : Nat) (s : String) (x : Float)
    (atPath : m.at? path = some v) (integer : v.u64? = some n) (notText : v.text? = none)
    (decimal : Model.parseFloat? s = some x) (notNat : Model.parseNat? s = none) :
    (m.writeLine path s).doc =
      ((m.doc.set (path ++ [.key Kinds.isa]) (.cell Kinds.f64)).bind fun d =>
        d.set (path ++ [.key Kinds.bytes]) (.blob (Value.bytes8 x.toBits))).getD m.doc := by
  let ws : List Model.Write := [.set (path ++ [.key Kinds.isa]) (.cell Kinds.f64),
    .set (path ++ [.key Kinds.bytes]) (.blob (Value.bytes8 x.toBits))]
  have edit : m.writeLine path s = (m.write ws true).getD m := by
    simp [Model.writeLine, atPath, Model.lineWrites, notText, integer, decimal, notNat, ws]
  rw [edit]
  have result := Model.write_doc m ws true
  simp [ws, Model.Write.madeAll, Model.Write.made] at result
  rw [← result]
  cases m.write ws true <;> rfl

/-- A proposed field name leaves the document and both history stacks
alone. With a supplied ID the name awaits a value. Without one the
whole model stays unchanged. -/
theorem begin_field (m : Model) (path : Path) (name : String) :
    let next := m.beginField path name
    next.doc = m.doc ∧ next.dirty = m.dirty ∧ next.undo = m.undo ∧ next.redo = m.redo ∧
      (if m.ids.isEmpty then next = m else (next.selection.bind (·.newLabel)) = some name) := by
  unfold Model.beginField Model.withFresh
  cases m.ids <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Mapping any character index `i ≤ s.length` to `(row, col)` and back
recovers the exact character index `i`. -/
theorem indexOfLineCol_lineColOf (s : String) (i : Nat) (hi : i ≤ s.toList.length) :
    indexOfLineCol s (lineColOf s i).1 (lineColOf s i).2 = i :=
  ViewLaws.indexOfLineCol_lineColOf s i hi

/-- Pressing `Shift+Return` while editing a writable, non-name text literal
inserts a newline at the caret and updates the text literal in place. -/
theorem shiftReturn_newline (r : Model.Reading) (m : Model) (sel : Selection) (e : Editing)
    (hsel : m.selection = some sel) (hed : sel.editing = some e) (hnp : e.picker = false)
    (hstage : sel.stage = .edge) (hnotname : sel.path.getLast? ≠ some (.key Kinds.name))
    (htxt : ((m.at? sel.path).bind Value.text?).isSome = true)
    (hwr : m.doc.writable m.library sel.path = true) :
    let typed := m.typedIn sel e
    Model.key r m Model.keyReturn App.Mods.shift = Model.retype m sel (typed.put "\n") false :=
  ViewLaws.shiftReturn_newline r m sel e hsel hed hnp hstage hnotname htxt hwr

/-! ## 4. Clipboard & File Protocol Laws (`Progred/Protocol.lean`) -/

/-- Copying a value produces GID text that loads back without error to that
exact value and its reachable definitions. -/
theorem clipping_roundTrip (m : Model) (text : String) (h : Model.clipping m = some text) :
    ∃ sel v, m.selection = some sel ∧ m.at? sel.path = some v ∧
      GidText.load [] text =
        .ok { root := some v, cells := Model.reach m.doc (GidText.mentions v) } :=
  ViewLaws.clipping_roundTrip m text h

/-- **What's copied reads back** to the selected value's root. -/
theorem copied_reads (m : Model) (sel : Selection) (v : Value) (others : List (String × CellId))
    (hs : m.selection = some sel) (ha : m.at? sel.path = some v) :
    ∃ text, Model.clipping m = some text ∧ (GidText.load others text).map (·.root) = .ok (some v) :=
  Laws.copied_reads m sel v others hs ha

/-- **A value pasted in an empty place is there**: pasting a parsed
document at a writable, non-cyclic pending hole places its root value there. -/
theorem pasted_value (m : Model) (sel : Selection) (text : String) (clip : Document) (v : Value)
    (hs : m.selection = some sel) (hed : sel.editing = none) (hstage : sel.stage = .pending)
    (hroot : clip.root = some v) (hwr : m.doc.writable m.library sel.path = true)
    (hset : (m.doc.set sel.path v).isSome = true) (hacyc : Laws.AcyclicAt m.doc sel.path) :
    (Model.pasted m text (some clip)).at? sel.path = some v :=
  Laws.pasted_value m sel text clip v hs hed hstage hroot hwr hset hacyc

/-- Single-line plain text edits the query, even when it was blank.
Choosing an offer is a separate action. -/
theorem paste_query (m : Model) (sel : Selection) (typed : Deui.Field) (choice : Option Nat)
    (text : String) (hs : m.selection = some sel) (he : sel.editing = some (.query typed choice))
    (single : ∀ c ∈ text.toList, c ≠ '\n' ∧ c ≠ '\r') :
    let next := Model.pasted m text none
    next.selection = some { sel with editing := some (.query (typed.put text)) } ∧
      next.doc = m.doc ∧ next.undo = m.undo ∧ next.redo = m.redo :=
  Laws.paste_query m sel typed choice text hs he single

/-- An empty system clipboard only clears the request, even with a
selection or a file prompt open. -/
theorem paste_empty (m : Model) :
    Protocol.paste m "" none = { m with pasteAsked := false } := rfl

/-- Replacing selected text with itself leaves the saved state and both
directions of history intact. -/
theorem paste_same_text (m : Model) (sel : Selection) (caret anchor : Nat) (rested : Bool)
    (hs : m.selection = some sel) (he : sel.editing = some (.line caret anchor rested))
    (edge : sel.stage = .edge) (name : sel.path.getLast? ≠ some (.key Kinds.name))
    (literal : (m.at? sel.path).bind Value.text? =
      some (m.typedIn sel (.line caret anchor rested)).text)
    (writable : m.doc.writable m.library sel.path = true) :
    let line := m.typedIn sel (.line caret anchor rested)
    let next := Model.pasted m line.selected none
    next.doc = m.doc ∧ next.dirty = m.dirty ∧ next.undo = m.undo ∧ next.redo = m.redo := by
  let line := m.typedIn sel (.line caret anchor rested)
  have same : Model.writeLine { m with typingRun := false } sel.path (line.put line.selected).text =
      { m with typingRun := false } := by
    rw [Deui.Field.put_selected]
    obtain ⟨v, hv, ht⟩ := Option.bind_eq_some_iff.mp literal
    have site : ({ m with typingRun := false } : Model).at? sel.path = some v := hv
    change v.text? = some line.text at ht
    simp [Model.writeLine, Model.lineWrites, site, ht]
  have paste : Model.pasted m line.selected none =
      Model.clipboardEdit m sel (line.put line.selected) false := by
    simp [Model.pasted, hs, he, Editing.picker, Model.multiline, edge, name, literal, writable, line]
  dsimp only
  rw [paste]
  simp only [Model.clipboardEdit, Model.retype, Bool.false_eq_true, ↓reduceIte, same]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **A copied line, pasted in a line, puts its text there**. -/
theorem pasted_line (m : Model) (sel : Selection) (caret : Nat) (rested : Bool)
    (text : String) (clip : Document) (v : Value) (s : String)
    (hs : m.selection = some sel) (he : sel.editing = some (.line caret caret rested))
    (hroot : clip.root = some v) (hline : Model.lineOf v = some s)
    (hnolf : ∀ c ∈ s.toList, c ≠ '\n' ∧ c ≠ '\r') :
    let made := Model.pasted m text (some clip)
    (made.selection.bind fun now => now.editing.map (made.typedIn now)) =
      some ((m.typedIn sel (.line caret caret rested)).put s) :=
  Laws.pasted_line m sel caret rested text clip v s hs he hroot hline hnolf

/-- Pasting plain text in a writable text literal replaces the selection
with the entire clipboard, including line breaks. -/
theorem paste_text (m : Model) (sel : Selection) (caret anchor : Nat) (rested : Bool)
    (text : String) (hs : m.selection = some sel)
    (he : sel.editing = some (.line caret anchor rested))
    (edge : sel.stage = .edge) (name : sel.path.getLast? ≠ some (.key Kinds.name))
    (literal : ((m.at? sel.path).bind Value.text?).isSome = true)
    (writable : m.doc.writable m.library sel.path = true) :
    let made := Model.pasted m text none
    (made.selection.bind fun now => now.editing.map (made.typedIn now)) =
      some ((m.typedIn sel (.line caret anchor rested)).put text) := by
  have hp : Model.pasted m text none =
      Model.clipboardEdit m sel ((m.typedIn sel (.line caret anchor rested)).put text) false := by
    simp [Model.pasted, hs, he, Editing.picker, Model.multiline, edge, name, literal, writable]
  dsimp only
  rw [hp]
  exact Model.retype_typed { m with typingRun := false } sel _ false
    (Deui.Field.put_ok _ text (Model.typedIn_line_ok m sel caret anchor rested))

/-- If the clipboard refuses an input's copy, the entire window stays
as it was, including selection, document, prompts and both history stacks. -/
theorem copy_refused (w : Boxed.Window) (event : Deui.App.Event) (clip : Clip)
    (requested : (w.input event).m.copied = some clip) :
    Protocol.finishInput w (w.input event) false = w := by
  simp [Protocol.finishInput, requested]

/-- Cutting a writable acyclic inner value copies it and deletes exactly
that value. Immediate paste restores the exact document at the same key
or position. If the projection hides the hole, no selection remains and
paste leaves the cut document untouched. -/
theorem cut_then_paste_restores (r : Model.Reading) (m : Model) (sel : Selection) (v : Value)
    (l : Location)
    (hs : m.selection = some sel) (hed : sel.editing = none) (hstage : sel.stage = .edge)
    (hprompt : m.prompt = none) (hwr : m.doc.writable m.library sel.path = true)
    (hat : m.doc.at? sel.path = some v) (hloc : m.doc.location? sel.path = some l)
    (hsteps : l.steps ≠ []) (hlands : m.doc.lands l = true)
    (hacyc : Laws.AcyclicAt m.doc sel.path) :
    let cut := Model.perform r m .cut
    ∃ text clip made,
      cut.copied = some (.gid text) ∧
      GidText.load [] text = .ok clip ∧
      ({ m with copied := some (.gid text) } : Model).write [.delete sel.path] = some made ∧
      cut.doc = m.doc.written l none ∧
      let pasted := Protocol.paste (Protocol.copyDelivered cut) text (some clip)
      ((r.drawn (made.vacated sel.path) = false ∧ cut.selection = none ∧ pasted.doc = cut.doc) ∨
        (r.drawn (made.vacated sel.path) = true ∧
          cut.selection.map (fun s => (s.path, s.stage)) = some (sel.path, .pending) ∧
          pasted.doc = m.doc)) :=
  Protocol.cut_then_paste_restores r m sel v l hs hed hstage hprompt hwr hat hloc hsteps hlands hacyc

/-- A pending hole restored by Undo or Redo keeps its exact selection
if visible. Otherwise nothing is selected for the next edit. -/
theorem history_hole (r : Model.Reading) (m : Model) (sel : Selection)
    (selected : m.selection = some sel) (pending : sel.stage = .pending)
    (missing : m.at? sel.path = none) :
    (Model.restStepped r m).selection = if r.drawn m then some sel else none := by
  cases drawn : r.drawn m <;> simp [Model.restStepped, selected, pending, missing, drawn]
  rfl

/-- A successful save marks exactly the document sent to the file clean. -/
theorem save_snapshot (m : Model) (path : String) (others : List (String × CellId)) :
    let request := Protocol.save m path
    let after := request.2 (.ok ())
    after.doc = m.doc ∧ after.dirty = false ∧ GidText.load others request.1 = .ok after.doc :=
  Protocol.save_snapshot m path others

/-- **Save then open gives the exact same document**, clears `dirty`, `prompt`,
and `openAsked`, and records the opened path. -/
theorem save_then_open_doc (m m' : Model) (path : String) (others : List (String × CellId)) :
    let out := Protocol.openText m' path (.ok (Protocol.savePayload m)) others
    out.doc = m.doc ∧ out.dirty = false ∧ out.file = some path ∧
      out.prompt = none ∧ out.openAsked = none :=
  Protocol.save_then_open_doc m m' path others

/-- **Successful save clears `dirty` and preserves `doc`**. -/
theorem save_ok_clears_dirty (m : Model) (path : String) :
    let out := Protocol.saved m path (.ok ())
    out.doc = m.doc ∧ out.dirty = false ∧ out.file = some path ∧
      out.prompt = none ∧ out.saveAsked = none :=
  Protocol.save_ok_clears_dirty m path

/-- Undoing the first write after a successful save returns to the saved
document and clears the unsaved indicator, even while typing. -/
theorem undo_after_save (m : Model) (path : String) (changes : List Change) (typing : Bool) :
    let saved := Protocol.saved m path (.ok ())
    let edited := saved.enact changes typing
    edited.dirty = true ∧ edited.undone.doc = m.doc ∧ edited.undone.dirty = false := by
  intro saved edited
  have own : (typing && saved.typingRun) = false := by cases typing <;> rfl
  refine ⟨?_, (Model.enact_undone saved changes typing own).1.doc, ?_⟩ <;> cases typing <;> rfl

/-- **Failed save leaves `doc` untouched and `dirty` unchanged** and shows the error prompt. -/
theorem save_err_keeps_dirty (m : Model) (path err : String) :
    let out := Protocol.saved m path (.error err)
    out.doc = m.doc ∧ out.dirty = m.dirty ∧ out.file = m.file ∧
      out.saveAsked = none ∧ out.prompt = some (.path .save (.of path) (some err)) :=
  Protocol.save_err_keeps_dirty m path err

/-- **Failed open leaves the document untouched** and shows the error prompt. -/
theorem open_err_keeps_doc (m : Model) (path err : String) :
    let out := Protocol.opened m path (.error err)
    out.doc = m.doc ∧ out.dirty = m.dirty ∧ out.file = m.file ∧
      out.undo = m.undo ∧ out.redo = m.redo ∧
      out.openAsked = none ∧ out.prompt = some (.path .open_ (.of path) (some err)) :=
  Protocol.open_err_keeps_doc m path err

/-! ## Background evaluation and reuse of answers -/

/-- For a fixed evaluator, reusing answers for identical syntax gives
the same answers as running every request again. This applies both to
expressions and to functions used as projections. -/
theorem evaluation_reuse {α : Type} (run : Evaluation.Request → α) :
    (Evaluation.answers run).ok := Evaluation.answers_ok run

/-- A newer edit, already queued or still in this batch, rules out all
answers of the running evaluation, including layouts and errors. -/
theorem superseded_eval (m : Model) (queued : Option Model) (out : Protocol.EvalOutput)
    (h : m.stale = true ∨ queued.isSome = true) : Protocol.finished m queued out = (m, false) :=
  Protocol.superseded_eval m queued out h

/-- With no newer edit waiting, the finished pass supplies all three
answers together and leaves the document alone. -/
theorem current_eval (m : Model) (out : Protocol.EvalOutput) (h : m.stale = false) :
    let reply := Protocol.finished m none out
    let after := if reply.2 then reply.1 else m
    after.doc = m.doc ∧ after.results = out.results ∧ after.layouts.val = out.layouts ∧
      after.projectionErrors.val = out.projErrs :=
  Protocol.current_eval m out h

/-! ## 5. Menus, Commands, Presets, Split Panes, Offers & Libraries -/

/-- Every `Command` appears in the menu bar (`Menu.all`). -/
theorem all_covers_commands (c : Command) : c ∈ Menu.all.flatMap Menu.commands :=
  ViewLaws.all_covers_commands c

/-- Home and End restart the search at opposite ends of the open menu,
skipping disabled entries even when the menu is paged. -/
theorem menu_ends (r : Model.Reading) (m : Model) (menu : Nat) (cursor : Option Nat)
    (opened : m.menu = some (menu, cursor)) (first : Bool) :
    Model.menuKey r m (if first then Model.keyHome else Model.keyEnd) 0 =
      some (m.menuOpened menu (Menu.step (m.menuEnabled menu) none first)) := by
  unfold Model.menuKey
  rw [opened]
  cases first <;> rfl

/-- Every enabled command has the same effect from its shortcut while
any menu is open as it does from the corresponding menu entry. -/
theorem menu_shortcut (r : Model.Reading) (m : Model) (menu : Nat) (cursor : Option Nat)
    (opened : m.menu = some (menu, cursor)) (c : Command) (enabled : m.can c = true) :
    Model.menuKey r m c.shortcut.1.toNat.toUInt32
        (App.Mods.control ||| (if c.shortcut.2 then App.Mods.shift else 0)) =
      some { Model.perform r m.menuClosed c with reveal := true } := by
  have key : Model.shortcut? c.shortcut.1.toNat.toUInt32
      (App.Mods.control ||| (if c.shortcut.2 then App.Mods.shift else 0)) = some c := by
    cases c <;> (try cases ‹Example›) <;> decide
  have stays : (c.shortcut.1.toNat.toUInt32 == Model.keyF10 ||
      c.shortcut.1.toNat.toUInt32 == Model.keyEscape || c.shortcut.1.toNat.toUInt32 == Model.keyTab) = false := by
    cases c <;> (try cases ‹Example›) <;> decide
  simp only [Model.menuKey, opened, stays, Bool.false_eq_true, ↓reduceIte, key, Model.menuCommand, enabled]

/-- Every command's shortcut maps uniquely back to that command via `Menu.keyed?`. -/
theorem keyed_shortcut (c : Command) :
    Menu.keyed? c.shortcut.1.toNat.toUInt32 c.shortcut.2 = some c :=
  ViewLaws.keyed_shortcut c

/-- Pressing a command's shortcut with Ctrl held dispatches directly to `Model.perform`. -/
theorem key_command_perform (r : Model.Reading) (m : Model) (c : Command) :
    Model.key r m c.shortcut.1.toNat.toUInt32
        (App.Mods.control ||| (if c.shortcut.2 then App.Mods.shift else 0)) =
      Model.perform r m c :=
  ViewLaws.key_command_perform r m c

/-- Taking a disabled menu entry leaves the model untouched. -/
theorem menuTaken_disabled (r : Model.Reading) (m : Model) (menu entry : Nat) (c : Command)
    (hat : (m.menuAt? menu).bind (fun x => x.commands[entry]?) = some c) (hdis : m.can c = false) :
    Model.menuTaken r m menu entry = m :=
  ViewLaws.menuTaken_disabled r m menu entry c hat hdis

/-- On a clean document the chosen example is requested immediately. -/
theorem example_clean (r : Model.Reading) (m : Model) (which : Example) (h : m.dirty = false) :
    Model.perform r m (.example which) = { m with openAsked := some (.example which) } := by
  simp only [Model.perform, h, Bool.false_eq_true, ite_false, Model.discarding]

/-- With unsaved edits only the prompt changes. Cancelling leaves the whole
model as it was, and confirming requests exactly the example chosen. -/
theorem example_dirty (r : Model.Reading) (m : Model) (which : Example)
    (hd : m.dirty = true) (hp : m.prompt = none) :
    let asked := Model.perform r m (.example which)
    asked = { m with prompt := some (.discard (.example which) false) } ∧
      Protocol.dialog asked (.discardAnswered (some false)) = m ∧
      Protocol.dialog asked (.discardAnswered (some true)) =
        { m with openAsked := some (.example which) } := by
  rw [Model.perform, ite_eq_left hd]
  refine ⟨rfl, ?_, ?_⟩
  · change ({ m with prompt := none } : Model) = m
    rw [← hp]
  · change ({ m with prompt := none, openAsked := some (.example which) } : Model) =
      { m with openAsked := some (.example which) }
    rw [← hp]

/-- An example opens as a clean, untitled copy with its own history. It
starts in the full view awaiting fresh results and projections. Save must
ask for a filename, even if the previous document had one. -/
theorem example_copy (r : Model.Reading) (m : Model) (doc : Document) :
    let copy := Protocol.exampleOpened m (.ok doc)
    copy.doc = doc ∧ copy.file = none ∧ copy.dirty = false ∧
      copy.undo = [] ∧ copy.redo = [] ∧ copy.selection = none ∧ copy.preset = .all ∧
      copy.stale = true ∧ copy.results = [] ∧ copy.layouts.val = [] ∧ copy.projectionErrors.val = [] ∧
      copy.openAsked = none ∧ copy.saveAsked = none ∧
      (Model.perform r copy .save).prompt = some (.file .save copy.suggestedSaveName false) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- If an example cannot be parsed, only the request is consumed. -/
theorem example_error (m : Model) (problem : String) :
    Protocol.exampleOpened m (.error problem) = { m with openAsked := none } := rfl

/-- Toggling the selected kind changes just that kind's projection in
this pane. The document and the other pane's preset stay put. -/
theorem toggleProjection_perform (r : Model.Reading) (m : Model) (k : CellId)
    (selected : m.projectionKind? = some k) :
    let next := m.perform r .toggleProjection
    next.doc = m.doc ∧ next.split = m.split ∧ next.preset.projected = true ∧
      ∀ j, next.preset.hiddenKinds.contains j =
        if j == k then !(m.preset.hiddenKinds.contains j) else m.preset.hiddenKinds.contains j :=
  ViewLaws.toggleProjection_perform r m k selected

/-- Select All expands a partial text selection in either direction.
The next Select All reaches the active pane's root, even from a query. -/
theorem select_all_text (r : Model.Reading) (m : Model) (s : Selection) (e : Editing)
    (selected : m.selection = some s) (editing : s.editing = some e)
    (partialRange : (m.typedIn s e).lo ≠ 0 ∨ (m.typedIn s e).hi ≠ (m.typedIn s e).text.length) :
    (m.perform r .selectAll).selection =
      some { s with editing := some (e.moved (m.typedIn s e).text.length 0) } := by
  simp [Model.perform, Model.selectText?, selected, editing, guard, partialRange, Field.all]
  rfl

/-- Select All outside a field or with all its text selected takes
the value at the root of this pane. -/
theorem select_all_root (r : Model.Reading) (m : Model)
    (full : ∀ s e, m.selection = some s → s.editing = some e →
      (m.typedIn s e).lo = 0 ∧ (m.typedIn s e).hi = (m.typedIn s e).text.length)
    (existsRoot : (m.at? m.paneRoot).isSome) (visible : r.drawn (m.rest m.paneRoot)) :
    m.perform r .selectAll = m.rest m.paneRoot := by
  have done : m.selectText? = none := by
    cases hs : m.selection with
    | none => simp [Model.selectText?, hs]
    | some s =>
      cases he : s.editing with
      | none => simp [Model.selectText?, hs, he]
      | some e =>
        obtain ⟨lo, hi⟩ := full s e hs he
        simp [Model.selectText?, hs, he, lo, hi, guard]
  simp [Model.perform, done, existsRoot, visible]

/-- Select Parent rests on the enclosing value when it is drawn,
leaving the document untouched and ending any text selection. -/
theorem select_parent (r : Model.Reading) (m : Model) (path : Path)
    (parent : m.parentPath? = some path) (shown : r.drawn (m.rest path) = true) :
    m.perform r .selectParent = m.rest path :=
  ViewLaws.select_parent r m path parent shown

/-- Performing a preset command updates `preset` and leaves the document untouched. -/
theorem preset_perform (r : Model.Reading) (m : Model) :
    let mAll := Model.perform r m .presetAll
    let mPlain := Model.perform r m .presetPlain
    let mRaw := Model.perform r m .presetRaw
    (mAll.preset = .all ∧ mAll.doc = m.doc) ∧
    (mPlain.preset = .plain ∧ mPlain.doc = m.doc) ∧
    (mRaw.preset = .raw ∧ mRaw.doc = m.doc) :=
  ViewLaws.preset_perform r m

/-- In `Raw` preset, every record (including strings, numbers, and booleans)
draws as a raw `{id: value, …}` record. -/
theorem drawn_raw (look : CellId → Option Value) (w : Derived.View) (l : Derived.Label)
    (held : Record) (hval : l.value = .record held) (hraw : w.preset = .raw) :
    Boxed.drawn look w l = Boxed.record look w l.path held.toList :=
  ViewLaws.drawn_raw look w l held hval hraw

/-- In `Raw` preset, any closed defined cell draws as its short ID, never a name. -/
theorem raw_cell_id (look : CellId → Option Value) (w : Derived.View) (l : Derived.Label)
    (c : CellId) (v : Value) (hval : l.value = .cell c) (hclosed : l.opened = false)
    (hdef : look c = some v) (hraw : w.preset = .raw) :
    Boxed.drawn look w l = Boxed.dim c.short :=
  ViewLaws.raw_cell_id look w l c v hval hclosed hdef hraw

/-- In `Plain` preset, any non-literal kinded record draws via generic `kinded`
(with domain and custom projections disabled). -/
theorem drawn_plain (look : CellId → Option Value) (w : Derived.View) (l : Derived.Label)
    (held : Record) (k : CellId) (hval : l.value = .record held) (hplain : w.preset = .plain)
    (hkind : l.value.kind? = some k)
    (hnonlit : !(((l.value.text?.isSome || l.value.u64?.isSome || l.value.f64?.isSome) &&
        held.toList.length == 2) ||
        l.value.literal? Kinds.bool == some [1] ||
        l.value.literal? Kinds.bool == some [0])) :
    Boxed.drawn look w l = Boxed.kinded look w l.path k held.toList :=
  ViewLaws.drawn_plain look w l held k hval hplain hkind hnonlit

private theorem rested_view (r : Model.Reading) (m : Model) (p : Path) :
    let next := Model.restDrawn r m p
    next.focus = m.focus ∧ next.trail = m.trail ∧ next.doc = m.doc ∧ next.extraLib = m.extraLib := by
  rw [Model.restDrawn]
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact rested_view r m p.dropLast
termination_by p.length
decreasing_by
  rename_i h
  cases p with
  | nil => simp at h
  | cons _ _ => simp

private theorem visit_view (r : Model.Reading) (m : Model) (d : Visit) (trail : List Visit) :
    let next := Model.visit r m d trail
    next.focus = d.focus ∧ next.trail = trail ∧ next.doc = m.doc ∧ next.extraLib = m.extraLib := by
  unfold Model.visit
  cases d.selection with
  | some path => exact rested_view r _ path
  | none => exact ⟨rfl, rfl, rfl, rfl⟩

/-- Outline navigation visits the stored occurrence without changing
document or editing history. Selecting the declaration already in focus
does not add another Back entry; a new focus remembers the old visit. -/
theorem outline_visit (r : Model.Reading) (m : Model) (b : Browser) (d : Visit)
    (outline : b.view = .outline) :
    let next := Model.browseReply r m { browser := b, visit := some d }
    next.focus = d.focus ∧
      next.trail = (if m.focus == d.focus then m.trail else m.here :: m.trail) ∧
      next.doc = m.doc ∧ next.undo = m.undo ∧ next.redo = m.redo ∧ next.dirty = m.dirty := by
  let closed : Model := { m with prompt := none, drag := none }
  let trail := if m.focus == d.focus then m.trail else m.here :: m.trail
  have place := visit_view r closed d trail
  have silent := Laws.visit_silent r closed d trail
  simp only [Model.browseReply, outline, beq_self_eq_true, Bool.true_and]
  exact ⟨place.1, place.2.1, silent.doc, silent.undo, silent.redo, silent.dirty⟩

/-- Back skips any number of missing places in a single jump, stops at
the first available one and keeps the older visits. -/
theorem back_skips_missing (r : Model.Reading) (m : Model) (missing : List Visit)
    (dest : Visit) (older : List Visit) (trail : m.trail = missing ++ dest :: older)
    (gone : ∀ v ∈ missing, v.available m.doc m.extraLib.val = false)
    (live : dest.available m.doc m.extraLib.val) :
    Model.perform r m .goBack = Model.visit r m dest older := by
  simp only [Model.perform, Model.goBack, Model.backTrail, trail]
  rw [List.dropWhile_append_of_pos (by intro v hv; simp [gone v hv])]
  simp [live]

/-- Following a definition remembers the source view and selection.
Back returns to that source when it exists, consuming just one visit. -/
theorem definition_back (r : Model.Reading) (m : Model) (f : Display.Focus)
    (target : m.definitionTarget? = some f) (source : m.here.available m.doc m.extraLib.val) :
    let next := Model.perform r m .goDefinition
    let back := Model.perform r next .goBack
    next.focus = some f ∧ next.trail = m.here :: m.trail ∧
      back.focus = m.focus ∧ back.trail = m.trail := by
  let next := Model.perform r m .goDefinition
  have opened : next.focus = some f ∧ next.trail = m.here :: m.trail ∧
      next.doc = m.doc ∧ next.extraLib = m.extraLib := by
    simp only [next, Model.perform, Model.goDefinition, target]
    exact visit_view r m _ _
  refine ⟨opened.1, opened.2.1, ?_⟩
  rw [back_skips_missing r next [] m.here m.trail opened.2.1 (by simp)
      (by rw [opened.2.2.1, opened.2.2.2]; exact source)]
  have returned := visit_view r next m.here m.trail
  exact ⟨returned.1, returned.2.1⟩

/-- Back navigates through the current document. Even when edits have
intervened, it neither rolls them back nor consumes an undo or redo step. -/
theorem back_keeps_edits (r : Model.Reading) (m : Model) :
    let back := Model.perform r m .goBack
    back.doc = m.doc ∧ back.undo = m.undo ∧ back.redo = m.redo ∧ back.dirty = m.dirty := by
  simp only [Model.perform, Model.goBack]
  cases m.backTrail with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons v trail =>
    have h := Laws.visit_silent r m v trail
    exact ⟨h.doc, h.undo, h.redo, h.dirty⟩

/-- Inspecting library cells, copying an ID and jumping to a use cannot
insert a reference, change any definition or mark the document dirty. -/
theorem browse_no_edit (r : Model.Reading) (m : Model) (answer : Model.BrowseReply) :
    let next := Model.browseReply r m answer
    next.doc = m.doc ∧ next.undo = m.undo ∧ next.redo = m.redo ∧ next.dirty = m.dirty := by
  unfold Model.browseReply
  cases answer.visit with
  | none => exact ⟨rfl, rfl, rfl, rfl⟩
  | some dest =>
    let trail := if answer.browser.view == .outline && m.focus == dest.focus then m.trail else m.here :: m.trail
    have h := Laws.visit_silent r { m with prompt := none, drag := none } dest trail
    exact ⟨h.doc, h.undo, h.redo, h.dirty⟩

/-- The reference list preserves the order and multiplicity of all
reachable uses of this cell, including field keys and repeated names. -/
theorem reference_targets (m : Model) (c : CellId) :
    (Graph.rows m (.references c)).map (·.target) =
      ((Graph.reachable m).filter (·.cell == c)).map Graph.Destination.showUse := by
  simp only [Graph.rows]
  induction Graph.reachable m with
  | nil => rfl
  | cons u rest ih =>
    by_cases same : u.cell = c <;> simp [same] <;> simpa using ih

/-- Opening a result, even after filtering or reordering, requests the
precise path of the use shown in that row. Its text need not be unique. -/
theorem reference_choice (r : Model.Reading) (m : Model) (b : Browser) (i : Nat)
    (row : Graph.Row) (u : Graph.Use) (found : (m.browseRows b)[i]? = some row)
    (target : row.target = .showUse u) :
    (Model.chooseRow r m b i).visit.bind (·.selection) = some u.path := by
  simp only [Model.chooseRow, found, target]
  rfl

/-- A selected result stays in the visible range at any positive row
capacity, including after a resize or a change of row height. -/
theorem browser_choice_visible (b : Browser) (capacity count : Nat)
    (room : 0 < capacity) (valid : b.choice < count) :
    b.firstRow capacity count ≤ b.choice ∧ b.choice < b.firstRow capacity count + capacity := by
  unfold Browser.firstRow
  omega

/-- A definition opened from the browser has a path to the requested
cell, even if another cell has the very same displayed name. -/
theorem browsed_definition (m : Model) (c : CellId) (f : Display.Focus)
    (found : Graph.definition? m c = some f) :
    m.doc.location? f.path = some f.place ∧ f.place.start = .cell c ∧ (m.at? f.path).isSome := by
  unfold Graph.definition? at found
  simp [Option.bind_eq_some_iff] at found
  obtain ⟨u, _, place, path, guardOK, rfl⟩ := found
  refine ⟨path, ?_⟩
  obtain ⟨_, ok⟩ := guardOK
  unfold guard at ok
  split at ok
  · assumption
  · cases ok

/-- Opening a selection beside the document changes no stored value,
history, saved status or selection. The other view starts at that location. -/
theorem open_beside (r : Model.Reading) (m : Model) (f : Display.Focus)
    (target : m.focusTarget? = some f) :
    let next := m.perform r .openBeside
    next.doc = m.doc ∧ next.undo = m.undo ∧ next.redo = m.redo ∧ next.dirty = m.dirty ∧
      next.selection = m.selection ∧ (Editor.otherModel next).focus = some f := by
  cases h : m.split <;> simp [Model.perform, Model.openFocusBeside, target, Editor.otherModel, Model.dirty, h] <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Kind authoring beside the original occurrence is the same ordinary
focus operation: no document change and an exact shared definition
in the inactive pane. -/
theorem open_kind_beside (r : Model.Reading) (m : Model) (f : Display.Focus)
    (target : m.kindBesideTarget? = some f) :
    let next := m.perform r .editKindBeside
    next.doc = m.doc ∧ next.undo = m.undo ∧ next.redo = m.redo ∧ next.dirty = m.dirty ∧
      next.selection = m.selection ∧ (Editor.otherModel next).focus = some f := by
  cases h : m.split <;> simp [Model.perform, Model.openFocusBeside, target, Editor.otherModel, Model.dirty, h] <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- A focused pane reads the current value through its original path.
If an intervening cell reference changes where edits would land, the
pane has no value to edit. -/
theorem focused_value (m : Model) (f : Display.Focus) (focused : m.focus = some f) :
    m.viewEntries = [.whole (if m.doc.location? f.path = some f.place then m.at? f.path else none) f.path (Display.hintAt m.doc m.extraLib.val f.path)] := by
  rw [Model.viewEntries, focused]
  rfl

/-- Folding in either pane leaves the folds of the opposite pane alone. -/
theorem pane_folds (m : Model) (fs : List (Path × Bool)) (preset : Preset) (right : Bool)
    (hsplit : m.split = some (preset, right)) :
    (m.folding fs).paneFolds = fs ∧
      (Editor.otherModel (m.folding fs)).paneFolds = (Editor.otherModel m).paneFolds := by
  refine ⟨Model.folding_current m fs, ?_⟩
  have hs : (m.folding fs).split = some (preset, right) := hsplit
  have hf : (m.folding fs).folds =
      (if m.onRight then {m.folds with right := fs} else {m.folds with left := fs}) := rfl
  cases right <;> simp [Editor.otherModel, hs, hsplit, Model.paneFolds, Model.onRight, hf]

/-- Toggling split view flips `split.isSome` and leaves doc, selection, and preset untouched. -/
theorem splitPane_perform (r : Model.Reading) (m : Model) :
    let m' := Model.perform r m .splitPane
    m'.split.isSome = !m.split.isSome ∧ m'.doc = m.doc ∧ m'.selection = m.selection ∧ m'.preset = m.preset :=
  ViewLaws.splitPane_perform r m

/-- Switching split panes swaps active and inactive presets and leaves `doc` untouched. -/
theorem switchPane_perform (r : Model.Reading) (m : Model) :
    match m.split with
    | some (other, right) =>
      let m' := Model.perform r m .switchPane
      m'.preset = other ∧ m'.split = some (m.preset, !right) ∧ m'.doc = m.doc
    | none => Model.perform r m .switchPane = m :=
  ViewLaws.switchPane_perform r m

/-- The inactive split pane's kept layout equals laying out the document from nothing under the other preset and at its current focus. -/
theorem split_other_eq (w : Boxed.Window) (k : Boxed.Kept (Boxed.paneSetting w.d w.width true) (Editor.otherModel w.m))
    (h : w.other = some k) :
    k.pieces = Boxed.pieces (Boxed.paneSetting w.d w.width true) w.m.doc (Editor.otherModel w.m).seen w.m.selection :=
  ViewLaws.split_other_eq w k h

/-- A new library has two empty lists and a new definition has its own
empty field list. Its projection is initially absent. -/
theorem authoring_lists :
    (Model.initialRecord Kinds.library).field? Kinds.defs = some (.list .nil) ∧
    (Model.initialRecord Kinds.library).field? Kinds.functions = some (.list .nil) ∧
    (Model.initialRecord Kinds.def_).field? Kinds.fields = some (.list .nil) ∧
    (Model.initialRecord Kinds.def_).field? Kinds.projection = none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Prioritizing library constructors, layouts or fields on a blank query
preserves every choice with its original edit, including duplicate names. -/
theorem authoring_choices (m : Model) (path : Path) (choices : List Model.Offer) :
    (m.contextualOffers path "" choices).Perm choices := by
  exact List.filter_append_perm _ _

/-- A field declared by the enclosing definition is offered by identity
in its projection, even if another cell has the same name. A field already
in scope as a local keeps its binding offer. -/
theorem projection_field_offer (m : Model) (path : Path) (c : CellId)
    (part : path.getLast? = some (.key Builtin.Layout.partField))
    (projected : m.preset ≠ .raw) (owner : Value) (definition : m.projectionOwner? path = some owner)
    (declared : c ∈ Derived.cellsOf (owner.field? Kinds.fields))
    (unbound : (m.bindingsAt path).any (·.1 == c) = false) :
    { Model.referenceOffer path c (m.doc.shown m.library c) "field" with action := .field } ∈
      m.cellOffers path := by
  unfold Model.cellOffers
  apply List.mem_append_left
  apply List.mem_append_right
  apply List.mem_map_of_mem
  have inFields : c ∈ m.projectionFields path := by
    simp [Model.projectionFields, projected, part, definition, declared]
  exact List.mem_filter.mpr ⟨List.mem_eraseDups.mpr inFields, by simp [unbound]⟩

/-- Before anything is typed in an empty projected document, the picker
offers the two built-in kinds, the library templates in order, and the
three basic constructors. -/
theorem start_offers (m : Model) (empty : m.doc.root = none) (projected : m.preset ≠ .raw) :
    (m.valueOffers [] "").map (·.text) =
      ["notebook", "library"] ++ m.startingPoints.map (·.1) ++ ["list", "record", "cell"] := by
  have hs : m.starting [] = true := by simp [Model.starting, empty, projected]
  simp only [Model.valueOffers, hs, show "".isEmpty = true from rfl, Bool.and_true, ite_true,
    Model.startOffers, List.map_append, Model.templates, List.map_map]
  rfl

/-- Return on the untouched picker at an empty projected root takes the
first offer and opens a notebook. -/
theorem start_return (r : Model.Reading) (m : Model) (empty : m.doc.root = none)
    (projected : m.preset ≠ .raw) :
    (m.openAt []).key r Model.keyReturn 0 = (m.openAt []).putNew [] Kinds.notebook := by
  have hs : (m.openAt []).starting [] = true := by
    change m.starting [] = true
    simp [Model.starting, empty, projected]
  let opened := m.openAt []
  change (if !opened.starting [] then _ else opened.commit) = _
  rw [show opened.starting [] = true from hs]
  change opened.commit = _
  have offers : opened.offers = opened.startOffers := by
    change opened.valueOffers [] "" = _
    rw [Model.valueOffers, ite_eq_left (by rw [show opened.starting [] = true from hs]; rfl)]
  unfold Model.commit
  rw [offers]
  rfl

/-- Leaving the only hole of an empty notebook clears the selection when
the entries list has no mark, even when Select All can select the book. -/
theorem leave_empty_notebook (r : Model.Reading) (m : Model) (p : Position)
    (sel : Selection) (entry : sel.path = Display.entryAt p) (pending : sel.stage = .pending)
    (empty : m.at? Display.entriesPath = some (.list .nil))
    (entries : r.drawn (m.rest Display.entriesPath) = false) :
    m.leave r sel = m.selecting none := by
  have parent : Model.parent? (Display.entryAt p) = some (Display.entriesPath, .element p) := rfl
  have positions : m.positionsAt Display.entriesPath = [] := by rw [Model.positionsAt, empty]; rfl
  unfold Model.leave
  rw [entry, parent]
  simp only [pending, show (Stage.pending == Stage.label) = false from rfl, Bool.false_eq_true,
    ↓reduceIte, positions]
  rw [show Model.neighbor [] p (!sel.insertedBefore) = none by cases sel.insertedBefore <;> rfl]
  simp [entries]

/-- Every visible library cell declaring a nonempty name and a starting
value contributes that template to an empty projected document. -/
theorem library_start (m : Model) (empty : m.doc.root = none) (projected : m.preset ≠ .raw)
    (c : CellId) (v value : Value) (name : String)
    (visible : m.doc.definition? c = none) (defined : m.library.lookup c = some v)
    (kind : v.kind? = some Kinds.startingPoint)
    (named : (v.field? Kinds.name).bind Value.text? = some name) (nonempty : name ≠ "")
    (initial : v.field? Kinds.value = some value) :
    Model.templateOffer name value ∈ m.valueOffers [] "" := by
  have member : (c, v) ∈ m.library := by
    obtain ⟨_, _, h, _⟩ := List.lookup_eq_some_iff.mp defined
    rw [h]
    simp
  have point : (name, value) ∈ m.startingPoints := by
    unfold Model.startingPoints
    refine List.mem_filterMap.mpr ⟨c, List.mem_eraseDups.mpr
      (List.mem_filterMap.mpr ⟨(c, v), member, ?_⟩), ?_⟩
    · simp [kind]
    · simp [visible, defined, kind, named, nonempty, initial, guard]
  have hs : m.starting [] = true := by simp [Model.starting, empty, projected]
  rw [Model.valueOffers, ite_eq_left (by rw [hs]; rfl)]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨(name, value), point, rfl⟩))

/-- Taking a template writes exactly its value at the root. All definitions
survive unchanged and a single undo restores the previous document. -/
theorem template_taken (m : Model) (name : String) (value : Value) :
    let after := (Model.templateOffer name value).take m
    after.doc = { m.doc with root := some value } ∧
      after.past = m.doc :: m.past ∧ after.undone.doc = m.doc := by
  let changes : List Change := [.write ⟨.root, []⟩ (some value)]
  let made := m.enact changes false
  have hw : m.write [.set [] value] = some made := rfl
  have ht : m.put [] value = made.settle [] := by unfold Model.put; simp only [Model.labelWrites, List.getLast?_nil, List.nil_append, hw]; rfl
  dsimp only [Model.templateOffer]
  rw [ht]
  have h := Laws.settle_fold made [] 32
  refine ⟨h.doc.trans rfl, ?_, (Model.enact_undone_of_doc m _ changes false (Or.inl rfl) h.doc h.undo).doc⟩
  unfold Model.past
  rw [h.doc, h.undo]
  exact m.enact_past changes false (Or.inl rfl)

private theorem subsequence_found (qs cs : List Char) (ordered : qs.Sublist cs)
    (i : Nat) (found : List Nat) : (Model.subsequence qs cs i found).isSome = true := by
  induction cs generalizing qs i found with
  | nil => cases ordered; rfl
  | cons c cs ih =>
    cases qs with
    | nil => rfl
    | cons q qs =>
      rw [Model.subsequence]
      split
      · exact ih _ ordered.of_cons_cons _ _
      · rcases List.sublist_cons_iff.mp ordered with h | ⟨_, h, _⟩
        · exact ih _ h _ _
        · cases h; contradiction

/-- Every abbreviation whose letters occur in order in the name is a
match, ignoring case. Repeated letters must occur separately. -/
theorem abbreviation_found (query name : String)
    (ordered : query.toLower.toList.Sublist name.toLower.toList) :
    (Model.matchRank query name).isSome = true := by
  unfold Model.matchRank
  split
  · rfl
  · next h =>
    simp only [Model.nameMatch?, ite_eq_right h, Option.isSome_map]
    split
    · rfl
    · exact subsequence_found _ _ ordered _ _

/-- Typing a name at an empty root still reaches every matching constructor,
kind and named cell, as well as the matching templates. A leading quote
enters literal text instead. -/
theorem root_search (m : Model) (empty : m.doc.root = none) (projected : m.preset ≠ .raw)
    (query : String) (typed : query.isEmpty = false) (unquoted : query.startsWith "\"" = false)
    (o : Model.Offer) (matchesName : (Model.matchRank query o.text).isSome = true)
    (offered : o ∈ m.templates ∨ o ∈ Model.basicOffers [] ∨ o ∈ m.cellOffers [] ∨
      ∃ k name, (k, name) ∈ m.kindsOffered ∧
        o = ⟨name, "record", .construct k, none, fun m => m.putNew [] k⟩) :
    o ∈ m.valueOffers [] query := by
  have hs : m.starting [] = true := by simp [Model.starting, empty, projected]
  have rank : Model.matchRank query o.text = some 0 ∨ Model.matchRank query o.text = some 1 ∨
      Model.matchRank query o.text = some 2 := by
    simp only [Model.matchRank, typed, Bool.false_eq_true, ↓reduceIte] at matchesName ⊢
    cases hits : Model.nameMatch? query o.text with
    | none => simp [hits] at matchesName
    | some hit =>
      cases hit with
      | contiguous i _ => cases i <;> simp [Model.NameMatch.rank]
      | scattered _ => simp [Model.NameMatch.rank]
  have noField (c : CellId) : ((none : Option Step) == some (.key c)) = false := rfl
  simp only [Model.valueOffers, hs, typed, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    Model.queriedOffers, unquoted, List.getLast?_nil, noField, show m.listSlot [] Kinds.def_ Kinds.fields = false from rfl]
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  simp only [Model.contextualOffers, typed, Bool.false_eq_true, ↓reduceIte]
  apply List.mem_append_left
  have kinds : o ∈ m.templates ∨ o ∈ Model.basicOffers [] ∨ o ∈ m.cellOffers [] ∨
      o ∈ (m.kindsOffered.map fun (k, name) => (⟨name, "record", .construct k, none, fun m => m.putNew [] k⟩ : Model.Offer)) := by
    rcases offered with h | h | h | ⟨k, name, h, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (List.mem_map.mpr ⟨(k, name), h, rfl⟩)))
  simp only [Model.searchOffers_eq, Model.mem_exactOffers, typed, Bool.false_eq_true, ↓reduceIte, List.mem_append,
    List.mem_filter, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  grind only

/-- In a nonempty name search, all exact matches come before every partial
match, even when a template and an ordinary value share a name. -/
theorem exact_offers_first (query : String) (typed : query.isEmpty = false)
    (templates makers kinds cells : List Model.Offer) :
    ∃ front rest, Model.searchOffers query templates makers kinds cells = front ++ rest ∧
      (∀ o, o ∈ front ↔ o ∈ (templates ++ cells ++ kinds ++ makers) ∧ o.text = query) ∧
      ∀ o ∈ rest, o.text ≠ query := by
  rw [Model.searchOffers_eq]
  dsimp only
  rw [ite_eq_right (by simp [typed])]
  refine ⟨_, _, rfl, ?_, ?_⟩
  · exact Model.mem_exactOffers query templates makers kinds cells
  · intro o h
    simp only [List.mem_append, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at h
    rcases h with (h | h) | h <;> exact h.2.2

/-- Finishing a kind's name keeps its constructors ahead of references
to its definition. All matching definitions are still available. -/
theorem records_before_definitions (query : String) (typed : query.isEmpty = false)
    (templates makers kinds cells : List Model.Offer) :
    ∃ before after, Model.searchOffers query templates makers kinds cells =
      before ++ kinds.filter (·.text == query) ++
        (cells.filter (·.text == query)).filter (·.action == .definition) ++ after := by
  simp only [Model.searchOffers_eq, typed, Bool.false_eq_true, ↓reduceIte, Model.exactOffers,
    List.partition_eq_filter_filter]
  rw [List.append_assoc]
  exact ⟨_, _, rfl⟩

/-- An exact name search in an expression offers a reference to the
innermost matching binding first, even if another cell has the same name. -/
theorem local_reference_first (m : Model) (path : Path) (query : String)
    (typed : query.isEmpty = false) (c : CellId)
    (found : (m.bindingsAt path).find? (·.2 == query) = some (c, query))
    (makers kinds : List Model.Offer) :
    (Model.searchOffers query [] makers kinds (m.cellOffers path)).head? =
      some (Model.referenceOffer path c query "local") := by
  have first (names : List (CellId × String))
      (h : names.find? (·.2 == query) = some (c, query)) (rest : List Model.Offer) :
      (((names.map (Model.bindingOffer path (m.bindingsAt path)) ++ rest).filter
        (fun o : Model.Offer => o.text == query)).filter (not ∘ (·.action == .definition))).head? =
        some (Model.referenceOffer path c query "local") := by
    induction names with
    | nil => simp at h
    | cons pair tail ih =>
      obtain ⟨id, name⟩ := pair
      by_cases eq : name = query
      · simp [List.find?, eq] at h
        have separate : (Model.OfferAction.insert == .definition) = false := rfl
        simp [Model.bindingOffer, Model.referenceOffer, eq, h, found, separate]
      · have miss : (name == query) = false := by simp [eq]
        simp [List.find?, miss] at h
        simpa [Model.bindingOffer, Model.referenceOffer, miss] using ih h
  simp only [Model.searchOffers_eq, typed, Bool.false_eq_true, ↓reduceIte, List.nil_append,
    Model.exactOffers, List.partition_eq_filter_filter, List.filter_nil, Model.cellOffers,
    List.append_assoc, List.head?_append, first _ found, Option.some_or]

/-- Changing a binary operator keeps its left and right operands in
place. The edit changes the function and moves those two values to the
new keys, provided neither destination already has a value. -/
theorem change_operator (m : Model) (path : Path) (call : Value) (old new : CellId)
    (f g : Builtin.Function) (a b x y : CellId) (left right : Value)
    (parent : m.at? path.dropLast = some call)
    (current : call.field? Kinds.function = some (.cell old))
    (before : Builtin.function? old = some f) (after : Builtin.function? new = some g)
    (infixBefore : f.symbol.isNone = false) (infixAfter : g.symbol.isNone = false)
    (src : f.params.map Prod.fst = [a, b]) (dst : g.params.map Prod.fst = [x, y])
    (lhs : call.field? a = some left) (rhs : call.field? b = some right)
    (freeLeft : call.field? x = none) (freeRight : call.field? y = none) :
    let key (k : CellId) := path.dropLast ++ [.key k]
    (m.chooseFunction path new).doc =
      (Model.Write.madeAll m.doc [.set path (.cell new), .delete (key a), .set (key x) left,
        .delete (key b), .set (key y) right]).getD m.doc := by
  have two (ps : List (CellId × String)) (i j : CellId) (h : ps.map Prod.fst = [i, j]) :
      ∃ s t, ps = [(i, s), (j, t)] := by
    match ps with
    | [(k, s), (l, t)] => simp at h; exact ⟨s, t, by simp [h]⟩
    | [] | [_] | _ :: _ :: _ :: _ => simp at h
  obtain ⟨_, _, hf⟩ := two _ _ _ src
  obtain ⟨_, _, hg⟩ := two _ _ _ dst
  have moves : Model.operatorMoves path.dropLast call new =
      [.delete (path.dropLast ++ [.key a]), .set (path.dropLast ++ [.key x]) left,
       .delete (path.dropLast ++ [.key b]), .set (path.dropLast ++ [.key y]) right] := by
    simp [Model.operatorMoves, current, before, after, infixBefore, infixAfter, hf, hg,
      Model.moveOperand, lhs, rhs, freeLeft, freeRight]
  simp only [Model.chooseFunction, parent, Option.map_some, moves, Option.getD_some,
    ← Model.write_doc m _ false]
  split
  · next hw => rw [hw]; rfl
  · next made hw => rw [hw]; split <;> rfl

/-- Any offer declared in `Kinds.offers` on a field cell `l` appears in `Model.valueOffers`. -/
theorem customOffers_included (m : Model) (path : Path) (l : CellId) (def_ : Value)
    (items : List (Position × Value)) (v : Value)
    (hlast : path.getLast? = some (.key l))
    (hnname : l ≠ Kinds.name) (hnisa : l ≠ Kinds.isa)
    (hdef : m.doc.lookup? m.library l = some def_)
    (hoffs : def_.field? Kinds.offers = some (.list (Ordered.ofList items)))
    (hmem : v ∈ (Ordered.ofList items).toList.map (·.2)) :
    Model.customOfferOf m path v ∈ Model.valueOffers m path "" :=
  ViewLaws.customOffers_included m path l def_ items v hlast hnname hnisa hdef hoffs hmem

/-- Opening a file replaces the previous document's libraries and answers.
Definitions supplied on the command line remain ahead of the new libraries. -/
theorem open_libraries (m : Model) (path : String) (doc : Document) (libs : Library) :
    let after := Protocol.opened m path (.ok doc) libs
    after.doc = doc ∧ after.library = (m.sessionLib ++ libs) ++ Builtin.library ∧
      after.results = [] ∧ after.layouts.val = [] ∧ after.projectionErrors.val = [] ∧
      after.dirty = false := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Merging an external library resolves its cells without shadowing document definitions. -/
theorem library_merge_lookup (doc : Document) (extra base : Library) (c : CellId) (v : Value)
    (hnone : doc.definition? c = none)
    (hfind : extra.find? (·.1 == c) = some (c, v)) :
    doc.lookup? (Library.merge extra base) c = some v :=
  ViewLaws.library_merge_lookup doc extra base c v hnone hfind

/-- The page kept across edits is the page drawn entry by entry with
the editor's unrestricted document and library lookup. -/
theorem projected_page {s : Boxed.Setting} {m : Model} (k : Boxed.Kept s m) :
    k.pieces = Boxed.projectedPieces s m :=
  k.projected

/-! ## Editing projected records -/

/-- Ctrl+Return on a writable record opens a blank label at that
record, without changing the document, when the view draws the prompt. -/
theorem controlReturn_field (r : Model.Reading) (m : Model) (p : Path) (held : Record)
    (hs : m.selection = some { path := p }) (hr : m.at? p = some (.record held))
    (hw : m.doc.writable m.library p = true) (hd : r.drawn (m.openAt p .label) = true) :
    let next := Model.key r m Model.keyReturn App.Mods.control
    next.doc = m.doc ∧ next.selection = some { path := p, stage := .label, editing := some (Model.picker "") } :=
  ViewLaws.controlReturn_field r m p held hs hr hw hd

/-- In All Projections a custom layout draws the record. Fields
absent from all alternatives follow it. Each alternative supplies
the fields mentioned only by its siblings. -/
theorem custom_projection (look : CellId → Option Value) (w : Derived.View) (l : Derived.Label)
    (held : Record) (k : CellId) (node : Node) (hv : l.value = .record held) (hall : w.preset = .all)
    (hk : l.value.kind? = some k)
    (custom : k ∉ [Kinds.text, Kinds.u64, Kinds.f64, Kinds.bool, Kinds.notebook, Kinds.section_,
      Kinds.evaluation, Kinds.lambda, Kinds.let_, Kinds.call, Kinds.valueWrapper])
    (hp : Derived.projection look w.layouts k = some node) :
    Boxed.drawn look w l = Boxed.withFields look w l.path held.toList (Boxed.layoutFields node)
      (Boxed.layout look w l.path held.toList node) :=
  ViewLaws.custom_projection look w l held k node hv hall hk custom hp

/-- A stored field of a custom record keeps its child's editing stop at
every width, even when the alternatives put different fields first. Only
the kind may be implicit. -/
theorem custom_field_visible (look : CellId → Option Value) (w : Derived.View) (l : Derived.Label)
    (held : Record) (k : CellId) (node : Node) (hv : l.value = .record held) (hall : w.preset = .all)
    (hk : l.value.kind? = some k)
    (custom : k ∉ [Kinds.text, Kinds.u64, Kinds.f64, Kinds.bool, Kinds.notebook, Kinds.section_,
      Kinds.evaluation, Kinds.lambda, Kinds.let_, Kinds.call, Kinds.valueWrapper])
    (hp : Derived.projection look w.layouts k = some node)
    (key : CellId) (v : Value) (stored : (key, v) ∈ held.toList) (explicit : key ≠ Kinds.isa)
    (style : Look) (kids : Array (Box Mark)) :
    ∃ i, Derived.slotOf held.toList key = some i ∧
      ∀ child o, kids[i]? = some child → ProjectionFields.Visible o child →
        ProjectionFields.Visible o ((Boxed.drawn look w l).box style kids) := by
  rw [custom_projection look w l held k node hv hall hk custom hp]
  exact ProjectionFields.projected look w l.path held.toList node key v stored explicit style kids

/-- Splitting a root notebook keeps its entries as separate parts. The
last part has each other stored field at its original path and value. -/
theorem notebook_fields (root : Option Value) (items : Elements)
    (book : Display.notebookEntries? root = some items) (key : CellId) (v : Value)
    (stored : root.bind (·.field? key) = some v) (extra : key ≠ Kinds.entries) (explicit : key ≠ Kinds.isa) :
    let last := Display.Entry.end_ (Display.notebookFields root)
    Display.entries root = items.toList.map Entries.part ++ [last] ∧
      (Derived.seed last).path = [] ∧ (Derived.seed last).value.field? key = some v := by
  refine ⟨Entries.entries_some _ _ book, ?_⟩
  have keep : (Display.notebookFields root).get? key = some v := by
    obtain ⟨fields, rfl, _, _⟩ := Entries.notebook_record root items book
    rw [Display.notebookFields, Ordered.get?_erase_other _ _ _ _ explicit,
      Ordered.get?_erase_other _ _ _ _ extra]
    exact stored
  simp only [Derived.seed, Value.field?, Ordered.get?_set_other _ _ _ _ _ extra, keep, and_self]

/-- Writing anywhere in another field of a root notebook updates just
the final part, leaving every entry in place. -/
theorem notebook_field_edit (m : Model) (items : Elements)
    (book : Display.notebookEntries? m.doc.root = some items)
    (key : CellId) (extra : key ≠ Kinds.entries) (explicit : key ≠ Kinds.isa)
    (rest : TreePath) (w : Option Value) :
    let place : Location := ⟨.root, .key key :: rest⟩
    Entries.edits m (.change (.write place w)) =
      [.update items.size [.replace (.end_ (Display.notebookFields (m.doc.written place w).root))]] := by
  cases rest with
  | nil => simp [Entries.edits, book, Entries.fieldEdit, extra, explicit]
  | cons s _ => cases s <;> simp [Entries.edits, book, Entries.fieldEdit, extra, explicit]

/-- A kind shown as fields uses the ordinary record form at every occurrence.
Other custom kinds keep their layouts, including their extra fields. -/
theorem projection_except (look : CellId → Option Value) (w : Derived.View) (l : Derived.Label)
    (held : Record) (k : CellId) (node : Node) (hv : l.value = .record held)
    (hidden : List CellId) (filtered : w.preset = .exceptKinds hidden)
    (hk : l.value.kind? = some k)
    (custom : k ∉ [Kinds.text, Kinds.u64, Kinds.f64, Kinds.bool, Kinds.notebook, Kinds.section_,
      Kinds.evaluation, Kinds.lambda, Kinds.let_, Kinds.call, Kinds.valueWrapper])
    (hp : Derived.projection look w.layouts k = some node) :
    Boxed.drawn look w l =
      if hidden.contains k then Boxed.kinded look w l.path k held.toList
      else Boxed.withFields look w l.path held.toList (Boxed.layoutFields node)
        (Boxed.layout look w l.path held.toList node) :=
  ViewLaws.projection_except look w l held k node hv hidden filtered hk custom hp

/-- A projection keeps its own stops. Every stored field except
`isa` and the ones it covers follows once, its label paired with its
original child slot. Last comes the label being typed or the new
field's hole, unless the projection already covers it. -/
theorem projected_fields (look : CellId → Option Value) (w : Derived.View) (p : Path)
    (fields : List (CellId × Value)) (covered : List CellId) (content : Form) :
    ∃ extra : List (CellId × Nat),
      (extra.map Prod.fst).Perm ((fields.map Prod.fst).filter fun k => k != Kinds.isa && !covered.contains k) ∧
      (∀ x ∈ extra, Derived.slotOf fields x.1 = some x.2) ∧
      stopItems (Boxed.withFields look w p fields covered content) = stopItems content ++
        extra.flatMap (fun x => [.inl ⟨p ++ [.key x.1], .label, false, some x.1⟩, .inr x.2]) ++
        ViewLaws.addingStops w p fields covered :=
  ViewLaws.projected_fields look w p fields covered content

/-! ## 6. Stops at the inline and stacked choices made by built-in forms -/

/-- The side-by-side and stacked arrangements expose exactly the same
stops, left pane then right pane. Neither pane adds an editing stop. -/
theorem pane_stops (l : Look) (kids : Array (Box Mark)) (left right : Form) :
    boxStops ((Form.panes left right).box l kids) =
      boxStops (left.box l kids) ++ boxStops (right.box l kids) := by
  simp only [Form.box]
  split <;> simp [boxStops, ViewLaws.boxStops, Box.marks, Box.marksEach, List.filterMap_cons, Mark.stop?]

/-- A pane that fits in the window follows the top margin until its bottom
meets the row's bottom. It never moves above or out of its row. A pane
too tall to fit scrolls normally, so all of it can be reached. -/
theorem pane_position (passed : Offset) (available frame body : Pixels) (fits : body ≤ frame) :
    let moved := (Boxed.paneShift passed available frame body).count
    0 ≤ moved ∧ moved + body.count ≤ frame.count ∧
    (body ≤ available → moved = min (max 0 passed.count) (frame.count - (body.count : Int))) ∧
    (¬body ≤ available → moved = 0) := by
  change body.count ≤ frame.count at fits
  unfold Boxed.paneShift
  split <;> simp [Pixels.count_sub, *] <;> omega

/-- Once the pane's top reaches the margin, and while its bottom still
fits in the pair, the body mark is exactly at the margin, provided
the contents end within the body. Drawing and presses use this mark. -/
theorem pane_pinned (pin : Offset) (available : Pixels) (frame body : Extent)
    (kid : Boxes.Placed Mark) (fits : body.height ≤ available)
    (reached : 0 ≤ (pin + body.ascent).count)
    (inside : (pin + body.ascent).count + body.height.count ≤ frame.height.count)
    (aligned : frame.ascent = body.ascent)
    (contained : ∀ r, (Placed.mark Mark.paneBody body kid).measure.reach = some r →
      r.bottom.count ≤ body.descent.count) :
    let pane := Placed.mark Mark.pane frame (.mark .paneBody body kid)
    (Boxed.pinPanes pin available pane).rooms[1]? =
      some (.paneBody, ⟨0, pin + body.ascent⟩, body) := by
  have move : Boxed.shiftAt pin available .pane frame (.mark .paneBody body kid) = pin + body.ascent := by
    have shift : Boxed.paneShift (pin + frame.ascent) available frame.height body.height = pin + body.ascent := by
      apply Offset.ext
      simp only [Boxed.paneShift, fits, aligned, ite_true, Offset.count_ofDevice, Pixels.count_sub]
      omega
    simp only [Boxed.shiftAt, shift]
    cases h : (Placed.mark Mark.paneBody body kid).measure.reach with
    | none => rfl
    | some r =>
      have bound := contained r h
      have height : body.ascent.count + body.descent.count ≤ available.count := fits
      simp [show r.bottom.count + (pin.count + body.ascent.count) ≤ pin.count + available.count by omega]
  dsimp only
  rw [Boxed.pinPanes, move]
  split
  · next h =>
    rw [eq_of_beq h]
    simp [Placed.rooms, Boxed.pinPanes]
  · simp [Placed.rooms, Boxed.pinPanes, Placed.grouped, Placed.roomsAmong]
    change (⟨0, 0 + (pin + body.ascent)⟩ : Point) = _
    congr 1
    apply Offset.ext
    simp

/-- Revealing a selection that fits between the active pane's margins
brings both its horizontal edges into view, including in split view. -/
theorem reveal_across (w : Boxed.Window) (at_ : Point) (room : Extent)
    (selected : w.page.selectedRoom = some (at_, room))
    (fits : room.width ≤ w.setting.room)
    (left : 0 ≤ at_.x.count) (right : (at_.x + room.width).count ≤ w.page.width.count) :
    w.revealing.across.count ≤ at_.x.count ∧
      (at_.x + room.width).count ≤ w.revealing.across.count + w.setting.room.count := by
  let to := revealed w.across w.setting.room at_.x (at_.x + room.width)
  have fits' : room.width.count ≤ w.setting.room.count := fits
  have h : to.count ≤ at_.x.count ∧ (at_.x + room.width).count ≤ to.count + w.setting.room.count :=
    revealed_shows _ _ _ _ (by simp; omega)
  have moved : w.revealing.across = w.withinWidth to := by
    simp only [Boxed.Window.revealing, selected, Boxed.Window.revealAcross,
      show ¬w.setting.room < room.width from Nat.not_lt.mpr fits', ↓reduceIte]
    unfold Boxed.Window.scrolled
    split
    · next hit => exact hit.2.symm
    · rfl
  rw [moved]
  simp only [Boxed.Window.withinWidth]
  split <;> simp only [Pixels.count_sub, Offset.count_ofDevice, Offset.count_zero] <;> omega

/-- For a text selection wider than the pane, reveal the caret on its
own row. The pane must have room for the padding on both sides. -/
theorem reveal_wide_caret (w : Boxed.Window) (at_ origin : Point) (room fieldRoom : Extent)
    (f : Field) (selected : w.page.selectedRoom = some (at_, room))
    (typing : Boxed.typing w.m w.page = some (f, origin, fieldRoom))
    (wide : w.setting.room < room.width)
    (space : 2 * (w.d.px 8).count ≤ w.setting.room.count) :
    let (row, col) := lineColOf f.text f.caret
    let line := (splitLines f.text).getD row ""
    let x := origin.x + (Boxed.caretAlong w.look line col : Offset)
    0 ≤ x.count → x.count ≤ w.page.width.count →
      w.revealing.across.count ≤ x.count ∧ x.count ≤ w.revealing.across.count + w.setting.room.count := by
  dsimp only
  intro left right
  let pos := lineColOf f.text f.caret
  let line := (splitLines f.text).getD pos.1 ""
  let x := origin.x + (Boxed.caretAlong w.look line pos.2 : Offset)
  let to := revealed w.across w.setting.room (x - w.d.px 8) (x + w.d.px 8)
  have h : to.count ≤ (x - w.d.px 8).count ∧ (x + w.d.px 8).count ≤ to.count + w.setting.room.count :=
    revealed_shows _ _ _ _ (by simp; omega)
  have moved : w.revealing.across = w.withinWidth to := by
    simp only [Boxed.Window.revealing, selected, Boxed.Window.revealAcross, wide, ↓reduceIte, typing]
    unfold Boxed.Window.scrolled
    split
    · next hit => exact hit.2.symm
    · rfl
  rw [moved]
  change 0 ≤ x.count at left
  change x.count ≤ w.page.width.count at right
  change (w.withinWidth to).count ≤ x.count ∧ x.count ≤ (w.withinWidth to).count + w.setting.room.count
  simp only [Boxed.Window.withinWidth]
  simp at h
  split <;> simp only [Pixels.count_sub, Offset.count_ofDevice, Offset.count_zero] <;> omega

/-- Even after a scroll, the boxes that answer pointer queries have the
marks of the chosen layout, in order, with accurate hit testing bounds. -/
theorem pane_marks (s : Boxed.Setting) (t : Tree Form) (pin : Offset) (available : Pixels) :
    let f := Boxed.Fitted.of s t
    let shown := Boxed.Fitted.inView f pin available
    shown.sound = true ∧ shown.rooms.map (·.1) = f.chosen.marks := by
  obtain ⟨_, _, sound, marks⟩ := Boxed.Fitted.of_true s t
  dsimp only [Boxed.Fitted.inView]
  split
  · have h := Boxed.pinPanes_marks pin available (Boxed.Fitted.of s t).placed
    exact ⟨h.1, h.2.trans marks⟩
  · exact ⟨sound, marks⟩

/-- A list's inline and stacked forms expose the exact same stop occurrences and kid slots. -/
theorem elements_alt_stops (e : Boxed.Elements) :
    stopItems e.flat = stopItems e.stacked :=
  ViewLaws.elements_alt_stops e

/-- A head and body expose the same stops and slots side by side and stacked. -/
theorem hug_alt_stops (head body : Form) : ViewLaws.sameStops (Boxed.hug head body) :=
  ViewLaws.hug_alt_stops head body

/-- Joining the diagnostic's hard lines recovers the whole message,
including indentation, blank lines and any trailing newline. -/
theorem diagnostic_complete (message : String) :
    ∃ lines : List String, Boxed.diagnostic message =
      .col (lines.map fun s => Form.wrapped s .error) 2 ∧
      String.intercalate "\n" lines = message := by
  refine ⟨(message.split '\n').toList.map String.Slice.copy, ?_, ?_⟩
  · simp [Boxed.diagnostic, List.map_map, Function.comp_def]
  · apply String.toList_inj.mp
    rw [String.toList_split_char, String.toList_intercalate]
    simp [List.map_map, Function.comp_def, List.intercalate_splitOn]

/-- A wrapped line places every piece in order. It fits its allotted
width whenever each piece fits, even if the ribbon is narrower. -/
theorem wrapped_line (look : Look) (kids : Array (Box Mark)) (text : String) (face : Face)
    (room ribbon : Pixels) :
    let pieces := Breaks.linePieces text
    let chosen := ((Form.wrapped text face).box look kids).choose room ribbon
    (∃ rows, chosen = Box.lines 0 (look.density.px 2) rows ∧
      rows.flatten = pieces.map (look.token .sans face)) ∧
    ((∀ s ∈ pieces, Font.sans.advance look.size s ≤ room) → chosen.natural.width ≤ room) := by
  let boxes := (Breaks.linePieces text).map (look.token .sans face)
  have same : Box.chooseEach room ribbon boxes = boxes := by
    apply Box.chooseEach_same room ribbon _ (fun b _ => b.choose_same)
    unfold boxes
    induction Breaks.linePieces text with
    | nil => rfl
    | cons s rest ih => simp only [List.map_cons, Box.allSettled, ih, Bool.and_true]; rfl
  simp only [Form.box, Box.choose, show (Breaks.linePieces text).map (look.token .sans face) = boxes from rfl, same]
  refine ⟨⟨_, rfl, Box.broken_flatten _ _ _⟩, fun fits => ?_⟩
  apply Box.lines_width
  apply Box.broken_within _ _ _ (by px_omega)
  · intro b hb
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hb
    exact fits s hs
  · simp

/-- Stacking the expression and its result preserves their stops and slots. -/
theorem evaluation_alt_stops (look : CellId → Option Value) (w : Derived.View) (path : Path) (fields : List (CellId × Value))
    (outcome : Option Outcome) : ViewLaws.sameStops (Boxed.evaluation look w path fields outcome) :=
  ViewLaws.evaluation_alt_stops look w path fields outcome

/-- Stacking a lambda preserves its stops and slots, including its body. -/
theorem lambda_alt_stops (w : Derived.View) (path : Path) (fields : List (CellId × Value)) :
    ViewLaws.sameStops (Boxed.lambda w path fields) :=
  ViewLaws.lambda_alt_stops w path fields

/-- Stacking a local binding preserves its stops and slots. -/
theorem let_alt_stops (w : Derived.View) (path : Path) (fields : List (CellId × Value)) :
    ViewLaws.sameStops (Boxed.let_ w path fields) :=
  ViewLaws.let_alt_stops w path fields

/-- Stacking braced fields preserves their stops and slots. -/
theorem braced_alt_stops (shown : List Boxed.Field) (end_ : List Form) :
    ViewLaws.sameStops (Boxed.braced shown end_) :=
  ViewLaws.braced_alt_stops shown end_

/-- Choosing a width preserves stops when every alternative, recursively,
has the same stops. A document's custom layout can violate this premise. -/
theorem choose_stopMarks_eq (b : Box Mark) (hc : StopsConsistent b) (room ribbon : Pixels) :
    boxStops (b.choose room ribbon) = boxStops b :=
  ViewLaws.choose_stopMarks_eq b hc room ribbon

/-- Before a layer arrives, after it arrives, and on failure, the canvas
asks for the declared space at every width. Neither the answers nor the
space available to the page can move the next field by resizing it. -/
theorem drawing_room (look : CellId → Option Value) (w : Derived.View) (path : Path) (fields : List (CellId × Value))
    (l : Look) (kids : Array (Box Mark)) (width height : Nat) (layers : List DrawingLayer)
    (room ribbon : Pixels) :
    let form := Boxed.layout look w path fields (.drawing width height layers)
    let canvas := form.box l kids
    let size : Extent := ⟨l.density.px width, 0, l.density.px height⟩
    canvas.least = size.width ∧ canvas.natural = size ∧
      (canvas.choose room ribbon).natural = size := by
  simp only [Boxed.layout, Form.box, Box.least, Box.natural, Box.choose, and_self]

/-- When every layer has an answer, flattening the lists of shapes in
document order gives exactly what the canvas draws, regardless of how
the answers were scheduled. -/
theorem drawing_order (answers : List ProjectionAnswer) (width height : Nat)
    (layers : List DrawingLayer) (shapes : List (List Graphic))
    (ready : layers.map (Boxed.layerResult answers) = shapes.map fun gs => some (.ready gs)) :
    Boxed.drawingLayers answers width height layers = shapes.flatten := by
  unfold Boxed.drawingLayers
  rw [ready]
  clear ready
  simp [List.flatMap_def, Function.comp_def]

/-- Hover and command-click pick the last linked graphic hit by the
pointer in canvas coordinates. Outside the canvas there is no link. -/
theorem drawing_link_at (l : Look) (kids : Array (Box Mark)) (width height : Nat)
    (gs : List Graphic) (given : Extent) (corner p : Point) :
    let canvas := (Form.drawing width height gs).box l kids
    let size : Extent := ⟨l.density.px width, 0, l.density.px height⟩
    let links := gs.filterMap (l.graphicLink size.width size.height)
    Boxed.drawingHit corner p ((canvas.place given).roomsAt (p - corner)) =
      if size.holds (p - corner) then
        (links.filter fun link => link.hits (p - corner)).getLast?.map (·, corner)
      else none := by
  have zero : (⟨0, 0⟩ : Point) + corner = corner := by
    cases corner
    show Point.mk _ _ = _
    congr 1 <;> apply Offset.ext <;> simp
  have h : (⟨l.density.px width, 0, l.density.px height⟩ : Extent).height = l.density.px height := by
    apply Pixels.ext
    simp [Extent.height]
  simp only [Form.box, Box.place, Box.natural, Bool.false_eq_true, ↓reduceIte, Placed.roomsAt, h]
  split
  · simp only [Boxed.drawingHit, List.nil_append, List.findSome?_cons, zero,
      ← List.head?_filter, List.filter_reverse, List.head?_reverse, List.findSome?_nil]
    split <;> symm <;> assumption
  · rfl

/-- A thin diagonal branch over a blossom. Within three pixels of the
branch it wins. In the far corner of the very same bounding box the
blossom is still reachable, and beyond both shapes there is no hit. -/
theorem drawing_link_overlap :
    let l : Look := ⟨⟨1, 1⟩, Editor.color, false⟩
    let gs : List Graphic := [.circle 160 480 16 0 none (some (.path [])),
      .line 160 160 480 480 16 0 (some (.path []))]
    let side := Pixels.ofDevice 40
    let canvas := ((Form.drawing 40 40 gs).box l #[]).place ⟨side, 0, side⟩
    let pick := fun x y =>
      let p : Point := ⟨.ofDevice x, .ofDevice y⟩
      (Boxed.drawingHit ⟨0, 0⟩ p (canvas.roomsAt p)).map (·.1.graphic)
    pick 20 24 = gs[1]? ∧ pick 12 30 = gs[0]? ∧ pick 30 10 = none := by
  decide

/-! ## Explicit drawing controls -/

private theorem choice_next_member (values : List Value) (current next : Value)
    (h : Choice.next values current = some next) : next ∈ values := by
  unfold Choice.next at h
  split at h
  · contradiction
  · cases hd : values.dropWhile (· != current) with
    | nil => simp [hd] at h
    | cons a tail =>
      cases tail with
      | nil =>
        rw [hd] at h
        exact List.mem_of_head? h
      | cons b bs =>
        rw [hd] at h
        injection h with eq
        subst b
        apply List.dropWhile_subset (· != current)
        rw [hd]
        simp

private theorem graphic_set_link (g : Graphic) (target : Option LinkTarget) :
    (g.setLink target).linkOf = target := by cases g <;> rfl

/-- Binding is relative to this occurrence, even when two records share
the same projection. No relative choice path follows a reference or
creates an absolute target supplied by the projection. -/
theorem choice_relative (g : Graphic) (path target : Path) (fields : List (CellId × Value))
    (keys : List CellId) (options chosen : List Value) (expected : Value)
    (unbound : g.linkOf = some (.fieldChoice keys options))
    (bound : (Boxed.bindChoice path fields g).linkOf = some (.choice target expected chosen)) :
    keys ≠ [] ∧ target = path ++ keys.map Step.key ∧ chosen = options := by
  cases keys with
  | nil => simp [Boxed.bindChoice, unbound, graphic_set_link] at bound
  | cons k ks =>
    simp only [Boxed.bindChoice, unbound] at bound
    split at bound
    · split at bound
      · simp only [Graphic.withLink, graphic_set_link, Option.some.injEq, LinkTarget.choice.injEq] at bound
        exact ⟨by simp, bound.1.symm, bound.2.2.symm⟩
      · simp [graphic_set_link] at bound
    · simp [graphic_set_link] at bound

/-- Successful binding of an append preserves the exact old list
positions and values, supplies exactly one newer position and cannot point
outside its owner's record. It is encoded as a checked one-way choice:
the expected list is stale immediately after the append. -/
theorem append_relative (g : Graphic) (path target : Path) (fields : List (CellId × Value))
    (keys : List CellId) (options : List Value) (expected item : Value)
    (unbound : g.linkOf = some (.fieldAppend keys item))
    (bound : (Boxed.bindControl path fields g).linkOf = some (.choice target expected options)) :
    ∃ old next : Elements, ∃ position : Position,
      keys ≠ [] ∧ target = path ++ keys.map Step.key ∧ expected = .list old ∧
      options = [expected,.list next] ∧ next.toList = old.toList ++ [(position,item)] ∧
      ∀ x ∈ old.toList, compare x.1 position = .lt := by
  simp only [Boxed.bindControl, unbound] at bound
  cases keys with
  | nil => simp [Boxed.bindAppend, unbound, graphic_set_link] at bound
  | cons key rest =>
    simp only [Boxed.bindAppend, unbound] at bound
    split at bound
    · split at bound
      · rename_i current _ result appended
        simp only [Graphic.withLink, graphic_set_link, Option.some.injEq, LinkTarget.choice.injEq] at bound
        obtain ⟨old,next,position,hcur,hresult,hlist,hfresh⟩ := ListAction.append_fresh _ item _ appended
        exact ⟨old,next,position,by simp,bound.1.symm,bound.2.1.symm.trans hcur,
          by rw [← bound.2.1, ← bound.2.2, hresult], hlist,hfresh⟩
      · simp [graphic_set_link] at bound
    · simp [graphic_set_link] at bound

/-- A drawing control may only choose a supplied option and write the
existing, writable field that was bound when the shape was drawn. It
does not edit a computed result or call a document-defined effect. -/
theorem choice_writes (m made : Model) (path : Path) (expected : Value) (options : List Value)
    (h : m.cycleAt path expected options = some made) :
    ∃ next ∈ options, m.doc.at? path = some expected ∧
      m.doc.writable m.library path = true ∧ m.write [.set path next] false = some made := by
  obtain ⟨next, chosen, present, writable, wrote⟩ := Laws.cycleAt_write m made path expected options h
  exact ⟨next, choice_next_member options expected next chosen, present, writable, wrote⟩

/-- Stale controls, missing targets, read-only fields and invalid options
are inert. No fallback guesses a new editable value. -/
theorem choice_refuses (m : Model) (path : Path) (expected : Value) (options : List Value)
    (invalid : m.doc.at? path ≠ some expected ∨ m.doc.writable m.library path = false ∨
      Choice.next options expected = none) :
    m.cycleAt path expected options = none := by
  unfold Model.cycleAt
  rcases invalid with h | h | h
  · simp [beq_iff_eq, h]
  · simp [h]
  · simp [h]

/-- Each accepted choice participates in exactly the same accounted edit
and undo laws as the rest of the editor, rather than keeping a second UI model. -/
theorem choice_accounted (m made : Model) (path : Path) (expected : Value) (options : List Value)
    (h : m.cycleAt path expected options = some made) :
    Laws.ValidStep m made :=
  Laws.cycleAt_valid m made path expected options h

/-- A choice is one new undo step even after a run of typing. Taking it
back restores the pre-press document and folds. -/
theorem choice_undo (m made : Model) (path : Path) (expected : Value) (options : List Value)
    (h : m.cycleAt path expected options = some made) :
    made.undo.length = m.undo.length + 1 ∧ made.undone.sameDoc m := by
  obtain ⟨_, _, _, _, wrote⟩ := Laws.cycleAt_write m made path expected options h
  simp only [Model.write, Option.map_eq_some_iff] at wrote
  obtain ⟨places, _, rfl⟩ := wrote
  let changes := places.map fun (l, v) => Change.write l v
  exact ⟨Model.enact_undo_len_step m changes false (Or.inl rfl),
    Model.enact_undone_of_doc m (m.enact changes false) changes false (Or.inl rfl) rfl rfl⟩

/-- **2D drawings expose zero navigation stops**: `Form.drawing` and its
source links never introduce Tab or arrow stops. -/
theorem drawing_box_stops (l : Look) (kids : Array (Box Mark)) (width height : Nat) (gs : List Graphic) :
    stopItems (.drawing width height gs) = [] ∧ boxStops ((Form.drawing width height gs).box l kids) = [] :=
  ViewLaws.drawing_box_stops l kids width height gs

end Progred.Spec
