import Progred.Editing
import Progred.Colors
import Progred.Entries
import Deui.Combine

/-!
The editor's state, as what a view is an incremental function of. The
state is the model, edited by what changed: something the view reads, or
the rest (`edits`). A handler's model says all it did as edits
(`emitted_all`). And the model's edits are sorted by what they're asked
of (`source`): the definitions, what of the editor's state is drawn, and
the document's parts, edited by which were. The page is kept from those
(`Progred/Laid.lean`).
-/

namespace Progred.Editor

open Progred Deui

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

/-- A model taken up is still one after any edits: an edit applied leaves
nothing noted. -/
theorem run_base (es : List Model.Edit) (s : Model) (h : s.base = s.toRead) :
    (run edits es s).base = (run edits es s).toRead := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih _ (by cases e <;> rfl)

/-- A table of definitions. -/
abbrev Cells := Std.ExtTreeMap CellId Value

abbrev cellsEdits : EditStructure := ⟨Cells, Model.CellsEdit, Model.CellsEdit.apply⟩

/-- What every part is drawn under: what of the editor's state is drawn,
and the definitions, edited by which were written. -/
abbrev Under : EditStructure := prod (latest Display.Seen) (runs cellsEdits)

/-- The model; what the parts are drawn under; and the document's parts,
edited by which were: what the model's edits say, sorted by what they're
asked of. -/
abbrev Source : EditStructure := prod (latest Model) (prod Under (runs (Lists.editStructure Entries.Parts)))

/-- The parts' edits for a run of the model's, each from the model before it. -/
def source.parts (m : Model) : List Model.Edit → List (Lists.Edit.of Entries.Parts)
  | [] => []
  | e :: t => Entries.viewEdits m e ++ source.parts (e.apply m) t

def source : Inc (runs edits) Source :=
  ⟨fun m => (m, (m.seen, m.doc.cells), m.viewEntries),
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
      Lists.patch Entries.Parts (source.parts m es) (m.viewEntries) =
        (run edits es m).viewEntries := by
    intro es
    induction es with
    | nil => intro m; rfl
    | cons e t ih =>
      intro m
      have step : run (Lists.editStructure Entries.Parts) (Entries.viewEdits m e) (m.viewEntries) =
          (e.apply m).viewEntries := Entries.viewEdits_ok m e
      exact (run_append (Lists.editStructure Entries.Parts) _ _ _).trans
        ((congrArg (run (Lists.editStructure Entries.Parts) _) step).trans (ih _))
  show ((run edits es m, ((run edits es m).seen, run cellsEdits (es.flatMap Model.Edit.cells?) m.doc.cells),
      Lists.patch Entries.Parts (source.parts m es) (m.viewEntries)) :
        Model × (Display.Seen × Cells) × List Display.Entry) =
    (run edits es m, ((run edits es m).seen, (run edits es m).doc.cells), (run edits es m).viewEntries)
  rw [cells, parts]

/-- An edit of what the parts are drawn under that changes nothing. -/
def idle (u : Display.Seen × Cells) : Display.Seen × List Model.CellsEdit := (u.1, [])

/-- Whether an edit of what the parts are drawn under changes nothing of
it: then no part is asked. -/
def quiet (u : Display.Seen × Cells) (d : Display.Seen × List Model.CellsEdit) : Bool :=
  Display.still u.1 d.1 && d.2.isEmpty

/-- The model viewed by the inactive split pane: the same document, selection,
folds, results, layouts, and projection errors, with the inactive preset and focus. -/
def otherModel (m : Model) : Model :=
  match m.split with
  | some (p, right) =>
    let r : Read := { m.toRead with preset := p, focus := m.otherFocus }
    { m with
      toRead := r, split := some (m.preset, !right), otherFocus := m.focus,
      trail := m.otherTrail, otherTrail := m.trail, log := [], base := r, noted := rfl }
  | none => m.taken

theorem otherModel_read_with_preset (m : Model) :
    { (otherModel m).toRead with preset := m.preset, focus := m.focus } = m.toRead := by
  unfold otherModel
  cases m.split <;> rfl

theorem otherModel_taken (m : Model) : (otherModel m).taken = otherModel m := by
  unfold otherModel
  cases m.split <;> rfl

/-- Remove `.preset`, `.focus` and `.rest` edits from an edit run, keeping only edits
that update document, selection, folds, results, layouts, or projection errors. -/
def stripPreset : List Model.Edit → List Model.Edit
  | [] => []
  | .change (.preset _) :: rest => stripPreset rest
  | .change (.focus _) :: rest => stripPreset rest
  | .rest _ :: rest => stripPreset rest
  | e :: rest => e :: stripPreset rest

/-- Edits that carry `m0` incrementally to `target`, where `m0` and `m` agree
up to the pane’s preset and focus and `target` and `run edits es m` agree up to the pane’s preset and focus. -/
def retargetEdits (es : List Model.Edit) (m0 target : Model) : List Model.Edit :=
  stripPreset es ++ (if m0.focus = target.focus then [] else [.change (.focus target.focus)]) ++
    (if m0.preset == target.preset then [] else [.change (.preset target.preset)]) ++ [.rest target]

theorem read_change_preset (c : Change) (r : Read) (p : Preset) (hc : ∀ q, c ≠ .preset q) :
    c.read { r with preset := p } = { c.read r with preset := p } := by
  cases c with
  | preset q => exact absurd rfl (hc q)
  | _ => rfl

theorem stripPreset_read : ∀ (es : List Model.Edit) (m m0 : Model),
    m0.toRead = { m.toRead with preset := m0.preset, focus := m0.focus } →
    (run edits (stripPreset es) m0).toRead = { (run edits es m).toRead with preset := m0.preset, focus := m0.focus }
  | [], m, m0, h => h
  | .rest _ :: rest, m, m0, h => stripPreset_read rest _ m0 h
  | .change (.preset _) :: rest, m, m0, h => stripPreset_read rest _ m0 h
  | .change (.focus _) :: rest, m, m0, h => stripPreset_read rest _ m0 h
  | .change (.write l w) :: rest, m, m0, h => by
    refine stripPreset_read rest _ _ ?_
    show Change.read (.write l w) m0.toRead = { Change.read (.write l w) m.toRead with preset := m0.preset, focus := m0.focus }
    rw [h]; rfl
  | .change (.document d libs sources) :: rest, m, m0, h => by
    refine stripPreset_read rest _ _ ?_
    show Change.read (.document d libs sources) m0.toRead = { Change.read (.document d libs sources) m.toRead with preset := m0.preset, focus := m0.focus }
    rw [h]; rfl
  | .change (.libraryView libs sources) :: rest, m, m0, h => by
    refine stripPreset_read rest _ _ ?_
    show Change.read (.libraryView libs sources) m0.toRead =
      { Change.read (.libraryView libs sources) m.toRead with preset := m0.preset, focus := m0.focus }
    rw [h]; rfl
  | .change (.select s) :: rest, m, m0, h => by
    refine stripPreset_read rest _ _ ?_
    show Change.read (.select s) m0.toRead = { Change.read (.select s) m.toRead with preset := m0.preset, focus := m0.focus }
    rw [h]; rfl
  | .change (.folds fs) :: rest, m, m0, h => by
    refine stripPreset_read rest _ _ ?_
    show Change.read (.folds fs) m0.toRead = { Change.read (.folds fs) m.toRead with preset := m0.preset, focus := m0.focus }
    rw [h]; rfl
  | .change (.results rs) :: rest, m, m0, h => by
    refine stripPreset_read rest _ _ ?_
    show Change.read (.results rs) m0.toRead = { Change.read (.results rs) m.toRead with preset := m0.preset, focus := m0.focus }
    rw [h]; rfl
  | .change (.layouts ls) :: rest, m, m0, h => by
    refine stripPreset_read rest _ _ ?_
    show Change.read (.layouts ls) m0.toRead = { Change.read (.layouts ls) m.toRead with preset := m0.preset, focus := m0.focus }
    rw [h]; rfl
  | .change (.projectionErrors es') :: rest, m, m0, h => by
    refine stripPreset_read rest _ _ ?_
    show Change.read (.projectionErrors es') m0.toRead =
      { Change.read (.projectionErrors es') m.toRead with preset := m0.preset, focus := m0.focus }
    rw [h]; rfl

theorem retargetEdits_run (es : List Model.Edit) (m m0 target : Model)
    (h0 : m0.toRead = { m.toRead with preset := m0.preset, focus := m0.focus })
    (ht : target.toRead = { (run edits es m).toRead with preset := target.preset, focus := target.focus })
    (htaken : target.taken = target) :
    run edits (retargetEdits es m0 target) m0 = target := by
  unfold retargetEdits
  rw [run_append, run_append, run_append]
  have h1 := stripPreset_read es m m0 h0
  let before := run edits (stripPreset es) m0
  let next := run edits (if m0.focus = target.focus then [] else [.change (.focus target.focus)]) before
  have h2 : next.toRead = { (run edits es m).toRead with preset := m0.preset, focus := target.focus } := by
    unfold next
    split
    · next he => rw [← he]; exact h1
    · show Change.read (.focus target.focus) before.toRead = _
      unfold before
      rw [h1]; rfl
  have hread : (run edits (if m0.preset == target.preset then [] else [.change (.preset target.preset)])
      next).toRead = target.toRead := by
    split
    · next hp =>
      show next.toRead = target.toRead
      rw [h2, beq_iff_eq.mp hp, ht]
    · show Change.read (.preset target.preset) next.toRead = target.toRead
      rw [h2, ht]; rfl
  show ({ target with toRead := _, log := [], base := _, noted := rfl } : Model) = target
  unfold next before at hread
  simp only [hread]
  exact htaken

theorem run_taken_of_taken (es : List Model.Edit) (m : Model) (h : m.taken = m) :
    (run edits es m).taken = run edits es m := by
  induction es generalizing m with
  | nil => exact h
  | cons e es ih => exact ih _ (by cases e <;> rfl)

theorem run_taken_of_ne_nil : ∀ (es : List Model.Edit) (m : Model), es ≠ [] →
    (run edits es m).taken = run edits es m
  | [], _, h => absurd rfl h
  | e :: es, m, _ => run_taken_of_taken es (e.apply m) (by cases e <;> rfl)

end Progred.Editor
