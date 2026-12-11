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

/-- An edit of what the parts are drawn under that changes nothing. -/
def idle (u : Display.Seen × Cells) : Display.Seen × List Model.CellsEdit := (u.1, [])

/-- Whether an edit of what the parts are drawn under changes nothing of
it: then no part is asked. -/
def quiet (u : Display.Seen × Cells) (d : Display.Seen × List Model.CellsEdit) : Bool :=
  Display.still u.1 d.1 && d.2.isEmpty

end Progred.Editor
