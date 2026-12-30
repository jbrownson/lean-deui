import Progred.GidText.Selective
import Progred.ActionLaws

/-!
# Pure Outside Protocol & File/Clipboard Laws

Separates the pure state transitions for outside effects (fresh IDs,
clipboard copy/paste, platform dialogs, file save/open, and evaluation
results) from the `IO` runner in `Progred/Outside.lean`.

Because every state transition here is pure and total, we can prove the
behavioral laws for files and the clipboard directly:
- **Save then open round-trips the exact document** (`save_then_open_doc`).
- **Successful save clears `dirty` and preserves `doc`** (`save_ok_clears_dirty`).
- **Failed save leaves `doc` untouched and `dirty` unchanged** (`save_err_keeps_dirty`).
- **Failed open leaves `doc`, `dirty`, `file`, `undo`, and `redo` untouched** (`open_err_keeps_doc`).
- **Cut then paste restores the exact document** (`cut_then_paste_restores`).
-/

namespace Progred.Protocol

open Progred

/-- Outcome of asking the platform's file/discard dialog for a prompt. -/
inductive DialogAnswer where
  /-- Platform file dialog opened and is now waiting for the user. -/
  | fileOpened
  /-- Platform file dialog is unavailable; fall back to the in-window path prompt. -/
  | fileUnavailable (problem : Option String := none)
  /-- User picked a file path in the platform dialog. -/
  | fileChosen (path : String)
  /-- User cancelled the platform dialog. -/
  | cancelled
  /-- Platform discard confirmation answered (`some true` = discard, `some false` = cancel,
  `none` = unavailable, show in-window card). -/
  | discardAnswered (go : Option Bool)

/-- Append freshly minted cell IDs to the model's pool. -/
def addIds (m : Model) (more : List CellId) : Model :=
  { m with ids := m.ids ++ more }

/-- Clear the pending clipboard copy once delivered to the platform clipboard. -/
def copyDelivered (m : Model) : Model :=
  { m with copied := none }

/-- A copy and its edit form one input. A refused write discards the
entire proposed window before it can reach the screen or evaluator. -/
def finishInput (previous proposed : Boxed.Window) (accepted : Bool) : Boxed.Window :=
  if proposed.m.copied.isNone then proposed
  else if accepted then proposed.edited (copyDelivered proposed.m).emitted
  else previous

/-- Apply a clipboard paste answer: into the active path prompt if one is open,
otherwise into the document via `Model.pasted`. -/
def paste (m : Model) (text : String) (clip : Option Document) : Model :=
  if clip.isNone && text.isEmpty then { m with pasteAsked := false }
  else if m.prompt.isSome then
    Model.promptTyped { m with pasteAsked := false } text
  else
    { (Model.pasted { m with pasteAsked := false } text clip).caretIn with reveal := true }

/-- The clipboard format chooses the reader. A malformed structural
payload must never be pasted over a selection as its raw serialization. -/
def pasteClip (m : Model) : Clip → Model
  | .plain text => paste m text none
  | .gid text =>
    match GidText.load [] text with
    | .ok doc => if doc.root.isSome then paste m text (some doc) else { m with pasteAsked := false }
    | .error _ => { m with pasteAsked := false }

/-- Ordinary text stays text even when it spells a GID file. -/
theorem paste_plain (m : Model) (text : String) : pasteClip m (.plain text) = paste m text none := rfl

/-- A damaged structural copy leaves the document, selection and undo history intact. -/
theorem paste_invalid (m : Model) (text : String) (problem : String)
    (bad : GidText.load [] text = .error problem) :
    pasteClip m (.gid text) = { m with pasteAsked := false } := by simp [pasteClip, bad]

/-- A tagged value reaches the paste handler with the exact root and definitions copied. -/
theorem paste_structure (m : Model) (d : Document) (lib : Library) (root : d.root.isSome) :
    pasteClip m (.gid (GidText.write d lib)) = paste m (GidText.write d lib) (some d) := by
  simp [pasteClip, GidText.load_write, root]

/-- Apply a platform dialog answer to the model's current prompt. -/
def dialog (m : Model) (answer : DialogAnswer) : Model :=
  match m.prompt, answer with
  | some (.file saving from_ false), .fileOpened =>
    { m with prompt := some (.file saving from_ true) }
  | some (.file saving from_ _), .fileUnavailable problem =>
    m.askingPath saving from_ problem
  | some (.file saving _ true), .fileChosen path =>
    m.fileChosen saving path
  | some (.file _ _ true), .cancelled =>
    m.promptClosed
  | some (.discard then_ false), .discardAnswered (some true) =>
    m.promptAccepted (.discard then_ false)
  | some (.discard _ false), .discardAnswered (some false) =>
    m.promptClosed
  | some (.discard then_ false), .discardAnswered none =>
    { m with prompt := some (.discard then_ true) }
  | _, _ => m

/-- The serialized `.gid` text written to disk when saving a model. -/
def savePayload (m : Model) : String :=
  -- Authoritative Syntax graphs reuse a small set of frequent schema
  -- labels without discovering a name for every source anchor. Ordinary
  -- graphs retain the existing human-oriented writer.
  if LeanData.isAuthoritative m.doc then GidText.writeCompactSelective m.doc
  else GidText.write m.doc m.library

/-- Apply the outcome of writing `savePayload` to `path`. -/
def saved (m : Model) (path : String) (result : Except String Unit) : Model :=
  match result with
  | .ok () => { m with stepsFromSave := some 0, typingRun := false, file := some path, prompt := none, saveAsked := none }
  | .error e => { m with prompt := some (.path .save (.of path) (some e)), saveAsked := none }

/-- Export writes a separate artifact. It never changes the active
graph's saved identity, dirty state, or checked/read history. -/
def exported (m : Model) (request : ExportRequest) (result : Except String Unit) : Model :=
  match result with
  | .ok () => { m with prompt := none, exportAsked := none }
  | .error problem =>
    { m with prompt := some (.path (.export_ request.kind request.revision) (.of request.path) (some problem)), exportAsked := none }

theorem exported_readOnly (m : Model) (req : ExportRequest) (r : Except String Unit) :
    (exported m req r).doc = m.doc ∧ (exported m req r).file = m.file ∧
    (exported m req r).stepsFromSave = m.stepsFromSave ∧ (exported m req r).undo = m.undo ∧
    (exported m req r).redo = m.redo ∧ (exported m req r).documentRevision = m.documentRevision := by
  cases r <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem exported_preservesRead (m : Model) (req : ExportRequest) (r : Except String Unit) :
    (exported m req r).toRead = m.toRead ∧
    (exported m req r).checkAsked = m.checkAsked ∧
    (exported m req r).typingRun = m.typingRun ∧
    (exported m req r).stale = m.stale := by
  cases r <;> exact ⟨rfl,rfl,rfl,rfl⟩

/-- The bytes to send and how to handle the answer belong to one
snapshot, taken after any paste and dialog answers in this batch. -/
def save (m : Model) (path : String) : String × (Except String Unit → Model) :=
  (savePayload m, saved m path)

/-- The document marked clean is exactly the one sent to the file. -/
theorem save_snapshot (m : Model) (path : String) (others : List (String × CellId)) :
    let request := save m path
    let after := request.2 (.ok ())
    after.doc = m.doc ∧ after.dirty = false ∧ GidText.load others request.1 = .ok after.doc :=
  ⟨rfl, rfl, by
    simp only [save, savePayload, saved]
    split
    · exact GidText.load_writeCompactSelective m.doc others
    · exact GidText.load_write m.doc m.library others⟩

/-- Apply the outcome of reading and parsing a document from `path`. -/
def opened (m : Model) (path : String) (result : Except String Document)
    (libraries : Library := []) (sources : List LibrarySource := []) : Model :=
  match result with
  | .ok doc => { m.opened doc (some path) libraries sources with prompt := none, openAsked := none }
  | .error e => { m with prompt := some (.path .open_ (.of path) (some e)), openAsked := none }

/-- Complete a local GID attachment only for the still-current explicit
request. Failure does not touch the graph, cache, history or selection;
the path remains editable so the user can correct it. -/
def libraryAttached (m : Model) (path : String)
    (result : Except String (Document × Library × List LibrarySource)) : Model :=
  if m.openAsked != some (.attachLibrary path) then m
  else if !m.currentLibraryDraft then
    { m with openAsked := none, libraryDraft := none, prompt := if m.prompt matches some (.path .attachLibrary ..) | some (.file .attachLibrary ..) then none else m.prompt }
  else match result with
    | .error e => { m.askingPath .attachLibrary path (some e) with openAsked := none }
    | .ok (d, libraries, sources) =>
      { m.attachedLibraries d libraries sources with prompt := none, openAsked := none, libraryDraft := none, drag := none, scrub := none }

/-- Reload a previously declared path list without changing the authored
document or history. All validation occurs before this one response. -/
def librariesReloaded (m : Model) (result : Except String (Library × List LibrarySource)) : Model :=
  if m.openAsked != some .reloadLibraries then m
  else if !m.currentLibraryDraft then { m with openAsked := none, libraryDraft := none }
  else match result with
    | .error e => { m with openAsked := none, libraryDraft := none, prompt := some (.browse {view := .libraries, problem := some e}) }
    | .ok (libraries,sources) =>
      { m.reloadedLibraries libraries sources with openAsked := none, libraryDraft := none, prompt := none, drag := none, scrub := none }

theorem attach_failed_preserves (m : Model) (path error : String) :
    let after := libraryAttached m path (.error error)
    after.doc = m.doc ∧ after.extraLib = m.extraLib ∧ after.documentSources = m.documentSources ∧
      after.undo = m.undo ∧ after.redo = m.redo ∧ after.dirty = m.dirty := by
  unfold libraryAttached
  split
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem reload_result_preserves (m : Model) (answer : Except String (Library × List LibrarySource)) :
    let after := librariesReloaded m answer
    after.doc = m.doc ∧ after.undo = m.undo ∧ after.redo = m.redo ∧ after.dirty = m.dirty := by
  unfold librariesReloaded
  split
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · split
    · exact ⟨rfl,rfl,rfl,rfl⟩
    · cases answer
      · exact ⟨rfl,rfl,rfl,rfl⟩
      · exact ⟨rfl,rfl,rfl,rfl⟩

theorem reload_failed_cache (m : Model) (error : String) :
    let after := librariesReloaded m (.error error)
    after.extraLib = m.extraLib ∧ after.documentSources = m.documentSources := by
  unfold librariesReloaded
  split
  · exact ⟨rfl,rfl⟩
  · split <;> exact ⟨rfl,rfl⟩

theorem library_unrelated_reply (m : Model) (path : String)
    (result : Except String (Document × Library × List LibrarySource))
    (h : (m.openAsked != some (.attachLibrary path)) = true) :
    libraryAttached m path result = m := by simp [libraryAttached, h]

theorem reload_unrelated_reply (m : Model)
    (result : Except String (Library × List LibrarySource))
    (h : (m.openAsked != some .reloadLibraries) = true) :
    librariesReloaded m result = m := by simp [librariesReloaded, h]

/-- Start an untitled copy in the full view. Forget answers from the old
document while the new one is being evaluated. -/
def exampleOpened (m : Model) (result : Except String Document) : Model :=
  match result with
  | .error _ => { m with openAsked := none }
  | .ok doc =>
    let fresh := (m.opened doc none).change (.preset .all)
    { fresh with prompt := none, openAsked := none, saveAsked := none, exportAsked := none, drag := none, scrub := none }

/-- Apply the outcome of reading raw `.gid` text from `path`, parsing it purely
with `GidText.load`. -/
def openText (m : Model) (path : String) (read : Except String String)
    (others : List (String × CellId) := []) : Model :=
  opened m path (read.bind (GidText.load others))

/-- Apply finished evaluation and projection results to the model, noting
only changes that actually differ from the current state. Returns the updated
model and whether anything changed. -/
def applyEval (m : Model) (results : List (Value × Outcome))
    (layouts : List ProjectionAnswer) (projErrs : List (CellId × String)) : Model × Bool :=
  let (m, c1) := if results != m.results then (m.change (.results results), true) else (m, false)
  let (m, c2) := if layouts != m.layouts.val then (m.change (.layouts ⟨layouts⟩), true) else (m, false)
  let (m, c3) := if projErrs != m.projectionErrors.val then (m.change (.projectionErrors ⟨projErrs⟩), true) else (m, false)
  (m, c1 || c2 || c3)

/-- The result of one background evaluation and projection pass. -/
structure EvalOutput where
  results : List (Value × Outcome)
  layouts : List ProjectionAnswer
  projErrs : List (CellId × String)
  deriving Inhabited

/-- Only one task can be running. A queued model supersedes its answers,
as does an edit in the current batch that has yet to be queued. -/
def finished (m : Model) (queued : Option Model) (out : EvalOutput) : Model × Bool :=
  if m.stale || queued.isSome then (m, false)
  else applyEval m out.results out.layouts out.projErrs

/-- A superseded evaluation changes nothing, including projected layouts
and errors, even on the tick that a new edit arrives. -/
theorem superseded_eval (m : Model) (queued : Option Model) (out : EvalOutput)
    (h : m.stale = true ∨ queued.isSome = true) : finished m queued out = (m, false) := by
  simp only [finished, Bool.or_eq_true_iff.mpr h, ite_true]

/-- With no newer edit waiting, the finished pass supplies all three
answers together and leaves the document alone. -/
theorem current_eval (m : Model) (out : EvalOutput) (h : m.stale = false) :
    let reply := finished m none out
    let after := if reply.2 then reply.1 else m
    after.doc = m.doc ∧ after.results = out.results ∧ after.layouts.val = out.layouts ∧
      after.projectionErrors.val = out.projErrs := by
  simp only [finished, h, Option.isSome_none, Bool.false_or, Bool.false_eq_true, ite_false, applyEval]
  split <;> split <;> split <;> rename_i hr hl he <;> simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hr hl he <;>
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> first | rfl | symm; assumption

/-- Additional authority check for actual portable-profile passes. The
existing generation/queue guard still decides supersession; a portable
reply also carries the exact authored revisions. Initial/progressive
pictures cannot clear the conservative ownership fence. -/
def applyProfileEval (m : Model) (out : EvalOutput) (final : Bool) (active : Bool := false) : Model × Bool :=
  if out.layouts.any (fun a => !a.currentAt m.documentRevision m.reviewRevision) then (m,false)
  else
    let observed := active || out.layouts.any ProjectionAnswer.isPortable
    let fenced := if observed && !m.portableActive then
        {m with portableActive := true, portableDirty := true}
      else m
    let (made,changed) := applyEval fenced out.results out.layouts out.projErrs
    let after := if final then made.acceptPortable observed else made
    (after, changed || m.portableActive != after.portableActive ||
      m.portableDirty != after.portableDirty)

/-- Actual worker replies use this guard for both initial/progressive
and final answers, but only the accepted final result releases the fence. -/
def finishedProfile (m : Model) (queued : Option Model) (out : EvalOutput)
    (final : Bool) (active : Bool := false) : Model × Bool :=
  if m.stale || queued.isSome then (m,false)
  else applyProfileEval m out final active

theorem superseded_profile_eval (m : Model) (queued : Option Model) (out : EvalOutput)
    (final active : Bool) (h : m.stale = true ∨ queued.isSome = true) :
    finishedProfile m queued out final active = (m,false) := by
  simp only [finishedProfile, Bool.or_eq_true_iff.mpr h, ite_true]

theorem stale_profile_revision (m : Model) (out : EvalOutput) (final active : Bool)
    (h : out.layouts.any (fun a => !a.currentAt m.documentRevision m.reviewRevision) = true) :
    applyProfileEval m out final active = (m,false) := by
  simp only [applyProfileEval, h, ite_true]

/-! ## File Laws -/

/-- **Save then open gives the exact same document**: serializing `m` via
`savePayload` and opening that text into any model `m'` via `openText`
recovers `m.doc` identically, clears `dirty`, `prompt`, and `openAsked`,
and records `file = some path`. -/
theorem save_then_open_doc (m m' : Model) (path : String) (others : List (String × CellId)) :
    let out := openText m' path (.ok (savePayload m)) others
    out.doc = m.doc ∧ out.dirty = false ∧ out.file = some path ∧
      out.prompt = none ∧ out.openAsked = none := by
  have same : GidText.load others (savePayload m) = .ok m.doc := by
    unfold savePayload
    split
    · exact GidText.load_writeCompactSelective m.doc others
    · exact GidText.load_write m.doc m.library others
  simp only [openText, opened, Except.bind, same]
  exact ⟨(Model.opened_doc m' m.doc (some path)).1, rfl, rfl, trivial, trivial⟩

/-- **Successful save clears `dirty` and preserves `doc`**. -/
theorem save_ok_clears_dirty (m : Model) (path : String) :
    let out := saved m path (.ok ())
    out.doc = m.doc ∧ out.dirty = false ∧ out.file = some path ∧
      out.prompt = none ∧ out.saveAsked = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Failed save leaves `doc` untouched and `dirty` unchanged** (in particular,
a dirty document stays dirty), clears `saveAsked`, and reports the error. -/
theorem save_err_keeps_dirty (m : Model) (path err : String) :
    let out := saved m path (.error err)
    out.doc = m.doc ∧ out.dirty = m.dirty ∧ out.file = m.file ∧
      out.saveAsked = none ∧ out.prompt = some (.path .save (.of path) (some err)) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Failed open leaves the document untouched**: whether reading or parsing
fails, `doc`, `dirty`, `file`, `undo`, and `redo` are all unchanged, `openAsked`
is cleared, and the error is shown in the path prompt. -/
theorem open_err_keeps_doc (m : Model) (path err : String) :
    let out := opened m path (.error err)
    out.doc = m.doc ∧ out.dirty = m.dirty ∧ out.file = m.file ∧
      out.undo = m.undo ∧ out.redo = m.redo ∧
      out.openAsked = none ∧ out.prompt = some (.path .open_ (.of path) (some err)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Failed file read leaves the document untouched** at the raw text level. -/
theorem openText_err_keeps_doc (m : Model) (path err : String) (others : List (String × CellId)) :
    let out := openText m path (.error err) others
    out.doc = m.doc ∧ out.dirty = m.dirty ∧ out.file = m.file ∧
      out.undo = m.undo ∧ out.redo = m.redo ∧ out.openAsked = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Cut-then-Paste Law -/

private theorem foldr_brought_nil (cells : Std.ExtTreeMap CellId Value) (d : Document)
    (hsub : ∀ c ∈ cells, c ∈ d.cells) :
    cells.foldr (init := ([] : List Model.Write))
      (fun c v acc => if d.cells.contains c then acc else .define c v :: acc) = [] := by
  rw [Std.ExtTreeMap.foldr_eq_foldr_toList]
  have go : ∀ (xs : List (CellId × Value)), (∀ kv ∈ xs, kv.1 ∈ d.cells) →
      xs.foldr (fun kv acc => if d.cells.contains kv.1 then acc else Model.Write.define kv.1 kv.2 :: acc) [] = [] := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons kv rest ih =>
      have hmem : kv.1 ∈ d.cells := hxs kv (by simp)
      have hcont : d.cells.contains kv.1 = true := Std.ExtTreeMap.mem_iff_contains.mp hmem
      simp only [List.foldr, hcont, ↓reduceIte]
      exact ih (fun y hy => hxs y (by simp [hy]))
  apply go
  intro kv hkv
  have hget := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hkv
  have hmem_cells : kv.1 ∈ cells := by
    cases hc : cells.contains kv.1 with
    | true => exact Std.ExtTreeMap.mem_iff_contains.mpr hc
    | false =>
      have hnone : cells[kv.1]? = none :=
        Std.ExtTreeMap.getElem?_eq_none (by rw [Std.ExtTreeMap.mem_iff_contains, hc]; decide)
      rw [hnone] at hget; cases hget
  exact hsub kv.1 hmem_cells

private theorem written_preserves_mem_cells (d : Document) (l : Location) (w : Option Value)
    (hsteps : l.steps ≠ []) : ∀ c ∈ d.cells, c ∈ (d.written l w).cells := by
  intro c hc
  obtain ⟨start, steps⟩ := l
  cases steps with
  | nil => exact absurd rfl hsteps
  | cons s rest =>
    cases start with
    | root => exact hc
    | cell id =>
      unfold Document.written Model.definedWithin
      dsimp only
      cases hd : d.cells[id]? with
      | none => exact hc
      | some r =>
        simp only [Std.ExtTreeMap.mem_insert]
        exact Or.inr hc

private theorem written_lands_same (d : Document) (l : Location) (w : Option Value)
    (hsteps : l.steps ≠ []) (hlands : d.lands l = true) :
    (d.written l w).lands l = true := by
  obtain ⟨start, steps⟩ := l
  cases steps with
  | nil => exact absurd rfl hsteps
  | cons s rest =>
    have hval_lands : ∀ r : Value, r.lands (s :: rest) = true → (r.written (s :: rest) w).lands (s :: rest) = true := by
      intro r hr
      have hback := Value.written_back (s :: rest) r w
      have hput := Value.put_lands (s :: rest) (by simp) (r.written (s :: rest) w) (r.at? (s :: rest))
      -- Direct: r.written (s :: rest) w preserves container structure along s :: rest
      have go : ∀ (tp : TreePath), tp ≠ [] → ∀ (v : Value) (x : Option Value),
          v.lands tp = true → (v.written tp x).lands tp = true := by
        intro tp
        induction tp with
        | nil => intro h; exact absurd rfl h
        | cons t ts ih =>
          intro _ v x hv
          cases ts with
          | nil =>
            cases v with
            | cell _ | blob _ => cases t <;> simp [Value.lands, Value.fits] at hv
            | record fields =>
              cases t with
              | element _ => simp [Value.lands, Value.fits] at hv
              | key k => cases x <;> simp [Value.written, Value.put, Value.set, Value.without, Value.setStep, Value.withoutStep, Option.getD, Value.lands, Value.fits]
            | list items =>
              cases t with
              | key _ => simp [Value.lands, Value.fits] at hv
              | element p => cases x <;> simp [Value.written, Value.put, Value.set, Value.without, Value.setStep, Value.withoutStep, Option.getD, Value.lands, Value.fits]
          | cons t2 ts2 =>
            simp only [Value.lands] at hv
            cases hst : v.step? t with
            | none => rw [hst] at hv; cases hv
            | some inner =>
              rw [hst] at hv
              simp only [Option.any_some] at hv
              have hinner := ih (by simp) inner x hv
              have hput_some := Value.put_lands (t2 :: ts2) (by simp) inner x
              rw [hv] at hput_some
              cases hp : inner.put (t2 :: ts2) x with
              | none => rw [hp] at hput_some; cases hput_some
              | some inner' =>
                have hinner'_eq : inner.written (t2 :: ts2) x = inner' := by
                  simp [Value.written, hp]
                rw [hinner'_eq] at hinner
                have hss := Value.setStep_some v t inner hst inner'
                cases hv' : v.setStep t inner' with
                | none => rw [hv'] at hss; cases hss
                | some v' =>
                  have hvw : v.written (t :: t2 :: ts2) x = v' := by
                    cases x with
                    | some xv =>
                      have hset_inner : inner.set (t2 :: ts2) xv = some inner' := hp
                      simp [Value.written, Value.put, Value.set, Bind.bind, hst, hset_inner, hv']
                    | none =>
                      have hwo_inner : inner.without (t2 :: ts2) = some inner' := hp
                      simp [Value.written, Value.put, Value.without, Bind.bind, hst, hwo_inner, hv']
                  rw [hvw]
                  simp only [Value.lands, Value.step_setStep_same v t inner' v' hv', Option.any_some]
                  exact hinner
      exact go (s :: rest) (by simp) r w hr
    cases start with
    | root =>
      unfold Document.lands Document.startValue? at hlands ⊢
      cases hr : d.root with
      | none => rw [hr] at hlands; cases hlands
      | some r =>
        rw [hr] at hlands
        simp only [Option.any_some] at hlands
        simp [Document.written, hr, hval_lands r hlands]
    | cell id =>
      unfold Document.lands at hlands ⊢
      rw [Document.startValue_cell] at hlands ⊢
      cases hr : d.cells[id]? with
      | none => rw [hr] at hlands; cases hlands
      | some r =>
        rw [hr] at hlands
        simp only [Option.any_some] at hlands
        simp [Document.written, Model.definedWithin, hr, Std.ReflCmp.compare_self, hval_lands r hlands]

/-- Cutting a writable acyclic inner value copies it and deletes exactly
that value. Immediate paste restores the exact document at the same key
or position. If the projection hides the hole, no selection remains and
paste leaves the cut document untouched. -/
theorem cut_then_paste_restores (r : Model.Reading) (m : Model) (sel : Selection) (v : Value)
    (l : Location)
    (hs : m.selection = some sel)
    (hed : sel.editing = none)
    (hstage : sel.stage = .edge)
    (hprompt : m.prompt = none)
    (hwr : m.doc.writable m.library sel.path = true)
    (hat : m.doc.at? sel.path = some v)
    (hloc : m.doc.location? sel.path = some l)
    (hsteps : l.steps ≠ [])
    (hlands : m.doc.lands l = true)
    (hacyc : Progred.Laws.AcyclicAt m.doc sel.path) :
    let cut := Model.perform r m .cut
    ∃ text clip made,
      cut.copied = some (.gid text) ∧
      GidText.load [] text = .ok clip ∧
      ({ m with copied := some (.gid text) } : Model).write [.delete sel.path] = some made ∧
      cut.doc = m.doc.written l none ∧
      let pasted := paste (copyDelivered cut) text (some clip)
      ((r.drawn (made.vacated sel.path) = false ∧ cut.selection = none ∧ pasted.doc = cut.doc) ∨
        (r.drawn (made.vacated sel.path) = true ∧
          cut.selection.map (fun s => (s.path, s.stage)) = some (sel.path, .pending) ∧
          pasted.doc = m.doc)) := by
  have hfind : m.at? sel.path = some v := Progred.Laws.Document.find?_of_at? m.doc m.library sel.path v hat
  let text := GidText.write { root := some v, cells := Model.reach m.doc (GidText.mentions v) } m.library
  let clip : Document := { root := some v, cells := Model.reach m.doc (GidText.mentions v) }
  have hclip : Model.clipping m = some text := by simp [Model.clipping, hs, hfind, text]
  have hload : GidText.load [] text = .ok clip := GidText.load_write clip m.library []
  let m0 : Model := { m with copied := some (.gid text) }
  have hdel_doc : m0.doc.delete sel.path = some (m.doc.written l none) := by
    show m.doc.delete sel.path = _
    simp [Document.delete, hloc, Document.deleteAt_eq, hlands]
  have hwd := Model.write_doc m0 [.delete sel.path] false
  simp only [Model.Write.madeAll, Model.Write.made, hdel_doc, Option.bind_some] at hwd
  cases hw : m0.write [.delete sel.path] false with
  | none => rw [hw] at hwd; cases hwd
  | some made =>
    rw [hw] at hwd
    simp only [Option.map_some, Option.some.injEq] at hwd
    have hmade_lib : made.library = m.library := by
      simp only [Model.write, Option.map_eq_some_iff] at hw
      obtain ⟨_, _, rfl⟩ := hw
      exact Model.changing_library _ m0
    have hmade_copied : made.copied = some (.gid text) := by
      simp only [Model.write, Option.map_eq_some_iff] at hw
      obtain ⟨_, _, rfl⟩ := hw
      exact Model.enact_copied m0 _ false
    have hmade_prompt : made.prompt = none := by
      simp only [Model.write, Option.map_eq_some_iff] at hw
      obtain ⟨_, _, rfl⟩ := hw
      exact (Model.enact_prompt m0 _ false).trans hprompt
    have hcut : Model.perform r m .cut =
        if r.drawn (made.vacated sel.path) then made.vacated sel.path else made.selecting none := by
      unfold Model.perform
      simp only [hs, hed, hstage, hwr, beq_self_eq_true, Bool.and_self, ↓reduceIte, hclip]
      show Model.delete r m0 sel = _
      unfold Model.delete
      have hfind0 : m0.at? sel.path = some v := hfind
      simp only [hfind0, Option.isSome_some, hstage, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      rw [hw]
    by_cases hidden : r.drawn (made.vacated sel.path) ≠ true
    · simp only [hidden] at hcut
      refine ⟨text, clip, made, ?_, hload, hw, ?_, Or.inl ⟨by simpa using hidden, ?_, ?_⟩⟩
      · rw [hcut]; exact hmade_copied
      · rw [hcut]; exact hwd
      · rw [hcut]; rfl
      · rw [hcut]
        let cut := copyDelivered (made.selecting none)
        have hp : cut.prompt.isSome = false := by
          change made.prompt.isSome = false
          rw [hmade_prompt]; rfl
        change (paste cut text (some clip)).doc = cut.doc
        unfold paste
        simp only [Option.isNone_some, Bool.false_and, hp, Bool.false_eq_true, ↓reduceIte]
        rw [(Progred.Laws.caretIn_silent _).doc]
        rfl
    simp at hidden
    have hcut_eq : Model.perform r m .cut =
        made.selecting (some { path := sel.path, stage := .pending, anchor := made.anchorFor sel.path }) := by
      simp only [hidden, ↓reduceIte] at hcut
      exact hcut
    refine ⟨text, clip, made, ?_, hload, hw, ?_, Or.inr ⟨hidden, ?_, ?_⟩⟩
    · rw [hcut_eq]; exact hmade_copied
    · rw [hcut_eq]; exact hwd
    · rw [hcut_eq]; rfl
    · let m1 : Model := { copyDelivered (Model.perform r m .cut) with pasteAsked := false }
      have hm1_prompt : (copyDelivered (Model.perform r m .cut)).prompt = none := by
        show (Model.perform r m .cut).prompt = none
        rw [hcut_eq]; exact hmade_prompt
      have hm1_doc : m1.doc = m.doc.written l none := by
        show (Model.perform r m .cut).doc = _; rw [hcut_eq]; exact hwd
      have hm1_lib : m1.library = m.library := by
        show (Model.perform r m .cut).library = _; rw [hcut_eq]; exact hmade_lib
      have hm1_sel : m1.selection = some { path := sel.path, stage := .pending, anchor := made.anchorFor sel.path } := by
        show (Model.perform r m .cut).selection = _; rw [hcut_eq]; rfl
      -- Every cell in clip.cells (= reach m.doc ...) is still in m1.doc.cells
      have hsub : ∀ c ∈ clip.cells, c ∈ m1.doc.cells := by
        intro c hc
        rw [hm1_doc]
        exact written_preserves_mem_cells m.doc l none hsteps c (Model.reach_mem_cells m.doc (GidText.mentions v) c hc)
      have hbrought : clip.cells.foldr (init := ([] : List Model.Write))
          (fun c d acc => if m1.doc.cells.contains c then acc else .define c d :: acc) = [] :=
        foldr_brought_nil clip.cells m1.doc hsub
      -- Location of sel.path in m1.doc is still l
      have hloc1 : m1.doc.location? sel.path = some l := by
        rw [hm1_doc]
        unfold Document.location? at hloc ⊢
        rcases hsp : Document.split sel.path with ⟨_ | toCell, steps⟩
        · rw [hsp] at hloc; exact hloc
        · rw [hsp] at hloc
          dsimp only at hloc
          cases htc : m.doc.at? toCell with
          | none => rw [htc] at hloc; cases hloc
          | some u =>
            rw [htc] at hloc
            cases u with
            | blob _ | list _ | record _ => cases hloc
            | cell cid =>
              simp only [Option.some.injEq] at hloc
              have htc' : (m.doc.written l none).at? toCell = some (.cell cid) := by
                apply hacyc toCell steps cid (m.doc.written l none) hsp htc
                · intro x
                  rw [← hloc]
                  cases steps with
                  | nil => rw [← hloc] at hsteps; exact absurd rfl hsteps
                  | cons _ _ =>
                    unfold Document.written Model.definedWithin
                    dsimp only
                    cases hd : m.doc.cells[cid]? with
                    | none => exact Or.inl rfl
                    | some _ =>
                      by_cases hxc : x = cid
                      · exact Or.inr hxc
                      · have hne_cmp : compare cid x ≠ .eq := fun h => hxc (Std.LawfulEqCmp.eq_of_compare h).symm
                        exact Or.inl (by simp [Std.ExtTreeMap.getElem?_insert, hne_cmp])
                · rw [← hloc]
                  cases steps with
                  | nil => rw [← hloc] at hsteps; exact absurd rfl hsteps
                  | cons _ _ => rfl
              dsimp only
              rw [htc', ← hloc]
      -- Writable still holds in m1.doc
      have hwr1 : m1.doc.writable m1.library sel.path = true := by
        rw [hm1_lib]
        unfold Document.writable at hwr ⊢
        rcases hsp : Document.split sel.path with ⟨_ | toCell, steps⟩
        · rfl
        · rw [hsp] at hwr
          dsimp only at hwr
          have htc : ∃ cid, m.doc.at? toCell = some (.cell cid) := by
            unfold Document.location? at hloc
            rw [hsp] at hloc
            dsimp only at hloc
            cases h1 : m.doc.at? toCell with
            | none => rw [h1] at hloc; cases hloc
            | some u =>
              rw [h1] at hloc
              cases u with
              | cell cid => exact ⟨cid, rfl⟩
              | blob _ | list _ | record _ => cases hloc
          obtain ⟨cid, htc⟩ := htc
          have htc_find : m.doc.find? m.library toCell = some (.cell cid) :=
            Progred.Laws.Document.find?_of_at? m.doc m.library toCell (.cell cid) htc
          rw [htc_find] at hwr
          have htc1 : m1.doc.at? toCell = some (.cell cid) := by
            unfold Document.location? at hloc hloc1
            rw [hsp] at hloc hloc1
            dsimp only at hloc hloc1
            rw [htc] at hloc
            cases h2 : m1.doc.at? toCell with
            | none => rw [h2] at hloc1; cases hloc1
            | some u =>
              rw [h2] at hloc1
              cases u with
              | cell cid2 =>
                simp only [Option.some.injEq] at hloc hloc1
                rw [← hloc] at hloc1
                injection hloc1 with hstart _
                injection hstart with hcid
                rw [hcid]
              | blob _ | list _ | record _ => cases hloc1
          dsimp only
          rw [Progred.Laws.Document.find?_of_at? m1.doc m.library toCell (.cell cid) htc1]
          exact hwr
      -- Now m1.doc.set sel.path v = some m.doc!
      have hlands1 : m1.doc.lands l = true := by
        rw [hm1_doc]; exact written_lands_same m.doc l none hsteps hlands
      have hval_l : m.doc.valueAt l = some v := (Document.location_value m.doc sel.path l hloc).trans hat
      have hset1 : m1.doc.set sel.path v = some m.doc := by
        simp only [Document.set, hloc1, Option.bind_some, Document.setAt_eq, hlands1, ↓reduceIte]
        congr 1
        rw [hm1_doc, ← hval_l, Document.written_back]
      have hwd2 := Model.write_doc m1 [.set sel.path v] false
      simp only [Model.Write.madeAll, Model.Write.made, hset1, Option.bind_some] at hwd2
      cases hw2 : m1.write [.set sel.path v] false with
      | none => rw [hw2] at hwd2; cases hwd2
      | some made2 =>
        rw [hw2] at hwd2
        simp only [Option.map_some, Option.some.injEq] at hwd2
        have hpn : (copyDelivered (Model.perform r m .cut)).prompt.isSome = false := by
          rw [hm1_prompt]; rfl
        show (paste (copyDelivered (Model.perform r m .cut)) text (some clip)).doc = m.doc
        unfold paste
        simp only [Option.isNone_some, Bool.false_and, hpn, Bool.false_eq_true, ↓reduceIte]
        rw [(Progred.Laws.caretIn_silent _).doc]
        have hp_eq : Model.pasted m1 text (some clip) = (made2.unfolded sel.path).rest sel.path := by
          unfold Model.pasted
          simp only [hm1_sel, hwr1, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            Bool.not_true, Option.bind_some]
          have noLabel : m1.labelWrites sel.path = [] := by
            unfold Model.labelWrites
            rw [hm1_sel]
            split <;> rfl
          rw [noLabel]
          change (match m1.write (clip.cells.foldr (init := []) (fun c d acc =>
              if m1.doc.cells.contains c then acc else .define c d :: acc) ++ [.set sel.path v]) false with
            | some made => (made.unfolded sel.path).rest sel.path
            | none => m1) = _
          rw [hbrought, List.nil_append, hw2]
        change (Model.pasted m1 text (some clip)).doc = m.doc
        rw [hp_eq]
        exact ((Progred.Laws.unfolded_fold made2 sel.path).doc).trans hwd2

end Progred.Protocol
