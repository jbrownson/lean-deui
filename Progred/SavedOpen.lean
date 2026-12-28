import Progred.Protocol
import Progred.PreparedPage
import Std.Sync.Mutex

/-! Ordinary saved-GID Open is asynchronous in the native host. It is not
Lean Import, does not elaborate code, and has no graph/undo effect until the
still-current loading request accepts the validated file and libraries.
The worker is supplied the same read helper as synchronous hosts. -/
namespace Progred.SavedOpen

open Progred

structure Loaded where
  doc : Document
  libraries : Library
  sources : List LibrarySource
  /-- Revalidate the selected file snapshot after a later pure preparation. -/
  verify : IO (Except String Unit) := pure (.ok ())

/-- Extensional exact graph comparison with a safe shared-object fast path.
No hash, pointer-only identity or approximate comparison is used. -/
def sameDocument (a b : Document) : Bool :=
  withPtrEq a b (fun _ => a.root == b.root && a.cells.toList == b.cells.toList)
    (by intro h; subst b; simp)

@[simp] theorem sameDocument_refl (d : Document) : sameDocument d d = true := by
  simp [sameDocument, withPtrEq]

theorem sameDocument_sound {a b : Document} (h : sameDocument a b = true) :
    a.root = b.root ∧ a.cells.toList = b.cells.toList := by
  simpa [sameDocument, withPtrEq, Bool.and_eq_true] using h

theorem sameDocument_iff {a b : Document} : sameDocument a b = true ↔ a = b := by
  constructor
  · intro h
    rcases sameDocument_sound h with ⟨root,cells⟩
    have exactCells := Std.ExtTreeMap.toList_inj.mp cells
    cases a
    cases b
    simp_all
  · rintro rfl
    exact sameDocument_refl _

/-- History never changes from a pending exact modal load. Guard its actual
content as well, so a programmatic/pending response cannot slip a changed
history past a matching loading card or matching visible graph. -/
private def sameChange : Change → Change → Bool
  | .write p v, .write q w => p == q && v == w
  | .document d l s, .document e k t => sameDocument d e && l == k && s == t
  | .libraryView l s, .libraryView k t => l == k && s == t
  | .select a, .select b => a == b
  | .folds a, .folds b => a == b
  | .results a, .results b => a == b
  | .layouts a, .layouts b => a == b
  | .preset a, .preset b => a == b
  | .focus a, .focus b => a == b
  | .projectionErrors a, .projectionErrors b => a == b
  | _, _ => false

@[simp] private theorem sameChange_refl (c : Change) : sameChange c c = true := by
  cases c <;> simp [sameChange]

private theorem sameChange_sound {a b : Change} (h : sameChange a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [sameChange, Bool.and_eq_true, sameDocument_iff]

private def sameChanges : List Change → List Change → Bool
  | [], [] => true
  | a::as, b::bs => sameChange a b && sameChanges as bs
  | _, _ => false

@[simp] private theorem sameChanges_refl (xs : List Change) : sameChanges xs xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sameChanges, ih]

private theorem sameChanges_sound (a b : List Change) (h : sameChanges a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [sameChanges]
  | cons x xs ih =>
    cases b with
    | nil => simp [sameChanges] at h
    | cons y ys =>
      have both : sameChange x y = true ∧ sameChanges xs ys = true := by
        simpa [sameChanges, Bool.and_eq_true] using h
      simp [sameChange_sound both.1, ih ys both.2]

private def historyEqual : List (List Change) → List (List Change) → Bool
  | [], [] => true
  | a::as, b::bs => sameChanges a b && historyEqual as bs
  | _, _ => false

@[simp] private theorem historyEqual_refl (xs : List (List Change)) : historyEqual xs xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [historyEqual, ih]

private theorem historyEqual_sound (a b : List (List Change)) (h : historyEqual a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [historyEqual]
  | cons x xs ih =>
    cases b with
    | nil => simp [historyEqual] at h
    | cons y ys =>
      have both : sameChanges x y = true ∧ historyEqual xs ys = true := by
        simpa [historyEqual, Bool.and_eq_true] using h
      simp [sameChanges_sound x y both.1, ih ys both.2]

def sameHistory (a b : List (List Change)) : Bool :=
  withPtrEq a b (fun _ => historyEqual a b) (by intro h; subst b; simp)

@[simp] theorem sameHistory_refl (xs : List (List Change)) : sameHistory xs xs = true := by
  simp [sameHistory, withPtrEq]

theorem sameHistory_iff {a b : List (List Change)} : sameHistory a b = true ↔ a = b := by
  constructor
  · intro h
    exact historyEqual_sound a b h
  · rintro rfl
    exact sameHistory_refl _

/-- Captured after the existing dirty/discard and path-selection flow.
The graph, library view and history are persistent shared values. A
resize, projection result or focus change is not a graph replacement. -/
structure Snapshot where
  revision : Nat
  doc : Document
  file : Option String
  extraLib : Shared Library
  documentSources : List LibrarySource
  sessionLib : Library
  sessionSources : List LibrarySource
  stepsFromSave : Option Int
  undo : List (List Change)
  redo : List (List Change)

def Snapshot.of (m : Model) : Snapshot :=
  ⟨m.documentRevision,m.doc,m.file,m.extraLib,m.documentSources,m.sessionLib,m.sessionSources,m.stepsFromSave,m.undo,m.redo⟩

def Snapshot.matches (s : Snapshot) (m : Model) : Bool :=
  s.revision == m.documentRevision && s.file == m.file && s.stepsFromSave == m.stepsFromSave &&
  sameDocument s.doc m.doc && s.extraLib == m.extraLib &&
  equal s.documentSources m.documentSources && equal s.sessionLib m.sessionLib &&
  equal s.sessionSources m.sessionSources && sameHistory s.undo m.undo && sameHistory s.redo m.redo

@[simp] theorem Snapshot.matches_of (m : Model) : (Snapshot.of m).matches m = true := by
  simp [Snapshot.of, Snapshot.matches, equal_refl]

/-- The guard certifies the whole authored snapshot, including histories
and graph revision, not merely a filename or a visually equal record. -/
theorem Snapshot.matches_sound (s : Snapshot) (m : Model) (h : s.matches m = true) :
    s.revision = m.documentRevision ∧ s.file = m.file ∧ s.stepsFromSave = m.stepsFromSave ∧
    s.doc = m.doc ∧ s.extraLib = m.extraLib ∧ s.documentSources = m.documentSources ∧
    s.sessionLib = m.sessionLib ∧ s.sessionSources = m.sessionSources ∧ s.undo = m.undo ∧ s.redo = m.redo := by
  simpa [Snapshot.matches, Bool.and_eq_true, and_assoc, sameDocument_iff, sameHistory_iff, equal, withPtrEq] using h

def applyLoaded (m : Model) (path : String) (result : Except String Loaded) : Model :=
  match result with
  | .error e => Protocol.opened m path (.error e)
  | .ok loaded =>
    let opened := Protocol.opened m path (.ok loaded.doc) loaded.libraries loaded.sources
    let folds := LeanData.initialFolds loaded.doc
    if folds.isEmpty then opened else opened.folding folds

/-- Failed read/parse/library validation never installs even a partial
snapshot or clears the previous unsaved history. -/
theorem failed_keeps (m : Model) (path e : String) :
    let out := applyLoaded m path (.error e)
    out.doc = m.doc ∧ out.file = m.file ∧ out.extraLib = m.extraLib ∧
      out.documentSources = m.documentSources ∧ out.undo = m.undo ∧
      out.redo = m.redo ∧ out.stepsFromSave = m.stepsFromSave ∧ out.documentRevision = m.documentRevision := by
  repeat' constructor

theorem loaded_installs (m : Model) (path : String) (loaded : Loaded) :
    let out := applyLoaded m path (.ok loaded)
    out.doc = loaded.doc ∧ out.file = some path ∧
    out.extraLib.val = Library.merge m.sessionLib loaded.libraries ∧
    out.documentSources = loaded.sources ∧ out.undo = [] ∧ out.redo = [] ∧
    out.dirty = false ∧ out.prompt = none ∧ out.openAsked = none := by
  simp only [applyLoaded]
  split <;> repeat' constructor

/-- The exact raw model/viewport already fitted by the native worker.
Only standard projection reply changes may be applied before installation. -/
structure Prepared where
  setting : Boxed.Setting
  model : Model
  kept : Boxed.Kept setting model

structure Ready where
  path : String
  generation : Nat
  prior : Snapshot
  prepared : Prepared

private def loadingCard (path : String) (generation : Nat) (m : Model) : Bool :=
  match m.prompt with
  | some (.browse {view := .fileLoading p n _, ..}) => p == path && n == generation
  | _ => false

/-- No layout cache is transferred across a changed document, library
snapshot, selection, fold, preset, or focus. Only the pure standard
projection reply fields may be different in the accepted model. -/
def compatibleRead (a b : Model) : Bool :=
  sameDocument a.doc b.doc && a.selection == b.selection && a.folds == b.folds &&
  a.preset == b.preset && a.focus == b.focus && a.extraLib == b.extraLib &&
  equal a.documentSources b.documentSources

theorem compatibleRead_sound (a b : Model) (h : compatibleRead a b = true) :
    a.toRead = {b.toRead with results := a.results,layouts := a.layouts,projectionErrors := a.projectionErrors} := by
  have fields : a.doc = b.doc ∧ a.selection = b.selection ∧ a.folds = b.folds ∧
      a.preset = b.preset ∧ a.focus = b.focus ∧ a.extraLib = b.extraLib ∧
      a.documentSources = b.documentSources := by
    simpa [compatibleRead, Bool.and_eq_true, and_assoc, sameDocument_iff, equal, withPtrEq] using h
  rcases fields with ⟨doc,sel,fold,preset,focus,lib,sources⟩
  cases ha : a.toRead
  cases hb : b.toRead
  simp_all

/-- Reset the visible page to the exact prepared cache, retargeted by
the ordinary derivative to any standard first projection answer the host
has already accepted. The guard checks the same old loading request,
new graph/revision/file, actual setting, and all remaining read fields.
A changed viewport, split, or unmatched edit falls back to normal editing. -/
def Ready.install (r : Ready) (w : Boxed.Window) (es : List Model.Edit) : Option Boxed.Window := do
  if h : es.isEmpty = false then
    guard (loadingCard r.path r.generation w.m && r.prior.matches w.m && w.m.split.isNone)
    let target := Deui.run Editor.edits es w.m
    guard (target.file == some r.path && target.documentRevision == r.prepared.model.documentRevision &&
      target.prompt.isNone && target.toTop && target.split.isNone)
    let setting := Boxed.paneSetting w.d w.width target.split.isSome
    if hv : r.prepared.setting = setting then
      if hr : compatibleRead r.prepared.model target = true then
        have hne : es ≠ [] := by intro e; simp [e] at h
        have taken := Editor.run_taken_of_ne_nil es w.m hne
        let moved := Boxed.PreparedPage.retarget r.prepared.kept (compatibleRead_sound _ _ hr) taken
        let layout : Boxed.Kept setting target := hv ▸ moved
        let refocused := decide (target.otherFocus ≠ w.m.otherFocus)
        return w.notingReset {w with
          m := target, takenUp := Editor.run_base es w.m w.takenUp, layout, other := none, offerStart := none
          otherScroll := if refocused then 0 else w.otherScroll
          otherAcross := if refocused then 0 else w.otherAcross}
      else none
    else none
  else none

/-- The native Main and headless replay use this same safe branch. The
fallback is deliberately lazy, not computed alongside a prepared page. -/
def installOrEdit (w : Boxed.Window) (es : List Model.Edit) (r : Option Ready) : Boxed.Window × Bool :=
  match r.bind (fun ready => ready.install w es) with
  | some prepared => (prepared,true)
  | none => (w.edited es,false)

structure Job where
  path : String
  generation : Nat
  prior : Snapshot
  load : IO (Except String (Loaded × Option Prepared))

def Job.view (job : Job) : BrowseView := .fileLoading job.path job.generation

def Job.cardCurrent (job : Job) (m : Model) : Bool :=
  loadingCard job.path job.generation m

def Job.current (job : Job) (m : Model) : Bool :=
  job.cardCurrent m && m.openAsked.isNone && job.prior.matches m

def Job.accept (job : Job) (m : Model) (answer : Except String Loaded) : Model :=
  if job.current m then applyLoaded m job.path answer else m

theorem Job.stale_inert (job : Job) (m : Model) (result : Except String Loaded)
    (h : job.current m = false) : job.accept m result = m := by
  simp [Job.accept, h]

theorem Job.cancelled_inert (job : Job) (m : Model) (result : Except String Loaded)
    (h : m.prompt = none) : job.accept m result = m := by
  simp [Job.accept, Job.current, Job.cardCurrent, loadingCard, h]

structure Running where
  job : Job
  task : Task (Except IO.Error (Except String (Loaded × Option Prepared)))
  retained : Bool := true

/-- One running read and the latest queued request, never one task per
click. Cancellation is cooperative; an already-running pure parser can
finish without ever installing its obsolete result. Only the native host
installs this optional owner; synchronous/browser reading is unchanged. -/
structure Work where
  next : IO.Ref Nat
  running : IO.Ref (Option Running)
  queued : IO.Ref (Option Job)
  viewport : Std.Mutex (Option Boxed.Setting)
  progress : Std.Mutex (Option (Nat × Nat × Nat))
  ready : IO.Ref (Option Ready)

def Work.new : IO Work := do
  return ⟨← IO.mkRef 0, ← IO.mkRef none, ← IO.mkRef none, ← Std.Mutex.new none, ← Std.Mutex.new none, ← IO.mkRef none⟩

def Work.setViewport (work : Work) (setting : Option Boxed.Setting) : IO Unit :=
  work.viewport.atomically (set setting)

def Work.takeReady (work : Work) : IO (Option Ready) :=
  work.ready.modifyGet (fun p => (p,none))

def Work.busy (w : Work) : IO Bool := do
  return (← w.running.get).isSome || (← w.queued.get).isSome

private def obsoleteCard (job : Job) (m : Model) : Model × Bool :=
  if job.cardCurrent m && m.openAsked.isNone then
    (applyLoaded m job.path (.error "The current document changed while opening. Choose the file again."),true)
  else (m,false)

def Work.poll (work : Work) (m : Model) : IO (Model × Bool) := do
  let mut current := m
  let mut changed := false
  if let some running ← work.running.get then
    if ← IO.hasFinished running.task then
      work.running.set none
      if running.retained then
        if running.job.current current then
          let result := match running.task.get with
            | .ok outcome => outcome
            | .error e => .error (toString e)
          match result with
          | .error e =>
            current := running.job.accept current (.error e)
          | .ok (loaded,page) =>
            current := running.job.accept current (.ok loaded)
            if let some prepared := page then
              work.ready.set (some ⟨running.job.path,running.job.generation,running.job.prior,prepared⟩)
          changed := true
        else
          let (next,updated) := obsoleteCard running.job current
          current := next
          changed := changed || updated
    else if running.retained then
      if !running.job.current current then
        IO.cancel running.task
        work.running.set (some {running with retained := false})
        let (next,updated) := obsoleteCard running.job current
        current := next
        changed := changed || updated
      else if let some (gen,done,total) ← work.progress.atomically get then
        if gen == running.job.generation then
          if let some (.browse b) := current.prompt then
            let view := .fileLoading running.job.path gen (some (done,total))
            if b.view != view then
              current := {current with prompt := some (.browse {b with view})}
              changed := true
  if let some job ← work.queued.get then
    if !job.current current then
      work.queued.set none
      let (next,updated) := obsoleteCard job current
      current := next
      changed := changed || updated
    else if (← work.running.get).isNone then
      let task ← IO.asTask job.load
      work.running.set (some ⟨job,task,true⟩)
      work.queued.set none
  return (current,changed)

def Work.begin (work : Work) (m : Model) (path : String) (load : IO (Except String Loaded)) : IO Model := do
  let generation ← work.next.modifyGet (fun n => (n,n+1))
  work.ready.set none
  work.progress.atomically (set (none : Option (Nat × Nat × Nat)))
  let job : Job := ⟨path,generation,Snapshot.of m,do
    match ← load with
    | .error e => return .error e
    | .ok loaded =>
      -- Saved data is validated before pure preparation; compiler work is
      -- still only the ordinary projection worker after accepted Open.
      let some setting ← work.viewport.atomically get | return .ok (loaded,none)
      let target := (applyLoaded m path (.ok loaded)).taken
      -- Small files and split panes retain the ordinary fast host path.
      -- This is a bounded scheduling policy, not a document/projection kind.
      unless target.split.isNone &&
          (target.doc.cells.size ≥ 512 || target.viewEntries.length ≥ 24) do
        return .ok (loaded,none)
      let page ← Boxed.PreparedPage.prepare setting target (fun done total =>
        work.progress.atomically (set (some (generation,done,total))))
      if ← IO.checkCanceled then return .error "Open cancelled"
      match ← loaded.verify with
      | .error e => return .error e
      | .ok _ => return .ok (loaded,page.map (fun k => ⟨setting,target,k⟩))⟩
  work.queued.set (some job)
  -- Start immediately, but never accept a just-started worker in this
  -- turn: send the loading card first, leaving the current graph intact.
  let pending : Model := { m with openAsked := none, prompt := some (.browse {view := job.view}), drag := none }
  return (← work.poll pending).1

def Work.stop (work : Work) : IO Unit := do
  work.queued.set none
  work.ready.set none
  work.progress.atomically (set (none : Option (Nat × Nat × Nat)))
  if let some running ← work.running.get then
    IO.cancel running.task
    work.running.set (some {running with retained := false})

end Progred.SavedOpen
