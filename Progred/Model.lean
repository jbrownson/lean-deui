import Progred.Derived.Part
import Progred.Menu
import Progred.PortableOwnership
import Deui.Lists

/-!
The editor's state: the document, the selection, folds, what evaluations
gave, and undo. Every change has one that takes it back, worked out from
the model before it's made; a write keeps those, and undo makes them, so
it costs what it undoes. What an occurrence selects, and which occurrence
a selection is, are here; where things are drawn isn't the model's.
-/

namespace Progred

/-- Both sets are part of an undo snapshot. Switching panes changes only
which set is read. -/
structure PaneFolds where
  left : List (Path × Bool) := []
  right : List (Path × Bool) := []
  deriving DecidableEq

/-- The source of a group of imported definitions, in lookup order. The
browser uses the original path to distinguish files with the same name. -/
structure LibrarySource where
  path : String
  ids : List CellId
  portable : Option PortableOwnership.Binding := none
  deriving DecidableEq

/-- A change to what the view reads of the editor's state. Each says what
changed, so what's drawn can ask whether it matters to it: the document
written at a location, which is the root or a cell's definition and steps
within it, with a value there or none; the whole document; the selection;
the folds; what evaluations and projections gave. -/
inductive Change where
  /-- The document written at a location: a value there, or none
  (`Document.written`). -/
  | write (place : Location) (value : Option Value)
  | document (d : Document) (libraries : Shared Library) (sources : List LibrarySource)
  /-- Read-only external data refreshed without editing the graph. -/
  | libraryView (libraries : Shared Library) (sources : List LibrarySource)
  | select (s : Option Selection)
  | folds (fs : PaneFolds)
  | results (rs : List (Value × Outcome))
  | layouts (ls : Shared (List ProjectionAnswer))
  | preset (p : Preset)
  | focus (where_ : Option Display.Focus)
  | projectionErrors (es : Shared (List (CellId × String)))

/-- What the view reads of the editor's state. A `Change` changes it, and
nothing else does. -/
structure Read where
  doc : Document := {}
  selection : Option Selection := none
  folds : PaneFolds := {}
  /-- What evaluations gave, by expression; `stale` when the document has
  changed since they ran. -/
  results : List (Value × Outcome) := []
  /-- Computed layouts and drawing layers, held as one object so
  parts compare it at once. -/
  layouts : Shared (List ProjectionAnswer) := ⟨[]⟩
  /-- Which level of projection is active (`all`, `plain`, `raw`). -/
  preset : Preset := .all
  focus : Option Display.Focus := none
  /-- Projection errors, by kind cell. -/
  projectionErrors : Shared (List (CellId × String)) := ⟨[]⟩
  /-- Extra read-only library cells loaded from external `.gid` library
  documents, held as one shared object for O(1) layout comparison. -/
  extraLib : Shared Library := ⟨[]⟩
  /-- Source attribution accompanies the exact library snapshot. -/
  documentSources : List LibrarySource := []

/-- Extra definitions precede the built-ins for both editing and drawing. -/
def Read.library (r : Read) : Library := Library.merge r.extraLib.val Builtin.library

/-- What the view reads, with a change made to it. -/
def Change.read : Change → Read → Read
  | .write l w, m => { m with doc := m.doc.written l w }
  | .document d libs sources, m => { m with doc := d, extraLib := libs, documentSources := sources }
  | .libraryView libs sources, m => { m with extraLib := libs, documentSources := sources }
  | .select s, m => { m with selection := s }
  | .folds fs, m => { m with folds := fs }
  | .results rs, m => { m with results := rs }
  | .layouts ls, m => { m with layouts := ls }
  | .preset p, m => { m with preset := p }
  | .focus f, m => { m with focus := f }
  | .projectionErrors es, m => { m with projectionErrors := es }

/-- A hint can describe a reference and move it up in a blank picker.
It cannot change the edit the offer makes. -/
structure ReferenceHint where
  text : String
  preferred : Bool

/-- A heading and hints for references at one place in the graph.
References are distinguished by cell identity, even when names coincide. -/
structure PickerHints where
  heading : String
  references : Std.TreeMap CellId ReferenceHint

namespace PickerHints

def site (s : Option Selection) : Option Path := do
  let sel ← s
  guard (sel.stage != .label && sel.editing.any (·.picker))
  return sel.path

/-- A background answer can land only while checking this site. Leaving
the picker or changing the document resets it to waiting. -/
inductive Reply where
  | waiting
  | checking
  | answered (hints : Option PickerHints)

def Reply.hints : Reply → Option PickerHints
  | .waiting | .checking => none
  | .answered t => t

def advance (old : Option Selection) (a : Reply) (c : Change) : Reply :=
  match c with
  | .write .. | .document .. | .libraryView .. => .waiting
  | .select s => if site old == site s then a else .waiting
  | _ => a

/-- A reply in flight cannot survive a document or library change, or
a move to a different picker. Moving within the same query is harmless. -/
theorem checking_site (s : Option Selection) (c : Change)
    (kept : advance s .checking c = .checking) (r : Read) (atSite : r.selection = s) :
    (c.read r).doc = r.doc ∧ (c.read r).library = r.library ∧
    site (c.read r).selection = site s := by
  cases c <;> simp [advance, Change.read, Read.library, atSite] at *
  exact kept.symm

abbrev Ask := Document → Library → Path → Option PickerHints

private def fresh (ask : Ask) (r : Read) : Option PickerHints :=
  (site r.selection).bind (ask r.doc r.library)

/-- Changing the query, caret or highlighted row reuses the same answer.
A change to the document, libraries or place requires a new request. -/
def answers (ask : Ask) : Deui.Cached ⟨Read, Change, Change.read⟩
    ⟨Option PickerHints, Option PickerHints, fun a _ => a⟩ where
  Cache := Read × Reply
  f r := let a := fresh ask r; (a, r, .answered a)
  df state c :=
    let next := c.read state.1
    let a := match advance state.1.selection state.2 c with
      | .waiting | .checking => fresh ask next
      | .answered a => a
    (a, next, .answered a)

/-- For any fixed answer per document, library and path, a
retained answer agrees with asking afresh after the edit. -/
theorem answers_ok (ask : Ask) : (answers ask).ok := by
  intro r c
  change Read at r
  change Change at c
  cases c with
  | select s =>
    by_cases h : site r.selection = site s <;>
      simp [answers, advance, Change.read, fresh, h, Read.library]
  | _ => rfl

end PickerHints

/-- A place to return to, without retaining text or an old document. -/
structure Visit where
  focus : Option Display.Focus
  selection : Option Path

/-- Only a copied value carries the document format. Selected text is
literal even if it happens to spell a complete document. -/
inductive Clip where
  | plain (text : String)
  | gid (text : String)
  deriving DecidableEq, Inhabited

/-- The transient gesture belongs to an individual drawn timeline control.
Screen coordinates are frozen only for the gesture; resize ends it. -/
structure OrbitDrag where
  startX : Float
  startY : Float
  initial : OrbitAngles

inductive ViewDrag where
  | seek (key : ViewKey) (total : Nat) (left width : Float)
  | seekRange (key : ViewKey) (total first last revision : Nat) (left width : Float)
  | orbit (key : ViewKey) (gesture : OrbitDrag) (width : Float)

def ViewDrag.key : ViewDrag → ViewKey
  | .seek key .. | .seekRange key .. | .orbit key .. => key

def ViewDrag.isOrbit : ViewDrag → Bool
  | .orbit .. => true
  | .seek .. | .seekRange .. => false

def ViewDrag.orbitKey (d : ViewDrag) : Option ViewKey :=
  if d.isOrbit then some d.key else none

/-- A file/library operation belongs to the document from which it was
explicitly initiated. External dialog answers cannot retarget it. -/
structure LibraryDraft where
  root : Option Value
  file : Option String
  deriving DecidableEq

/-- The editor's state: what the view reads of it (`Read`), and the rest,
which is set freely. -/
structure Model extends Read where
  /-- Libraries supplied with --lib persist across documents. -/
  sessionLib : Library := []
  sessionSources : List LibrarySource := []
  stale : Bool := true
  pickerReply : PickerHints.Reply := .waiting
  /-- What takes back each step that was made, latest first: its changes,
  in the order to make them. And what makes again each step taken back. -/
  undo : List (List Change) := []
  redo : List (List Change) := []
  /-- Whether the last write was typing in a line, which the next
  keystroke's write joins rather than adding an undo step. -/
  typingRun : Bool := false
  /-- Horizontal aim for consecutive vertical arrows. A short row may
  put the caret well before this position. -/
  columnGoal : Option Nat := none
  /-- While the pointer, pressed in a line of text, is still down: the
  place in the text it was pressed at, and which press of a row that was.
  Moving it selects, by words after a second press. -/
  drag : Option (Nat × Nat) := none
  /-- While the pointer is Command/Ctrl-dragged on a writable number: live 2D
  number scrubbing state. -/
  scrub : Option Scrub := none
  /-- Completed-segment queries of generated views, never authored writes.
  Missing entry means the final state. Bounded even in long-lived sessions. -/
  viewCursors : List (ViewKey × Nat) := []
  /-- Group paths are occurrence-local and invalidated on authored changes. -/
  viewGroupPaths : List (ViewKey × List Nat) := []
  reviewRevision : Nat := 0
  /-- Transient conservative invalidation while a portable profile or an
  ownership-changing transition is awaiting its current final pass. -/
  portableActive : Bool := false
  portableDirty : Bool := false
  /-- Ephemeral camera by graph-authored drawing identity, not document edits. -/
  viewCameras : List (ViewKey × OrbitAngles) := []
  /-- Last orbit request identifies a pure viewing gesture, not a graph write. -/
  viewOrbitChanged : Option ViewKey := none
  viewDrag : Option ViewDrag := none
  viewFocus : Option ViewKey := none
  viewPlaying : Option ViewKey := none
  viewNextTick : Nat := 0
  /-- Fresh cell ids, minted outside and used as new cells are made. -/
  ids : List CellId := []
  /-- The file the document is from, or was last saved to; none, for one
  that's new. -/
  file : Option String := none
  /-- Steps since opening or saving. Negative before that point, and none
  once a new edit has discarded the redo path to it. -/
  stepsFromSave : Option Int := some 0
  /-- Monotonic session identity for the exact document. Undo/Redo, any
  graph write and document/library replacement invalidate checked proof
  views. This value is not saved and does not affect layout. -/
  documentRevision : Nat := 0
  /-- A file to save to, and a file or bundled example to open. -/
  saveAsked : Option String := none
  /-- Explicit export has its own revision and never marks a graph saved. -/
  exportAsked : Option ExportRequest := none
  nativeExport : Bool := false
  openAsked : Option OpenRequest := none
  /-- A native-only trusted append capability supplied by the native host,
  never by a graph or browser session. -/
  nativeAppend : Bool := false
  nativeEquationSwap : Bool := false
  /-- Native capability to check an explicit trusted authoritative graph.
  The browser and ordinary headless models never install it. -/
  nativeCheck : Bool := false
  /-- Submitted by the trusted-check confirmation, consumed outside once.
  No check result or validity flag becomes document or edit history. -/
  checkAsked : Bool := false
  /-- The native host offers source import in every window, but grants no
  trust or workspace catalog until the user chooses and confirms a path.
  These are session capabilities, never document data. -/
  nativeSource : Bool := false
  /-- Native host can read explicitly chosen local GID files. This grants
  no compiler trust and is never stored in a document. -/
  nativeLibraries : Bool := false
  libraryDraft : Option LibraryDraft := none
  sourceBase : String := "."
  sourceFolder : Option String := none
  sourceModules : List String := []
  /-- A typed intent, submitted explicitly by the modal draft. The native
  host consumes it once and either commits one checked graph edit or
  returns a problem to the still-editable draft. -/
  appendAsked : Option LeanInsertion.TailNatDeclaration := none
  equationSwapAsked : Option LeanEquationEdit.Request := none
  equationInsertAsked : Option LeanEquationEdit.InsertRequest := none
  /-- What the window is asking, if anything. -/
  prompt : Option Prompt := none
  /-- Text waiting to go to the clipboard, and whether a paste was asked. -/
  copied : Option Clip := none
  pasteAsked : Bool := false
  /-- Whether the selection is to be scrolled into the window, once it's
  laid out. -/
  reveal : Bool := false
  /-- Whether the window is to show the document's top: it was just
  opened. -/
  toTop : Bool := false
  /-- The menu that's open, by its place in the bar, and the entry of it
  the pointer or the keys are on, counting its commands. -/
  menu : Option (Nat × Option Nat) := none
  /-- Whether quitting was asked. -/
  quitAsked : Bool := false
  /-- Split pane state: `some (otherPreset, rightActive)` when split side by
  side, where `preset` is always the active pane's preset and `otherPreset` is
  the inactive pane's preset. -/
  split : Option (Preset × Bool) := none
  otherFocus : Option Display.Focus := none
  trail : List Visit := []
  otherTrail : List Visit := []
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

def viewEntries (m : Model) := Display.viewEntries m.doc m.extraLib.val m.selection m.focus

def dirty (m : Model) : Bool := m.stepsFromSave != some 0

/-- How high a row of a card is, in pixels. -/
def lineHeight : Nat := 22
/-- The menu bar's height, at the window's top; the document is under it. -/
def bar : Nat := 38

def onRight (m : Model) : Bool := m.split.any (·.2)

def paneFolds (m : Model) : List (Path × Bool) :=
  if m.onRight then m.folds.right else m.folds.left

private def markedValue (v : Value) : Bool :=
  v.kind? == some Kinds.def_ && (v.field? Kinds.projectionProfile).isSome

private def markedRoot (doc : Document) : Bool :=
  doc.root.any markedValue || PortableOwnership.hasDescriptor doc || PortableOwnership.hasReferences doc

private def markedDocument (doc : Document) : Bool :=
  markedRoot doc || doc.cells.toList.any (fun (_,v) => markedValue v)

def sourceOnly (m : Model) : Bool :=
  m.file.any PortableOwnership.isPortablePath || PortableOwnership.hasDescriptor m.doc

private def markedLibrary (lib : Library) : Bool := lib.any (fun (_,v) => markedValue v)

/-- The ordinary no-profile path preserves its original shared answer object.
While ownership may have changed, hide all prior native results, even when
the source text or previously rendered record happened to compare equal.
Current tagged portable answers can arrive in an interim picture. -/
def currentLayouts (m : Model) : Shared (List ProjectionAnswer) :=
  if !m.portableActive && !m.portableDirty then m.layouts
  else ⟨m.layouts.val.filter fun a =>
    a.currentAt m.documentRevision m.reviewRevision && (!m.portableDirty || a.isPortable)⟩

def currentResults (m : Model) : List (Value × Outcome) :=
  if m.portableDirty then [] else m.results

def currentProjectionErrors (m : Model) : Shared (List (CellId × String)) :=
  if !m.portableActive && !m.portableDirty then m.projectionErrors
  else
    let native := if m.portableDirty then [] else m.projectionErrors.val
    let portable := m.currentLayouts.val.filterMap fun
      | .portableFailure kind reason _ _ => some (kind,reason)
      | _ => none
    ⟨native ++ portable⟩

/-- Called only when the existing supersession guard accepts a final pass.
Interim pictures cannot re-enable an invalidated answer. -/
def acceptPortable (m : Model) (active : Bool) : Model :=
  {m with portableActive := active, portableDirty := false}

def shown (m : Model) : Shown :=
  { doc := m.doc, library := m.library, selection := m.selection, folds := m.paneFolds, results := m.currentResults,
    layouts := m.currentLayouts.val, preset := m.preset, projectionErrors := m.currentProjectionErrors.val }

def captureLibrary (m : Model) : LibraryDraft := ⟨m.doc.root, m.file⟩

def currentLibraryDraft (m : Model) : Bool :=
  m.nativeLibraries && m.libraryDraft == some m.captureLibrary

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

/-- Does the actual active layout offer a read-only disclosure? Use
the same graph-first lookup and full record identity as the view. A
registered evaluation uses its result only when no projection has been
authored for that kind. -/
def projectedDisclosure (m : Model) (v : Value) : Bool :=
  let active : Option Node := do
    guard m.preset.projected
    let k ← v.kind?
    guard (!m.preset.hiddenKinds.contains k)
    let look := m.doc.lookup? m.library
    if (declaredProjection look k).isSome then
      let layouts := m.currentLayouts.val.filter fun
        | .computed _ record _ => record.kind? == some k && record == v
        | .layer kind _ _ => k == kind
        | .portable kind _ record _ _ _ => k == kind && record == v
        | .portableFailure .. => false
      Derived.projection look layouts k
    else if k == Kinds.evaluation then
      let expr ← v.field? Kinds.expression
      let (_, outcome) ← m.currentResults.find? (·.1 == expr)
      match outcome with
      | .layout result _ => Node.read result
      | _ => none
    else none
  active.any Node.hasDisclosure

/-- A section leaves its title and extra fields outside its folded body.
Read-only disclosures also leave the actual editable fields visible;
selecting their metadata should not reopen the disclosure. -/
def sectionAt (m : Model) (path : Path) : Bool :=
  let v := m.at? path
  (m.preset.projected && !m.preset.hiddenKinds.contains Kinds.section_ &&
    v.bind Value.kind? == some Kinds.section_ &&
    (declaredProjection (m.doc.lookup? m.library) Kinds.section_).isNone) || v.any m.projectedDisclosure

/-- The compact labels in the source reader reveal the ordinary line on
selection. This is a dependency on the field's path, not its caret or
range. Other ordinary line selections remain layout-independent. -/
private def sourceMetadataSelected (m : Model) (sel : Selection) : Bool :=
  m.preset.projected && !m.preset.hiddenKinds.contains LeanData.block &&
    (declaredProjection (m.doc.lookup? m.library) LeanData.block ==
      some (.cell LeanData.sourceProjection)) &&
    match Display.hintAt m.doc m.extraLib.val sel.path with
    | .name missing (some k) =>
      k == LeanData.block && (missing == "Outline label" ||
        (missing == "section" && !m.preset.hiddenKinds.contains Kinds.section_))
    | _ => false

/-- What of the state the parts are drawn with. -/
def seen (m : Model) : Display.Seen :=
  let selection := m.selection.bind fun sel =>
    if Display.drawnSelection sel then some sel
    else if m.sourceMetadataSelected sel then some { sel with editing := none }
    else none
  -- The label of a field being given a value, which its record doesn't hold yet.
  let named := match selection with
    | some sel =>
      if sel.stage == .pending then
        match sel.path.getLast? with
        | some (.key l) => ((m.doc.definition? l).map fun d => (l, d)).toList
        | _ => []
      else []
    | none => []
  { selection, folds := Display.visibleFolds m.paneFolds m.selection m.sectionAt, results := m.currentResults, layouts := m.currentLayouts, named,
    preset := m.preset, projectionErrors := m.currentProjectionErrors, extraLib := m.extraLib, focus := m.focus }

/-! ## Changes

What the view reads of a model (`Read`) is changed by a `Change`, which the
model notes; the rest is set freely. A model's edits are the changes it
noted, then the rest: so the state the window holds, which is those edits
applied, is the model the handler made (`Editor.emitted_all`). A model holds
the proof that what the view reads of it is what was read when it was taken
up with the changes noted made to it (`noted`), so one of those fields set
directly doesn't compile. -/

private def documentRevisionAfter (revision : Nat) : Change → Nat
  | .write .. | .document .. => revision + 1
  | _ => revision

/-- In the ordinary no-profile case only the definition at the affected
cell needs examination, not the entire document or library. Once active,
keep the conservative fence even across rapid mark/Undo/unmark.
Whole-document replacement and explicit library refresh are rare. -/
private def portableChange (m : Model) (c : Change) (after : Read) : Bool :=
  match c with
  | .write place _ =>
    let relevant := match place.steps.head? with
      | none => true
      | some (.key key) => key == Kinds.isa || key == Kinds.projectionProfile ||
          key == Kinds.portableLibraryRoot || key == Kinds.portableLibraries
      | _ => false
    m.portableActive || m.portableDirty || m.sourceOnly ||
      (relevant && (match place.start with
      | .cell id => (after.doc.definition? id).any markedValue
      | .root => markedRoot after.doc))
  | .document d lib _ =>
    m.portableActive || m.portableDirty || m.sourceOnly || markedDocument d || markedLibrary lib.val
  | .libraryView lib _ =>
    m.portableActive || m.portableDirty || m.sourceOnly || markedLibrary lib.val
  | _ => false

/-- A model with a change made to what the view reads, taken up anew: the
window's state, which an edit is made to. -/
def _root_.Progred.Change.apply (c : Change) (m : Model) : Model :=
  let after := c.read m.toRead
  let portable := portableChange m c after
  { m with
    toRead := after, log := [], base := after
    documentRevision := documentRevisionAfter m.documentRevision c,
    portableActive := m.portableActive || portable,
    portableDirty := m.portableDirty || portable, noted := rfl }

/-- The model changed, the change noted. Not for other files: what they
change is an aside (`change`) or a step (`enact`). -/
private def noting (m : Model) (c : Change) : Model :=
  let columnGoal := match c with
    | .select _ | .write .. | .document .. | .libraryView .. => none
    | _ => m.columnGoal
  let changed := match c with
    | .write .. | .document .. | .libraryView .. => true
    | _ => false
  let lostGroup := changed && !m.viewGroupPaths.isEmpty
  let after := c.read m.toRead
  let portable := portableChange m c after
  { m with
    viewGroupPaths := if changed then [] else m.viewGroupPaths,
    reviewRevision := if changed then m.reviewRevision+1 else m.reviewRevision,
    portableActive := m.portableActive || portable,
    portableDirty := m.portableDirty || portable,
    viewFocus := if lostGroup then none else m.viewFocus,
    viewDrag := if lostGroup then none else m.viewDrag,
    viewPlaying := if lostGroup then none else m.viewPlaying,
    toRead := after, log := c :: m.log, columnGoal,
    documentRevision := documentRevisionAfter m.documentRevision c,
    pickerReply := PickerHints.advance m.selection m.pickerReply c, noted := by rw [List.foldr_cons, ← m.noted] }

/-- Whether a change is to the document. Those are made as steps, which
can be taken back; the rest, the selection, the folds and what Lean gave,
are made outright. -/
def _root_.Progred.Change.ofDocument : Change → Bool
  | .select _ | .folds _ | .results _ | .layouts _ | .preset _ | .focus _ | .projectionErrors _ | .libraryView .. => false
  | _ => true

/-- The model with a change that isn't to the document, the change noted.
A change to the document doesn't go here: it wouldn't be a step, and no
step back would know of it. -/
def change (m : Model) (c : Change) (_aside : c.ofDocument = false := by rfl) : Model := m.noting c

/-- A change noted leaves where the model was taken up from. -/
theorem change_base (m : Model) (c : Change) (aside : c.ofDocument = false) : (m.change c aside).base = m.base := rfl

/-- An edit of the model: a change to what the page's layout reads, or
the rest of it. What's drawn over the page, the card of offers, the menu
bar and a prompt, is drawn from the model whole at each event, so it
reads the rest too. -/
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

/-- What a handler asks to be written: a value set at a path from the
root, the value at a path taken away, or a cell's definition. It differs
from a change in how it says where. A path is read against the document,
through the cells it follows, and may lead nowhere; a change says the
place outright (`Location`), so it means the same whatever has been
written since, and is what's kept to take a step back. -/
inductive Write where
  | set (path : Path) (value : Value)
  | delete (path : Path)
  | define (c : CellId) (definition : Value)

namespace Write

/-- The place a path leads to in a document, with what's to be written
there. None where the path leads nowhere, or a write there wouldn't
land. -/
def along (d : Document) (path : Path) (w : Option Value) : Option (Location × Option Value) :=
  (d.location? path).bind fun l => if d.lands l then some (l, w) else none

/-- **Where a write lands in a document, and what's written there.** None
is the write refused, and this is the one place a write is: what it gives
is a change, which is made whatever the document. -/
def place? (d : Document) : Write → Option (Location × Option Value)
  | .set path v => along d path (some v)
  | .delete path => along d path none
  | .define c v => some (⟨.cell c, []⟩, some v)

/-- Where each of a run of writes lands, each in the document the ones
before it leave. None if any is refused: a step is all its writes or
none of them. -/
def places? (d : Document) : List Write → Option (List (Location × Option Value))
  | [] => some []
  | w :: rest =>
    match w.place? d with
    | some (l, v) => (places? (d.written l v) rest).map ((l, v) :: ·)
    | none => none

/-- What a write asks of a document, said plainly: the value set along
the path, or taken away, or the cell defined. -/
def made (d : Document) : Write → Option Document
  | .set path v => d.set path v
  | .delete path => d.delete path
  | .define c v => some { d with cells := d.cells.insert c v }

/-- And a run of them, one after another. -/
def madeAll (d : Document) : List Write → Option Document
  | [] => some d
  | w :: rest => (w.made d).bind (madeAll · rest)

end Write

/-- The change that takes a change back, from the model it's about to be
made to. A write at a location is taken back by a write there of what was
there. Nothing is looked at afterwards to see that it gives the document
back: `back_ok` says it does. -/
def back (m : Model) (c : Change) : Change :=
  match c with
  | .write l _ => .write l (m.doc.valueAt l)
  | .document .. => .document m.doc m.extraLib m.documentSources
  | .libraryView .. => .libraryView m.extraLib m.documentSources
  | .select _ => .select m.selection
  | .folds _ => .folds m.folds
  | .results _ => .results m.results
  | .layouts _ => .layouts m.layouts
  | .preset _ => .preset m.preset
  | .focus _ => .focus m.focus
  | .projectionErrors _ => .projectionErrors m.projectionErrors

/-- Changes made one after another, with what takes them back, the latest
first. -/
private def changing (m : Model) (changes : List Change) : Model × List Change :=
  changes.foldl (fun (made : Model × List Change) c => (made.1.noting c, made.1.back c :: made.2)) (m, [])

/-- Whether a change `h`, made after `changes`, leaves nothing of them: it
does where both are a write at the one location. Nothing is looked at:
`covers_sameDoc` says it's so, and of anything else it isn't taken to be
so. -/
def covers (changes : List Change) (h : Change) : Bool :=
  match changes, h with
  | [.write a _], .write b _ => a == b
  | _, _ => false

/-- A selection at rest, as a step taken back or made again leaves it:
nothing being typed. A place open for a value stays open, since there may
be no value there to rest on; anything else is the value at its path. -/
def _root_.Progred.Selection.rested (sel : Selection) : Selection :=
  if sel.newLabel.isSome then { path := sel.path.dropLast }
  else if sel.stage == .pending then { sel with editing := none } else { path := sel.path }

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
  let (undo, stepsFromSave) :=
    match typing && m.typingRun, m.undo with
    | true, step :: rest =>
      ((if step.head?.any (covers changes) then step else made.2 ++ step) :: rest,
       m.stepsFromSave.filter (· > 0))
    | _, steps =>
      ((made.2 ++ [.select (m.selection.map (·.rested)), .folds m.folds]) :: steps,
       (m.stepsFromSave.filter (· ≥ 0)).map (· + 1))
  { made.1 with redo := [], stale := true, stepsFromSave, typingRun := typing, undo }

/-- A genuine authored write always moves past a checked document
revision. Undo restores values, not a stale proof-state capability. -/
theorem write_advancesDocumentRevision (m : Model) (place : Location) (v : Option Value) :
    (m.enact [.write place v]).documentRevision = m.documentRevision + 1 := rfl

/-- The model with writes made, as a step: each lands in the document
the ones before it leave (`Write.places?`). None, and nothing made, if
any of them is refused. -/
def write (m : Model) (writes : List Write) (typing : Bool := false) : Option Model :=
  (Write.places? m.doc writes).map fun places => m.enact (places.map fun (l, v) => .write l v) typing

/-- Attaching a saved library changes the graph's path field and its
readonly library snapshot in one history step. The selection/folds are
ordinary history just as for a write. -/
def attachedLibraries (m : Model) (d : Document) (libraries : Library) (sources : List LibrarySource) : Model :=
  m.enact [.document d ⟨Library.merge m.sessionLib libraries⟩ sources]

/-- Explicit reload changes only external read-only data. It is not a
graph edit and cannot change the saved/undo/redo state. -/
def reloadedLibraries (m : Model) (libraries : Library) (sources : List LibrarySource) : Model :=
  { m.change (.libraryView ⟨Library.merge m.sessionLib libraries⟩ sources) with
    stale := true, typingRun := false }

theorem reload_keeps_graph (m : Model) (libraries : Library) (sources : List LibrarySource) :
    let next := m.reloadedLibraries libraries sources
    next.doc = m.doc ∧ next.undo = m.undo ∧ next.redo = m.redo ∧ next.dirty = m.dirty ∧
      next.selection = m.selection ∧ next.folds = m.folds ∧ next.file = m.file := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A step taken back, or made again: its changes made, and the step that
does the opposite, which rests the selection where it was. -/
private def stepped (m : Model) (step : List Change) : Model × List Change :=
  let made := m.changing step
  ({ made.1 with stale := true, typingRun := false }, made.2.map Change.rested)

/-- What a model's edit does to its definitions. -/
def Edit.cells? : Edit → List CellsEdit
  | .change (.write ⟨.cell c, []⟩ v) => [.set c v]
  | .change (.write ⟨.cell c, s :: more⟩ w) => [.within c (s :: more) w]
  | .change (.document d _ _) => [.all d.cells]
  | _ => []

def undone (m : Model) : Model :=
  match m.undo with
  | step :: rest =>
    let made := m.stepped step
    { made.1 with
      undo := rest, redo := made.2 :: m.redo,
      stepsFromSave := m.stepsFromSave.map (· - 1) }
  | [] => m

def redone (m : Model) : Model :=
  match m.redo with
  | step :: rest =>
    let made := m.stepped step
    { made.1 with
      redo := rest, undo := made.2 :: m.undo,
      stepsFromSave := m.stepsFromSave.map (· + 1) }
  | [] => m

theorem attached_undo_snapshot (m : Model) (d : Document) (libraries : Library) (sources : List LibrarySource) :
    let undone := (m.attachedLibraries d libraries sources).undone
    undone.doc = m.doc ∧ undone.extraLib = m.extraLib ∧ undone.documentSources = m.documentSources ∧
      undone.undo = m.undo ∧ undone.folds = m.folds := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Completed segment count, defaulting to the final state. It is clamped
against the current authored paths, not restored through document undo. -/
def viewCursor (m : Model) (key : ViewKey) (total : Nat) : Nat :=
  min total ((m.viewCursors.lookup key).getD total)

def seekView (m : Model) (key : ViewKey) (total completed : Nat) : Model :=
  let completed := min total completed
  let old := m.viewCursor key total
  let rest := m.viewCursors.filter (fun e => e.1 != key)
  { m with
    viewCursors := if completed == total then rest else ((key,completed)::rest).take 16
    stale := m.stale || old != completed }

theorem seekView_doc (m : Model) (key : ViewKey) (total completed : Nat) :
    (m.seekView key total completed).doc = m.doc ∧
    (m.seekView key total completed).undo = m.undo ∧
    (m.seekView key total completed).redo = m.redo ∧
    (m.seekView key total completed).stepsFromSave = m.stepsFromSave := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def viewGroupPath (m : Model) (key : ViewKey) : List Nat :=
  (m.viewGroupPaths.lookup key).getD []

def validReviewRange (m : Model) (total first last revision : Nat) : Bool :=
  revision == m.reviewRevision && first < last && last ≤ total

def seekRange (m : Model) (key : ViewKey) (total first last revision completed : Nat) : Model :=
  if m.validReviewRange total first last revision then m.seekView key total (max first (min last completed)) else m

def focusReviewGroup (m : Model) (key : ViewKey) (path : List Nat)
    (total first last revision : Nat) : Model :=
  if !m.validReviewRange total first last revision then m else
  let old := m.viewCursor key total
  let m := m.seekView key total (if first ≤ old && old ≤ last then old else first)
  let rest := m.viewGroupPaths.filter (fun e => e.1 != key)
  {m with
    viewGroupPaths := if path.isEmpty then rest else ((key,path)::rest).take 16,
    viewFocus := some key, viewDrag := none, viewPlaying := none, stale := true}

theorem focusReviewGroup_doc (m : Model) (key : ViewKey) (path : List Nat)
    (total first last revision : Nat) :
    (m.focusReviewGroup key path total first last revision).doc = m.doc ∧
    (m.focusReviewGroup key path total first last revision).undo = m.undo ∧
    (m.focusReviewGroup key path total first last revision).redo = m.redo ∧
    (m.focusReviewGroup key path total first last revision).stepsFromSave = m.stepsFromSave := by
  unfold focusReviewGroup
  split <;> exact ⟨rfl,rfl,rfl,rfl⟩

def seekDrag (m : Model) (d : ViewDrag) (x : Float) : Model :=
  match d with
  | .orbit .. => m
  | .seek key total left width =>
    let fraction := if width > 0 then max 0 (min 1 ((x-left)/width)) else 0
    m.seekView key total ((fraction*total.toFloat+0.5).toUInt64.toNat)
  | .seekRange key total first last revision left width =>
    let fraction := if width > 0 then max 0 (min 1 ((x-left)/width)) else 0
    m.seekRange key total first last revision (first+(fraction*(last-first).toFloat+0.5).toUInt64.toNat)

def viewCamera (m : Model) (key : ViewKey) : OrbitAngles :=
  (m.viewCameras.lookup key).getD .home

def orbitView (m : Model) (key : ViewKey) (angles : OrbitAngles) : Model :=
  let old := m.viewCamera key
  let rest := m.viewCameras.filter (fun e => e.1 != key)
  if old == angles then m else
    {m with
      viewCameras := if angles.defaultView then rest else ((key,angles)::rest).take 16
      stale := true
      viewOrbitChanged := some key}

/-- Orbiting changes only view state, never the graph or edit history. -/
theorem orbitView_doc (m : Model) (key : ViewKey) (angles : OrbitAngles) :
    (m.orbitView key angles).doc = m.doc ∧
    (m.orbitView key angles).undo = m.undo ∧
    (m.orbitView key angles).redo = m.redo ∧
    (m.orbitView key angles).stepsFromSave = m.stepsFromSave := by
  by_cases h : (m.viewCamera key == angles) = true <;> simp [orbitView,h]

def moveViewDrag (m : Model) (d : ViewDrag) (x y : Float) : Model :=
  match d with
  | .seek .. | .seekRange .. => m.seekDrag d x
  | .orbit key orbit width =>
    let factor := if width > 0 then 360/width else 1
    m.orbitView key (orbit.initial.dragged ((x-orbit.startX)*factor) ((y-orbit.startY)*factor))

def toggleView (m : Model) (key : ViewKey) (total : Nat) : Model :=
  if m.viewPlaying == some key then {m with viewPlaying := none, stale := true}
  else
    let m := if m.viewCursor key total == total then m.seekView key total 0 else m
    {m with viewPlaying := some key, viewNextTick := 0, stale := true}

def toggleRange (m : Model) (key : ViewKey) (total first last revision : Nat) : Model :=
  if !m.validReviewRange total first last revision then m else
  if m.viewPlaying == some key then {m with viewPlaying := none, stale := true}
  else
    let old := m.viewCursor key total
    let m := if old < first || old ≥ last then m.seekView key total first else m
    {m with viewPlaying := some key, viewNextTick := 0, stale := true}

/-- The model with another document in place of its own: a new one, or one
read from a file. Nothing is selected or folded, and the window is asked
to show its top. This isn't a step, and there are none to take back after
it: the steps there were are of the document that's gone. -/
def opened (m : Model) (doc : Document) (file : Option String) (libraries : Library := [])
    (sources : List LibrarySource := []) : Model :=
  let made := [Change.document doc ⟨Library.merge m.sessionLib libraries⟩ sources, .select none,
    .folds {}, .focus none, .preset .all, .results [], .layouts ⟨[]⟩, .projectionErrors ⟨[]⟩].foldl noting m
  { made with
    otherFocus := none, trail := [], otherTrail := [], undo := [], redo := [], libraryDraft := none,
    typingRun := false, stale := true, stepsFromSave := some 0, file, toTop := true, exportAsked := none, appendAsked := none, equationSwapAsked := none, equationInsertAsked := none, checkAsked := false, viewCursors := [], viewGroupPaths := [], viewCameras := [], viewOrbitChanged := none, viewDrag := none, viewFocus := none, viewPlaying := none, viewNextTick := 0 }

/-- A document opened is the model's document, with nothing selected and no
steps to take back or make again. -/
theorem opened_doc (m : Model) (doc : Document) (file : Option String) :
    (m.opened doc file).doc = doc ∧ (m.opened doc file).selection = none ∧
      (m.opened doc file).undo = [] ∧ (m.opened doc file).redo = [] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **Taking a change back gives the root, the selection and the folds as
they were.** By what the change and the one that takes it back are, with
nothing compared: a write at a location is taken back by writing there
what was there (`Document.written_back`). -/
theorem back_ok (m : Model) (c : Change) :
    ((m.back c).apply (c.apply m)).doc.root = m.doc.root ∧
      ((m.back c).apply (c.apply m)).selection = m.selection ∧
      ((m.back c).apply (c.apply m)).folds = m.folds := by
  cases c with
  | write l w =>
    refine ⟨?_, rfl, rfl⟩
    show ((m.doc.written l w).written l (m.doc.valueAt l)).root = m.doc.root
    rw [Document.written_back]
  | document d _ _ | libraryView _ _ => exact ⟨rfl, rfl, rfl⟩
  | select sel => exact ⟨rfl, rfl, rfl⟩
  | folds fs => exact ⟨rfl, rfl, rfl⟩
  | results rs => exact ⟨rfl, rfl, rfl⟩
  | layouts ls => exact ⟨rfl, rfl, rfl⟩
  | preset _ | focus _ => exact ⟨rfl, rfl, rfl⟩
  | projectionErrors _ => exact ⟨rfl, rfl, rfl⟩

/-- Source attribution and the exact library cells travel together in
both graph and view snapshots. -/
theorem back_libraries (m : Model) (c : Change) :
    ((m.back c).apply (c.apply m)).extraLib = m.extraLib ∧
      ((m.back c).apply (c.apply m)).documentSources = m.documentSources := by
  cases c <;> exact ⟨rfl,rfl⟩

/-- And every cell's definition as it was. -/
theorem back_cells (m : Model) (c : Change) (x : CellId) :
    ((m.back c).apply (c.apply m)).doc.cells[x]? = m.doc.cells[x]? := by
  cases c with
  | write l w =>
    show ((m.doc.written l w).written l (m.doc.valueAt l)).cells[x]? = m.doc.cells[x]?
    rw [Document.written_back]
  | document d _ _ | libraryView _ _ => rfl
  | select sel => rfl
  | folds fs => rfl
  | results rs => rfl
  | layouts ls => rfl
  | preset _ | focus _ => rfl
  | projectionErrors _ => rfl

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

/-- The same document, as an equality: a table of definitions is the
definitions it has. -/
theorem sameDoc.doc {a b : Model} (h : a.sameDoc b) : a.doc = b.doc := by
  obtain ⟨root, cells, _⟩ := h
  have table : a.doc.cells = b.doc.cells := Std.ExtTreeMap.ext_getElem? cells
  cases ha : a.doc
  cases hb : b.doc
  simp_all

/-- A change made to models with the same document gives the same
document. -/
theorem apply_sameDoc (c : Change) {a b : Model} (h : a.sameDoc b) : (c.apply a).sameDoc (c.apply b) := by
  obtain ⟨root, cells, folds⟩ := h
  cases c with
  | write l w =>
    have same : a.doc = b.doc := sameDoc.doc ⟨root, cells, folds⟩
    have made : (Change.apply (.write l w) a).doc = (Change.apply (.write l w) b).doc := by
      show a.doc.written l w = b.doc.written l w
      rw [same]
    exact ⟨congrArg (·.root) made, fun x => congrArg (·.cells[x]?) made, folds⟩
  | document d _ _ => exact ⟨rfl, fun _ => rfl, folds⟩
  | libraryView _ _ => exact ⟨root, cells, folds⟩
  | select sel => exact ⟨root, cells, folds⟩
  | folds fs => exact ⟨root, cells, rfl⟩
  | results rs => exact ⟨root, cells, folds⟩
  | layouts ls => exact ⟨root, cells, folds⟩
  | preset _ | focus _ => exact ⟨root, cells, folds⟩
  | projectionErrors _ => exact ⟨root, cells, folds⟩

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
    m.undone = { (m.stepped step).1 with
      undo := rest, redo := (m.stepped step).2 :: m.redo,
      stepsFromSave := m.stepsFromSave.map (· - 1) } := by
  unfold undone
  rw [h]

theorem redone_step (m : Model) (step : List Change) (rest : List (List Change)) (h : m.redo = step :: rest) :
    m.redone = { (m.stepped step).1 with
      redo := rest, undo := (m.stepped step).2 :: m.undo,
      stepsFromSave := m.stepsFromSave.map (· + 1) } := by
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

/-- **Where a change covers the changes made before it, making it gives
the document it would have given without them.** By which place each is
of, with nothing compared: a write made twice at a location is the second
write (`Document.written_written`). -/
theorem covers_sameDoc (m : Model) (changes : List Change) (h : Change) (c : covers changes h = true) :
    ((m.changing changes).1.noting h).sameDoc (m.noting h) := by
  unfold covers at c
  split at c
  · next a x b y =>
    have same : a = b := by simpa using c
    subst same
    have made : (((m.changing [.write a x]).1.noting (.write a y)).doc : Document) = (m.noting (.write a y)).doc :=
      Document.written_written m.doc a x y
    exact ⟨congrArg (·.root) made, fun k => congrArg (·.cells[k]?) made, rfl⟩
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

/-- **Where a write lands is where it's asked**: the document written at
the place a write comes to is the document with the value set along the
path, or taken away, or the cell defined; and the write is refused
exactly where that leads nowhere. -/
theorem Write.place_made (d : Document) (w : Write) :
    (w.place? d).map (fun place => d.written place.1 place.2) = w.made d := by
  cases w with
  | set path v =>
    simp only [Write.place?, Write.along, Write.made, Document.set]
    cases d.location? path with
    | none => rfl
    | some l =>
      simp only [Option.bind_some, Document.setAt_eq]
      split <;> rfl
  | delete path =>
    simp only [Write.place?, Write.along, Write.made, Document.delete]
    cases d.location? path with
    | none => rfl
    | some l =>
      simp only [Option.bind_some, Document.deleteAt_eq]
      split <;> rfl
  | define c v => rfl

/-- The document after changes that are writes at locations is the
document written at each in turn. -/
theorem enact_doc (places : List (Location × Option Value)) (typing : Bool) : ∀ m : Model,
    (m.enact (places.map fun (l, v) => .write l v) typing).doc =
      places.foldl (fun d place => d.written place.1 place.2) m.doc := by
  intro m
  show ((m.changing (places.map fun (l, v) => .write l v)).1).doc = _
  rw [changing_model]
  induction places generalizing m with
  | nil => rfl
  | cons place rest ih => exact ih (m.noting (.write place.1 place.2))

/-- **The document after a step of writes is the writes made, one after
another**; and the step is refused exactly where one of them leads
nowhere. So what a handler asks to be written is what's written, all of
it and nothing else. -/
theorem write_doc (m : Model) (writes : List Write) (typing : Bool) :
    (m.write writes typing).map (·.doc) = Write.madeAll m.doc writes := by
  have places : ∀ (writes : List Write) (d : Document),
      (Write.places? d writes).map (·.foldl (fun d place => d.written place.1 place.2) d) =
        Write.madeAll d writes := by
    intro writes
    induction writes with
    | nil => intro d; rfl
    | cons w rest ih =>
      intro d
      have one := Write.place_made d w
      simp only [Write.places?, Write.madeAll]
      cases hp : w.place? d with
      | none =>
        rw [hp] at one
        rw [← one]
        rfl
      | some place =>
        obtain ⟨l, v⟩ := place
        rw [hp] at one
        rw [← one]
        simp only [Option.map_some, Option.bind_some, ← ih (d.written l v), Option.map_map]
        rfl
  rw [← places writes m.doc]
  simp only [write, Option.map_map]
  congr 1
  funext ps
  exact enact_doc ps typing m

/-- **So writes made, and the step taken back, give the document as it
was.** -/
theorem write_undone (m made : Model) (writes : List Write) (typing : Bool)
    (own : (typing && m.typingRun) = false) (h : m.write writes typing = some made) :
    made.undone.sameDoc m ∧ made.undone.selection = m.selection.map (·.rested) ∧ made.undone.undo = m.undo := by
  simp only [write, Option.map_eq_some_iff] at h
  obtain ⟨places, _, rfl⟩ := h
  exact enact_undone m _ typing own

/-- A step taken back, and made again, gives the document and the folds
as they were before it was taken back. -/
theorem undone_redone (m : Model) (step : List Change) (rest : List (List Change)) (h : m.undo = step :: rest) :
    m.undone.redone.sameDoc m := by
  rw [undone_step m step rest h]
  rw [redone_step _ ((m.stepped step).2) m.redo rfl]
  show (({ (m.stepped step).1 with
      undo := rest, redo := (m.stepped step).2 :: m.redo,
      stepsFromSave := m.stepsFromSave.map (· - 1) } : Model).changing
    ((m.changing step).2.map Change.rested)).1.sameDoc m
  have taken : (m.changing step).1.sameDoc
      ({ (m.stepped step).1 with
      undo := rest, redo := (m.stepped step).2 :: m.redo,
      stepsFromSave := m.stepsFromSave.map (· - 1) } : Model) :=
    ⟨rfl, fun _ => rfl, rfl⟩
  exact (changing_sameDoc (m.changing step).2 taken).symm.trans (changing_back step m)

/-- And a step made again, and taken back, as they were before it was
made again. -/
theorem redone_undone (m : Model) (step : List Change) (rest : List (List Change)) (h : m.redo = step :: rest) :
    m.redone.undone.sameDoc m := by
  rw [redone_step m step rest h]
  rw [undone_step _ ((m.stepped step).2) m.undo rfl]
  show (({ (m.stepped step).1 with
      redo := rest, undo := (m.stepped step).2 :: m.undo,
      stepsFromSave := m.stepsFromSave.map (· + 1) } : Model).changing
    ((m.changing step).2.map Change.rested)).1.sameDoc m
  have made : (m.changing step).1.sameDoc
      ({ (m.stepped step).1 with
      redo := rest, undo := (m.stepped step).2 :: m.undo,
      stepsFromSave := m.stepsFromSave.map (· + 1) } : Model) :=
    ⟨rfl, fun _ => rfl, rfl⟩
  exact (changing_sameDoc (m.changing step).2 made).symm.trans (changing_back step m)

theorem changing_base (cs : List Change) (m : Model) : (m.changing cs).1.base = m.base := by
  rw [changing_model]
  induction cs generalizing m with
  | nil => rfl
  | cons c rest ih => exact ih (m.noting c)

theorem changing_doc_eq (cs : List Change) : ∀ {a b : Model}, a.doc = b.doc →
    (a.changing cs).1.doc = (b.changing cs).1.doc := by
  intro a b h
  rw [changing_model, changing_model]
  induction cs generalizing a b with
  | nil => exact h
  | cons c rest ih =>
    apply ih
    cases c with
    | write l v => show a.doc.written l v = b.doc.written l v; rw [h]
    | document d _ _ => rfl
    | select _ | folds _ | results _ | layouts _ | preset _ | focus _ | projectionErrors _ | libraryView _ _ => exact h

theorem changing_menu (cs : List Change) (m : Model) : (m.changing cs).1.menu = m.menu := by
  rw [changing_model]
  induction cs generalizing m with
  | nil => rfl
  | cons c rest ih => exact ih (m.noting c)

theorem changing_prompt (cs : List Change) (m : Model) : (m.changing cs).1.prompt = m.prompt := by
  rw [changing_model]
  induction cs generalizing m with
  | nil => rfl
  | cons c rest ih => exact ih (m.noting c)

theorem changing_quitAsked (cs : List Change) (m : Model) : (m.changing cs).1.quitAsked = m.quitAsked := by
  rw [changing_model]
  induction cs generalizing m with
  | nil => rfl
  | cons c rest ih => exact ih (m.noting c)

theorem changing_undo (cs : List Change) (m : Model) : (m.changing cs).1.undo = m.undo := by
  rw [changing_model]
  induction cs generalizing m with
  | nil => rfl
  | cons c rest ih => exact ih (m.noting c)

theorem changing_redo (cs : List Change) (m : Model) : (m.changing cs).1.redo = m.redo := by
  rw [changing_model]
  induction cs generalizing m with
  | nil => rfl
  | cons c rest ih => exact ih (m.noting c)

/-- Writes leave the loaded libraries alone. Only opening a document replaces them. -/
theorem changing_library (places : List (Location × Option Value)) (m : Model) :
    (m.changing (places.map fun (l, v) => .write l v)).1.library = m.library := by
  rw [changing_model]
  induction places generalizing m with
  | nil => rfl
  | cons entry rest ih => exact ih (m.noting (.write entry.1 entry.2))

theorem changing_copied (cs : List Change) (m : Model) : (m.changing cs).1.copied = m.copied := by
  rw [changing_model]
  induction cs generalizing m with
  | nil => rfl
  | cons c rest ih => exact ih (m.noting c)

theorem enact_copied (m : Model) (cs : List Change) (typing : Bool) : (m.enact cs typing).copied = m.copied :=
  changing_copied cs m

theorem enact_base (m : Model) (cs : List Change) (typing : Bool) : (m.enact cs typing).base = m.base :=
  changing_base cs m

theorem enact_menu (m : Model) (cs : List Change) (typing : Bool) : (m.enact cs typing).menu = m.menu :=
  changing_menu cs m

theorem enact_prompt (m : Model) (cs : List Change) (typing : Bool) : (m.enact cs typing).prompt = m.prompt :=
  changing_prompt cs m

theorem enact_quitAsked (m : Model) (cs : List Change) (typing : Bool) :
    (m.enact cs typing).quitAsked = m.quitAsked :=
  changing_quitAsked cs m

theorem enact_redo (m : Model) (cs : List Change) (typing : Bool) : (m.enact cs typing).redo = [] := rfl

theorem enact_typingRun (m : Model) (cs : List Change) (typing : Bool) :
    (m.enact cs typing).typingRun = typing := rfl

theorem enact_undo_len_step (m : Model) (cs : List Change) (typing : Bool)
    (own : (typing && m.typingRun) = false ∨ m.undo = []) :
    (m.enact cs typing).undo.length = m.undo.length + 1 := by
  rcases own with h | h
  · simp only [enact, h, List.length_cons]
  · simp only [enact, h]
    cases (typing && m.typingRun) <;> rfl

theorem enact_undo_ne_nil (m : Model) (cs : List Change) (typing : Bool) :
    (m.enact cs typing).undo ≠ [] := by
  simp only [enact]
  cases (typing && m.typingRun) <;> cases m.undo <;> simp

theorem enact_undo_len_joined (m : Model) (cs : List Change) (step : List Change) (rest : List (List Change))
    (hrun : m.typingRun = true) (hu : m.undo = step :: rest) :
    (m.enact cs true).undo.length = m.undo.length := by
  simp only [enact, hrun, hu, Bool.and_self]
  split <;> simp

theorem write_base (m made : Model) (ws : List Write) (typing : Bool) (h : m.write ws typing = some made) :
    made.base = m.base := by
  simp only [write, Option.map_eq_some_iff] at h
  obtain ⟨_, _, rfl⟩ := h
  exact enact_base m _ typing

theorem undone_base (m : Model) : m.undone.base = m.base := by
  unfold undone
  cases m.undo with
  | nil => rfl
  | cons step rest => exact changing_base step m

theorem undone_menu (m : Model) : m.undone.menu = m.menu := by
  unfold undone
  cases m.undo with
  | nil => rfl
  | cons step rest => exact changing_menu step m

theorem undone_prompt (m : Model) : m.undone.prompt = m.prompt := by
  unfold undone
  cases m.undo with
  | nil => rfl
  | cons step rest => exact changing_prompt step m

theorem undone_quitAsked (m : Model) : m.undone.quitAsked = m.quitAsked := by
  unfold undone
  cases m.undo with
  | nil => rfl
  | cons step rest => exact changing_quitAsked step m

theorem undone_typingRun (m : Model) (hne : m.undo ≠ []) : m.undone.typingRun = false := by
  cases hu : m.undo with
  | nil => exact absurd hu hne
  | cons step rest => rw [undone_step m step rest hu]; rfl

theorem redone_base (m : Model) : m.redone.base = m.base := by
  unfold redone
  cases m.redo with
  | nil => rfl
  | cons step rest => exact changing_base step m

theorem redone_menu (m : Model) : m.redone.menu = m.menu := by
  unfold redone
  cases m.redo with
  | nil => rfl
  | cons step rest => exact changing_menu step m

theorem redone_prompt (m : Model) : m.redone.prompt = m.prompt := by
  unfold redone
  cases m.redo with
  | nil => rfl
  | cons step rest => exact changing_prompt step m

theorem redone_quitAsked (m : Model) : m.redone.quitAsked = m.quitAsked := by
  unfold redone
  cases m.redo with
  | nil => rfl
  | cons step rest => exact changing_quitAsked step m

theorem redone_typingRun (m : Model) (hne : m.redo ≠ []) : m.redone.typingRun = false := by
  cases hr : m.redo with
  | nil => exact absurd hr hne
  | cons step rest => rw [redone_step m step rest hr]; rfl

theorem opened_base (m : Model) (doc : Document) (file : Option String) : (m.opened doc file).base = m.base := rfl

theorem undone_sameDoc {a b : Model} (h : a.sameDoc b) (hu : a.undo = b.undo) :
    a.undone.sameDoc b.undone := by
  cases hs : a.undo with
  | nil =>
    have hb : b.undo = [] := hu.symm.trans hs
    simp only [undone, hs, hb]
    exact h
  | cons step rest =>
    have hb : b.undo = step :: rest := hu.symm.trans hs
    rw [undone_step a step rest hs, undone_step b step rest hb]
    exact changing_sameDoc' step h

theorem redone_sameDoc {a b : Model} (h : a.sameDoc b) (hr : a.redo = b.redo) :
    a.redone.sameDoc b.redone := by
  cases hs : a.redo with
  | nil =>
    have hb : b.redo = [] := hr.symm.trans hs
    simp only [redone, hs, hb]
    exact h
  | cons step rest =>
    have hb : b.redo = step :: rest := hr.symm.trans hs
    rw [redone_step a step rest hs, redone_step b step rest hb]
    exact changing_sameDoc' step h

/-- Generalized `enact_undone`: also holds when `m.undo = []` (even if `typing`
and `m.typingRun` are both true), and when only `doc` and `undo` match (so
subsequent `folding` / `selecting` after `write` still undoes cleanly to `m`). -/
theorem enact_undone_of_doc (m a : Model) (changes : List Change) (typing : Bool)
    (own : (typing && m.typingRun) = false ∨ m.undo = [])
    (hdoc : a.doc = (m.enact changes typing).doc)
    (hundo : a.undo = (m.enact changes typing).undo) :
    a.undone.sameDoc m := by
  have hstep : (m.enact changes typing).undo =
      ((m.changing changes).2 ++ [.select (m.selection.map (·.rested)), .folds m.folds]) :: m.undo := by
    rcases own with h | h
    · simp only [enact, h]
    · simp only [enact, h]
      cases (typing && m.typingRun) <;> rfl
  rw [undone_step a _ m.undo (hundo.trans hstep)]
  show (a.changing ((m.changing changes).2 ++ [.select (m.selection.map (·.rested)), .folds m.folds])).1.sameDoc m
  rw [changing_append]
  have h1 : (a.changing (m.changing changes).2).1.doc = ((m.changing changes).1.changing (m.changing changes).2).1.doc :=
    changing_doc_eq (m.changing changes).2 hdoc
  have h2 := changing_back changes m
  exact ⟨(congrArg (·.root) h1).trans h2.1, fun k => (congrArg (·.cells[k]?) h1).trans (h2.2.1 k), rfl⟩

/-! ## The documents in the history -/

/-- Read a stack as the documents its steps give, nearest first. This is
a specification. The editor only keeps the steps. -/
def documents (doc : Document) : List (List Change) → List Document
  | [] => []
  | step :: rest =>
    let previous := (({ doc } : Model).changing step).1.doc
    previous :: documents previous rest

/-- The documents reachable by successive undos, nearest first. -/
def past (m : Model) : List Document := documents m.doc m.undo

/-- The documents reachable by successive redos, nearest first. -/
def future (m : Model) : List Document := documents m.doc m.redo

/-- An undo visits the first document of the past and leaves the rest. -/
theorem past_undo (m : Model) (h : m.undo ≠ []) :
    m.past = m.undone.doc :: m.undone.past := by
  obtain ⟨step, rest, hs⟩ := List.exists_cons_of_ne_nil h
  have hd : (({ doc := m.doc } : Model).changing step).1.doc = m.undone.doc := by
    rw [undone_step _ _ _ hs]
    exact changing_doc_eq step (a := { doc := m.doc }) (b := m) rfl
  unfold past
  rw [hs, documents, hd, undone_step _ _ _ hs]

/-- A redo visits the first document of the future and leaves the rest. -/
theorem future_redo (m : Model) (h : m.redo ≠ []) :
    m.future = m.redone.doc :: m.redone.future := by
  obtain ⟨step, rest, hs⟩ := List.exists_cons_of_ne_nil h
  have hd : (({ doc := m.doc } : Model).changing step).1.doc = m.redone.doc := by
    rw [redone_step _ _ _ hs]
    exact changing_doc_eq step (a := { doc := m.doc }) (b := m) rfl
  unfold future
  rw [hs, documents, hd, redone_step _ _ _ hs]

/-- Undo puts the current document in front of the entire redo history. -/
theorem future_undo (m : Model) (h : m.undo ≠ []) :
    m.undone.future = m.doc :: m.future := by
  obtain ⟨step, rest, hs⟩ := List.exists_cons_of_ne_nil h
  have hn : m.undone.redo ≠ [] := by rw [undone_step _ _ _ hs]; simp
  have hr : m.undone.redone.redo = m.redo := by
    rw [undone_step _ _ _ hs, redone_step _ (m.stepped step).2 m.redo rfl]
  rw [future_redo _ hn]
  simp only [future, hr, (undone_redone _ _ _ hs).doc]

/-- Redo puts the current document in front of the entire undo history. -/
theorem past_redo (m : Model) (h : m.redo ≠ []) :
    m.redone.past = m.doc :: m.past := by
  obtain ⟨step, rest, hs⟩ := List.exists_cons_of_ne_nil h
  have hn : m.redone.undo ≠ [] := by rw [redone_step _ _ _ hs]; simp
  have hu : m.redone.undone.undo = m.undo := by
    rw [redone_step _ _ _ hs, undone_step _ (m.stepped step).2 m.undo rfl]
  rw [past_undo _ hn]
  simp only [past, hu, (redone_undone _ _ _ hs).doc]

/-- A new step adds the previous document, preserving every older document. -/
theorem enact_past (m : Model) (cs : List Change) (typing : Bool)
    (own : (typing && m.typingRun) = false ∨ m.undo = []) :
    (m.enact cs typing).past = m.doc :: m.past := by
  have htail : (m.enact cs typing).undone.undo = m.undo := by
    have hs : (m.enact cs typing).undo =
        ((m.changing cs).2 ++ [.select (m.selection.map (·.rested)), .folds m.folds]) :: m.undo := by
      rcases own with h | h
      · simp only [enact, h]
      · simp only [enact, h]; cases (typing && m.typingRun) <;> rfl
    rw [undone_step _ _ _ hs]
  rw [past_undo _ (enact_undo_ne_nil _ _ _)]
  simp only [past, htail, (enact_undone_of_doc m (m.enact cs typing) cs typing own rfl rfl).doc]

/-- Extending a typing run leaves the whole sequence of earlier documents intact. -/
theorem joined_past (m : Model) (cs : List Change) (step : List Change) (rest : List (List Change))
    (run : m.typingRun = true) (h : m.undo = step :: rest) :
    (m.enact cs true).past = m.past := by
  obtain ⟨hb, hu⟩ := enact_joined m cs step rest run h
  rw [past_undo _ (enact_undo_ne_nil _ _ _), past_undo m (by simp [h])]
  simp only [past, hb.doc, hu]

/-- Only the system supplies new identities. An exhausted pool must never
turn two independent insertions into writes to the same fallback cell. -/
def withFresh (m : Model) (make : CellId → Model → Model) : Model :=
  match m.ids with
  | id :: rest => make id { m with ids := rest }
  | [] => m

/-- A creation request either receives the next supplied id, consuming it
once, or leaves the entire model unchanged. -/
theorem withFresh_supply (m : Model) (make : CellId → Model → Model) :
    (m.ids = [] → m.withFresh make = m) ∧
    (∀ id rest, m.ids = id :: rest → m.withFresh make = make id {m with ids := rest}) := by
  constructor
  · intro h; simp [withFresh, h]
  · intro id rest h; simp [withFresh, h]

/-! ## The selection -/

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
  | .computed | .diagnostic | .entryPoint => none

/-- Whether a value is drawn as a line that's typed in place, and its text. -/
def lineOf (v : Value) : Option String :=
  match v with
  | .blob bytes => some (GidText.hex bytes)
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

/-- Raw records show their structure. A blob is still a line of hex. -/
def allowsLine (m : Model) (path : Path) : Bool :=
  m.preset != .raw || (m.at? path).any fun v => match v with
    | .blob _ => true
    | _ => false

/-- The positions of the root notebook's entries, in order. -/
def entryPositions (m : Model) : List Position :=
  ((Display.notebookEntries? m.doc.root).map (·.toList.map (·.1))).getD []

/-- Where an entry being added at a path is anchored, if the path is among
the root notebook's entries: the entry it's before, or the entries' end. -/
def anchorFor (m : Model) (path : Path) : Option Path :=
  if !Display.authoredNotebook m.doc m.extraLib.val && path.dropLast == Display.entriesPath then
    match path.getLast? with
    | some (.element p) =>
      some (((m.entryPositions.find? fun q => Position.lt p q).map Display.entryAt).getD Display.entriesPath)
    | _ => none
  else none

/-- A selection as it's made: a line that's selected has the caret in it.
There's no line selected with no caret, as there's a record or a list
selected whole: a selection resting on a text, a number or a name that can
be written is typing in it, the caret at its end, or at its start, with
nothing done in it yet (`Editing.rested`). The Rust version's line is so
too, by the editor it gives a selected line that has none. -/
def withCaret (m : Model) (sel : Selection) (start : Bool := false) : Selection :=
  if m.allowsLine sel.path && sel.editing.isNone && sel.stage == .edge && m.doc.writable m.library sel.path then
    match (m.at? sel.path).bind lineOf with
    | some text => { sel with editing := some (.line (if start then 0 else text.length) (rested := true)) }
    | none => sel
  else
    { sel with
      anchor := if sel.stage == .pending then m.anchorFor sel.path else sel.anchor
      newLabel := if sel.stage == .pending then m.selection.bind (·.labelAt sel.path) else none }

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

def isPlace (k : OccKind) : Bool := k == .value || k == .hole
def isTabStop (k : OccKind) : Bool := k == .hole || k == .insertion || k == .fieldEnd || k == .entryPoint

end Model

end Progred
