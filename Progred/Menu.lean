import Progred.LeanEquationEdit
import Deui.Field
import Progred.Gid
import Progred.AppendNatDraft
import Progred.CheckReport

/-!
What the editor can be asked to do, by a key or from the menu bar: the
commands, each with its name and its key, and the menus they're in. The
keys and the menus are both read from here. And what the window asks
before it goes on with one: a file's path, or whether to lose changes.
-/

namespace Progred

/-- The documents that come with the editor. -/
inductive Example where
  | tour
  | projections
  | tree
  | fidgetCube
  | nonogram
  | evidence
  | editorSource
  | programmableSlice
  | adaptiveSlice
  | layerStrategy
  | regionStrategy
  | clearanceStudy
  | wovenOrb
  | idealTimeline
  deriving DecidableEq, Repr, Inhabited

/-- A file keeps its path when opened. A bundled example opens as a copy. -/
inductive OpenRequest where
  | file (path : String)
  | importFile (path : String)
  | attachLibrary (path : String)
  | reloadLibraries
  | example (which : Example)
  /-- Session-scoped native imports, submitted by explicit trust cards. -/
  | sourceRoot (path : String)
  | sourceFile (path : String)
  /-- A selected source path from the trusted workspace's catalog. -/
  | source (path : String)
  deriving DecidableEq, Repr

def Model.keyUp : UInt32 := 63232
def Model.keyDown : UInt32 := 63233

/-- What the menus and their keys ask for. -/
inductive Command where
  | new
  | open_
  | import_
  | attachLibrary
  | reloadLibraries
  | exportLibrary
  | save
  | saveAs
  | exportLean
  | quit
  | undo
  | redo
  | cut
  | copy
  | paste
  | selectParent
  | selectAll
  | collapse
  | expand
  | toggleProjection
  | presetAll
  | presetPlain
  | presetRaw
  | splitPane
  | openBeside
  | goDefinition
  | fieldDefinition
  | findUses
  | browseCells
  | goBack
  | switchPane
  | appendNat
  | swapEquations
  | insertEquation
  | replaceTerm
  | checkLean
  | sourceWorkspace
  | browseOutline
  | defineKind
  | createProjectionStarter
  | makePortableProjection
  | clearPortableProjection
  | editKind
  | editKindBeside
  | moveEarlier
  | moveLater
  | example (which : Example)
  deriving DecidableEq, Repr, Inhabited

namespace Command

def label : Command → String
  | .new => "New"
  | .open_ => "Open…"
  | .import_ => "Import…"
  | .attachLibrary => "Attach Library…"
  | .reloadLibraries => "Reload Libraries"
  | .exportLibrary => "Export Definition as Library…"
  | .save => "Save"
  | .saveAs => "Save As…"
  | .exportLean => "Export Lean Source…"
  | .quit => "Quit"
  | .undo => "Undo"
  | .redo => "Redo"
  | .cut => "Cut"
  | .copy => "Copy"
  | .paste => "Paste"
  | .selectParent => "Select Parent"
  | .selectAll => "Select All"
  | .collapse => "Collapse"
  | .expand => "Expand"
  | .toggleProjection => "Toggle Kind Projection"
  | .presetAll => "Normal View"
  | .presetPlain => "Inspect Fields"
  | .presetRaw => "Inspect Raw GID"
  | .splitPane => "Split Pane"
  | .goDefinition => "Go to Definition"
  | .fieldDefinition => "Field Definition…"
  | .findUses => "Find References…"
  | .browseCells => "Browse Cells and Libraries…"
  | .goBack => "Go Back"
  | .openBeside => "Open Selection Beside"
  | .switchPane => "Switch Pane"
  | .appendNat => "Append Nat declaration…"
  | .swapEquations => "Swap adjacent Lean equations…"
  | .insertEquation => "Insert Lean equation…"
  | .replaceTerm => "Replace Lean term…"
  | .checkLean => "Check authoritative Lean document…"
  | .sourceWorkspace => "Open Lean workspace…"
  | .browseOutline => "Notebook Outline…"
  | .defineKind => "Create Kind from Record…"
  | .createProjectionStarter => "Create Projection from Fields"
  | .makePortableProjection => "Use Bounded Projection"
  | .clearPortableProjection => "Use Local Compiler"
  | .editKind => "Edit Kind Definition"
  | .editKindBeside => "Edit Kind Beside"
  | .moveEarlier => "Move Item Earlier"
  | .moveLater => "Move Item Later"
  | .example .tour => "Editor Tour"
  | .example .projections => "Custom Projections"
  | .example .tree => "Inventing on Principle Tree"
  | .example .fidgetCube => "Fidget Cube CAD/CAM"
  | .example .nonogram => "Nonogram"
  | .example .evidence => "Evidence Map"
  | .example .editorSource => "Read the editor source"
  | .example .programmableSlice => "Programmable slicing"
  | .example .adaptiveSlice => "Variable layers and contour levels"
  | .example .layerStrategy => "Per-layer strategy composition"
  | .example .regionStrategy => "Spatially composed layer strategies"
  | .example .clearanceStudy => "Nominal geometry and process clearance"
  | .example .idealTimeline => "Ideal swept-volume timeline"
  | .example .wovenOrb => "Woven orb · implicit field"

/-- The key that asks for a command, with Ctrl or Cmd held, and whether
Shift is held too. -/
def shortcut : Command → Char × Bool
  | .new => ('n', false)
  | .open_ => ('o', false)
  | .import_ => ('i', true)
  | .attachLibrary => ('a', true)
  | .reloadLibraries => ('e', true)
  | .exportLibrary => ('w', true)
  | .save => ('s', false)
  | .saveAs => ('s', true)
  | .exportLean => ('x', true)
  | .quit => ('q', false)
  | .undo => ('z', false)
  | .redo => ('z', true)
  | .cut => ('x', false)
  | .copy => ('c', false)
  | .paste => ('v', false)
  | .selectParent => ('u', false)
  | .selectAll => ('a', false)
  | .collapse => (Char.ofNat Model.keyUp.toNat, false)
  | .expand => (Char.ofNat Model.keyDown.toNat, false)
  | .toggleProjection => ('p', false)
  | .presetAll => ('1', false)
  | .presetPlain => ('2', false)
  | .presetRaw => ('3', false)
  | .goDefinition => ('g', false)
  | .fieldDefinition => ('l', true)
  | .findUses => ('g', true)
  | .browseCells => ('l', false)
  | .goBack => ('[', false)
  | .openBeside => ('e', false)
  | .splitPane => ('\\', false)
  | .switchPane => ('\\', true)
  | .appendNat => ('n', true)
  | .swapEquations => ('m', true)
  | .insertEquation => ('t', true)
  | .replaceTerm => ('h', true)
  | .checkLean => ('k', true)
  | .sourceWorkspace => ('o', true)
  | .browseOutline => ('j', false)
  | .defineKind => ('d', true)
  | .createProjectionStarter => ('r', true)
  | .makePortableProjection => ('v', true)
  | .clearPortableProjection => ('u', true)
  | .editKind => ('p', true)
  | .editKindBeside => ('j', true)
  | .moveEarlier => ('b', true)
  | .moveLater => ('f', true)
  | .example .tour => ('4', false)
  | .example .projections => ('5', false)
  | .example .tree => ('6', false)
  | .example .fidgetCube => ('7', false)
  | .example .nonogram => ('9', false)
  | .example .evidence => ('0', false)
  | .example .editorSource => ('i', false)
  | .example .programmableSlice => ('7', true)
  | .example .adaptiveSlice => ('6', true)
  | .example .layerStrategy => ('5', true)
  | .example .regionStrategy => ('4', true)
  | .example .clearanceStudy => ('3', true)
  | .example .idealTimeline => ('9', true)
  | .example .wovenOrb => ('8', true)

/-- The key, as a menu shows it. -/
def shortcutLabel (c : Command) : String :=
  let name := match c with
    | .collapse => "Up"
    | .expand => "Down"
    | _ => c.shortcut.1.toUpper.toString
  "Ctrl+" ++ (if c.shortcut.2 then "Shift+" else "") ++ name

end Command

/-- A menu's entry: a command, or a line between groups of them. -/
inductive Menu.Entry where
  | command (c : Command)
  | separator

/-- A menu of the bar. -/
structure Menu where
  label : String
  entries : List Menu.Entry

namespace Menu

/-- The bar's menus, in order. -/
def all : List Menu := [
  ⟨"File", [.command .new, .command .open_, .command .import_, .command .sourceWorkspace, .separator, .command .attachLibrary, .command .reloadLibraries, .command .exportLibrary, .separator, .command .save, .command .saveAs, .command .exportLean, .separator,
    .command .quit]⟩,
  ⟨"Edit", [.command .undo, .command .redo, .separator, .command .cut, .command .copy, .command .paste,
    .separator, .command .selectParent, .command .selectAll, .separator, .command .appendNat, .command .swapEquations, .command .insertEquation, .command .replaceTerm, .command .checkLean, .separator, .command .defineKind, .command .createProjectionStarter, .command .makePortableProjection, .command .clearPortableProjection, .separator, .command .moveEarlier, .command .moveLater]⟩,
  ⟨"View", [.command .presetAll, .command .presetPlain, .command .presetRaw,
    .command .toggleProjection, .separator,
    .command .splitPane, .command .switchPane, .command .openBeside, .separator, .command .collapse, .command .expand]⟩,
  ⟨"Navigate", [.command .goBack, .command .goDefinition, .command .findUses,
    .command .fieldDefinition, .separator, .command .browseOutline, .command .browseCells, .separator, .command .editKind, .command .editKindBeside]⟩,
  ⟨"Examples", [.command (.example .tour), .command (.example .projections), .command (.example .tree), .command (.example .fidgetCube), .command (.example .idealTimeline), .command (.example .wovenOrb), .command (.example .programmableSlice), .command (.example .adaptiveSlice), .command (.example .layerStrategy), .command (.example .regionStrategy), .command (.example .clearanceStudy), .separator, .command (.example .nonogram), .command (.example .evidence), .command (.example .editorSource)]⟩]

/-- The occurrence's local menu shares the normal menu protocol but
does not occupy another global menu-bar heading. -/
def contextIndex : Nat := all.length

/-- Structural actions, in reading order. Availability is determined by
the very same graph checks as the menu bar and keyboard shortcuts. -/
def contextGroups : List (List Command) := [
  [.defineKind, .createProjectionStarter, .makePortableProjection, .clearPortableProjection, .editKind, .editKindBeside, .toggleProjection, .exportLibrary],
  [.moveEarlier, .moveLater, .swapEquations],
  [.goDefinition, .fieldDefinition, .findUses, .openBeside],
  [.collapse, .expand]
]

/-- A menu's commands, in order. An entry is counted among these: the
lines between aren't entries to be on. -/
def commands (m : Menu) : List Command :=
  m.entries.filterMap fun
    | .command c => some c
    | .separator => none

/-- The command a key asks for, with Ctrl or Cmd held. -/
def keyed? (code : UInt32) (shift : Bool) : Option Command :=
  if code == 'y'.toNat.toUInt32 then some .redo else
  (all.flatMap commands).find? fun c => c.shortcut.1.toNat.toUInt32 == code && c.shortcut.2 == shift

/-- The entry `by_` away from one, among those that can be done, going
round; from none, the first, or the last. -/
def step (enabled : List Bool) (from_ : Option Nat) (forward : Bool) : Option Nat :=
  let n := enabled.length
  let start := match from_ with
    | some at_ => if forward then at_ + 1 else at_ + n - 1
    | none => if forward then 0 else n - 1
  ((List.range n).map fun o => (if forward then start + o else start + (n - o)) % n).find? fun i =>
    enabled.getD i false

/-! What a press on the bar or the open menu is on, as a number: a
menu's heading is its place, the bar itself and the open menu itself are
these, and an entry is its place among the menu's commands after
`entryTag`. -/
def backTag : Nat := 502
def barTag : Nat := 500
def popupTag : Nat := 501
/-- Compact controls change the open menu or its visible commands on a
press. Hovering an arrow must leave the menu still. -/
def switchTag : Nat := 600
def pageTag : Nat := 700
def entryTag : Nat := 1000

end Menu

/-- File operations carry their purpose, not a boolean whose false case
    conflates opening an existing graph and importing another encoding. -/
inductive ExportKind where
  | leanSource
  | staticLibrary (cell : CellId)
  | portableLibrary (cell : CellId)
  deriving DecidableEq

instance : Repr ExportKind where
  reprPrec k _ := match k with
    | .leanSource => "leanSource"
    | .staticLibrary c => "staticLibrary " ++ c.hex
    | .portableLibrary c => "portableLibrary " ++ c.hex

structure ExportRequest where
  kind : ExportKind
  revision : Nat
  path : String
  deriving DecidableEq, Repr

inductive FileIntent where
  | open_ | import_ | attachLibrary | save
  | export_ (kind : ExportKind) (revision : Nat)
  deriving DecidableEq, Repr

def FileIntent.verb : FileIntent → String
  | .open_ => "open"
  | .import_ => "import"
  | .attachLibrary => "attach library"
  | .save => "save"
  | .export_ _ _ => "export"

def FileIntent.title : FileIntent → String
  | .open_ => "Open"
  | .import_ => "Import"
  | .attachLibrary => "Attach Library"
  | .save => "Save"
  | .export_ _ _ => "Export"

/-- The browser follows stored values directly, including definitions that
have no occurrence in the open document. -/
inductive BrowseView where
  | catalog
  | outline
  | sourceWorkspace
  | sourceWorkspacePath
  | sourceFile (path : String)
  /-- Native worker operation; generation prevents an earlier reply from
      installing a document after cancellation or another source choice. -/
  | sourceLoading (intent : FileIntent) (label : String) (generation : Nat)
  /-- Ordinary saved GID reading, no trusted source elaboration. -/
  | fileLoading (path : String) (generation : Nat) (progress : Option (Nat × Nat) := none)
  | equationSwap (owner : CellId)
  | equationSwapWorking (request : LeanEquationEdit.Request) (generation : Nat)
  | equationInsert (owner : CellId) (kind : LeanEquationEdit.DraftKind)
  | equationInsertDraft (owner target : CellId) (revision : Nat) (kind : LeanEquationEdit.DraftKind)
  | equationInsertWorking (request : LeanEquationEdit.InsertRequest) (generation : Nat)
  | checkLean
  | checkResults (report : CheckReport)
  | checkDiagnostic (report : CheckReport) (index : Nat)
  | libraries
  | libraryFile (path : String)
  | definition (cell : CellId) (steps : TreePath := [])
  | references (cell : CellId)
  | rename (cell : CellId)
  /-- A draft tied to one exact existing record, not a global schema mode. -/
  | defineKind (path : Path) (place : Location) (expected : Value)
  deriving DecidableEq

/-- A trusted check confirmation is a choice, not a search field. -/
def BrowseView.searchable : BrowseView → Bool
  | .checkLean | .equationSwap _ | .equationSwapWorking _ _ | .equationInsert _ _ | .equationInsertWorking _ _
  | .sourceFile _ | .sourceLoading _ _ _ | .fileLoading _ _ _ => false
  | .checkResults report => report.term.isNone || !report.diagnostics.isEmpty
  | _ => true

def BrowseView.isCheck : BrowseView → Bool
  | .checkLean | .checkResults _ | .checkDiagnostic _ _ => true
  | _ => false

structure BrowsePage where
  view : BrowseView := .catalog
  query : Deui.Field := .of ""
  choice : Nat := 0
  start : Nat := 0
  problem : Option String := none
  deriving DecidableEq

structure Browser extends BrowsePage where
  history : List BrowsePage := []
  deriving DecidableEq

def Browser.typed (b : Browser) (f : Deui.Field) : Browser :=
  if !b.view.searchable then b
  else if f.text == b.query.text then { b with query := f }
  else { b with query := f, choice := 0, start := 0, problem := none }

def Browser.firstRow (b : Browser) (capacity count : Nat) : Nat :=
  min (count - capacity) (min b.choice (max b.start (b.choice + 1 - capacity)))

def Browser.enter (b : Browser) (view : BrowseView) : Browser :=
  { view, history := b.toBrowsePage :: b.history }

def Browser.back (b : Browser) : Browser :=
  match b.history with
  | [] => {}
  | page :: history => { toBrowsePage := page, history }

/-- What the window asks, over the document, and is answered before
anything else is done. -/
inductive Prompt where
  | browse (browser : Browser)
  /-- Native typed append draft; does not edit the source graph. -/
  | appendNat (draft : AppendNatDraft)
  /-- A file, to open, import or save, that the platform's dialog is asked
  for, starting from a folder or file; and whether it has been asked yet. -/
  | file (intent : FileIntent) (from_ : String) (asked : Bool)
  /-- A file's path, typed in the window, where the platform has no dialog:
  what's typed of it, with its caret and what's selected, and what went
  wrong with the last one given. -/
  | path (intent : FileIntent) (typed : Deui.Field) (problem : Option String)
  /-- Whether to go on with a command that loses changes not saved: asked
  in the platform's message box, or on a card in the window where there's
  none. -/
  | discard (then_ : Command) (card : Bool)
  deriving DecidableEq

namespace Prompt

/-- What a press on a prompt is on, as a number: the button that goes
on, and the one that doesn't. -/
def acceptTag : Nat := 0
def cancelTag : Nat := 1
/-- And the path it's asking for is tagged after them. -/
def fieldTag : Nat := 2
/-- Field and body choices in the native typed declaration form. -/
def appendNameTag : Nat := 3
def appendBodyTag : Nat := 4
def appendNumberTag : Nat := 5
def appendSuccessorTag : Nat := 6

end Prompt

end Progred
