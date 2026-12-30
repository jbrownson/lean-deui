import Progred.Model
import Std.Data.TreeMap

/-! The browser reads the stored graph. A definition needn't occur under
the root to be inspected. Only real paths from the root enter the editor. -/

namespace Progred.Graph

/-- One stored use. A key names a field, so its path leads to the field's
value. Only a value reference can be followed into a definition. -/
structure Use where
  cell : CellId
  path : Path
  label : String
  key : Bool := false
  /-- The record being visited, shared by its direct uses. Filtering a
  notebook can read each record here without walking back from the root. -/
  parent : Option Record := none

mutual
def uses (d : Document) (lib : Library) (path : Path) (label : String) (v : Value)
    (parent : Option Record := none) : List Use :=
  match v with
  | .cell c => [{ cell := c, path, label, parent }]
  | .blob _ => []
  | .record fs => fieldUses d lib path label fs fs
  | .list xs => itemUses d lib path label 1 xs

def fieldUses (d : Document) (lib : Library) (path : Path) (label : String) (record : Record)
    {a : CellId → Prop} :
    Fields a → List Use
  | .nil => []
  | .cons k _ v fs =>
    let p := path ++ [.key k]
    let name := label ++ " / " ++ d.shown lib k
    { cell := k, path := p, label := name, key := true, parent := some record } ::
      (uses d lib p name v (some record) ++ fieldUses d lib path label record fs)

def itemUses (d : Document) (lib : Library) (path : Path) (label : String) (n : Nat) {a : Position → Prop} :
    Items a → List Use
  | .nil => []
  | .cons i _ v xs =>
    uses d lib (path ++ [.element i]) (label ++ " [" ++ toString n ++ "]") v ++
      itemUses d lib path label (n + 1) xs
end

/-- Visit the root and expand each reachable document definition once.
Record every incoming edge, even for aliases and cycles. Library internals
are browsable separately and aren't uses in the current document. -/
def reachable (m : Model) : List Use := Id.run do
  let some root := m.doc.root | return []
  let lib := m.library
  let mut seen : Std.TreeSet CellId := {}
  let mut result := #[]
  let mut next := uses m.doc lib [] "Root" root
  -- Each nonempty level after the first requires a previously unseen definition.
  for _ in [:m.doc.cells.size + 1] do
    if next.isEmpty then break
    let mut level := #[]
    for use in next do
      result := result.push use
      if !use.key && !seen.contains use.cell then
        seen := seen.insert use.cell
        if let some value := m.doc.definition? use.cell then
          let path := use.path ++ [.follow]
          let name := m.doc.shown lib use.cell
          level := level ++ (uses m.doc lib path name value).toArray
    next := level.toList
  return result.toList

def definition? (m : Model) (c : CellId) : Option Display.Focus := do
  let found ← (reachable m).find? fun u => !u.key && u.cell == c
  let path := found.path ++ [.follow]
  let place ← m.doc.location? path
  guard (place.start == .cell c && (m.at? path).isSome)
  return ⟨path, place⟩

inductive Destination where
  | inspect (view : BrowseView)
  | openDefinition (focus : Display.Focus)
  | showUse (occurrence : Use)
  | copy (text : String)
  | openSource (path : String)
  | openSourceRoot (path : String)
  | openSourceFile (path : String)
  | runCheck
  | swapEquations (request : LeanEquationEdit.Request)
  | insertEquationBefore (owner target : CellId) (kind : LeanEquationEdit.DraftKind)
  | insertEquation (request : LeanEquationEdit.InsertRequest)
  | messageLine

structure Row where
  name : String
  detail : String
  target : Destination
  cell : Option CellId := none

def origin? (m : Model) (c : CellId) : Option String :=
  ((m.sessionSources ++ m.documentSources).find? fun file => file.ids.contains c).map (·.path)

def fileName (path : String) : String := (path.splitOn "/").getLastD path

def source (m : Model) (c : CellId) : String :=
  if (m.doc.definition? c).isSome then "Document"
  else if m.extraLib.val.any (·.1 == c) then ((origin? m c).map fileName).getD "Library"
  else "Built-in"

def summary (m : Model) (v : Value) : String :=
  match v with
  | .cell c => m.doc.shown m.library c
  | .blob bytes => GidText.hex bytes
  | .list xs => s!"List [{xs.size}]"
  | .record fs =>
    if let some t := v.text? then "“" ++ t ++ "”"
    else if let some n := v.u64? then toString n
    else if let some n := v.f64? then Display.number n
    else if let some k := v.kind? then m.doc.shown m.library k
    else s!"Record ({fs.size})"

/-- First definition wins, just as it does in document lookup. Identity
is the full cell id, even when two names or their short ids coincide. -/
def catalog (m : Model) (librariesOnly : Bool) : List Row := Id.run do
  let mut seen : Std.TreeSet CellId := {}
  let mut rows := #[]
  let mut sources : Std.TreeMap CellId String := {}
  for file in (m.sessionSources ++ m.documentSources).reverse do
    let name := fileName file.path
    for id in file.ids do sources := sources.insert id name
  for (origin, cells) in [("Document", m.doc.cells.toList), ("Library", m.extraLib.val),
                           ("Built-in", Builtin.library)] do
    let mut group := #[]
    for (id, v) in cells do
      if seen.contains id then continue
      seen := seen.insert id
      if librariesOnly && origin == "Document" then continue
      let name := ((v.field? Kinds.name).bind Value.text?).filter (!·.isEmpty) |>.getD id.short
      let kind := (v.kind?.map (m.doc.shown m.library)).getD "cell"
      let source := if origin == "Library" then sources.getD id origin else origin
      group := group.push (⟨name, source ++ " · " ++ kind ++ " " ++ id.short,
        .inspect (.definition id), some id⟩ : Row)
    rows := rows ++ (group.toList.mergeSort (fun a b => a.name ≤ b.name)).toArray
  return rows.toList

def part (m : Model) (c : CellId) (steps : TreePath) (title : String) (v : Value) : Row :=
  let (target, link) := match v with
    | .cell id => (BrowseView.definition id, some id)
    | _ => (.definition c steps, none)
  ⟨title, summary m v, .inspect target, link⟩

/-- Only a local definition with a text name can be renamed. -/
def editableName? (m : Model) (c : CellId) : Option String := do
  guard (!(m.library.any (·.1 == c)))
  let definition ← m.doc.definition? c
  let name ← definition.field? Kinds.name
  name.text?

def details (m : Model) (c : CellId) (steps : TreePath) : List Row :=
  let header : List Row := if !steps.isEmpty then [] else
    let jump := (definition? m c).toList.map fun f =>
      (⟨"Open definition", "In editor", .openDefinition f, none⟩ : Row)
    let rename := (editableName? m c).toList.map fun _ =>
      (⟨"Rename…", "All uses", .inspect (.rename c), none⟩ : Row)
    jump ++ rename ++ [⟨"Find references", "In document", .inspect (.references c), none⟩,
      ⟨"Copy cell ID", c.hex, .copy c.hex, none⟩]
  header ++ match (m.doc.lookup? m.library c).bind (·.at? steps) with
    | none => []
    | some (.record fs) => fs.toList.map fun (k, v) =>
      part m c (steps ++ [.key k]) (m.doc.shown m.library k) v
    | some (.list xs) => xs.toList.zipIdx.map fun ((i, v), n) =>
      part m c (steps ++ [.element i]) s!"[{n + 1}]" v
    | some (.cell id) => [part m c steps "Definition" (.cell id)]
    | some (.blob bytes) =>
      let hex := GidText.hex bytes
      [⟨"Copy bytes", hex, .copy hex, none⟩]

/-- A Lean import's stored references name declaration cells, not
additional source occurrences. Read the canonical notebook occurrence so
its syntax folds and disclosure state apply when following a reference. -/
def sourceDeclaration? (m : Model) (id : CellId) : Option Display.Focus := do
  guard ((m.doc.definition? id).bind Value.kind? == some LeanData.block)
  let items ← Display.notebookEntries? m.doc.root
  let (position, _) ← items.toList.find? (fun (_, value) => value == .cell id)
  let path : Path := [.key Kinds.entries, .element position, .follow]
  let place ← m.doc.location? path
  guard (place.start == .cell id)
  return ⟨path, place⟩

/-- The selected source token is the actual focused, active scalar graph
field; a text match, declaration heading or other occurrence cannot stand in
for it. No semantic information is guessed here. -/
def termTarget? (m : Model) : Option (CellId × CellId) := do
  guard (LeanData.isAuthoritative m.doc)
  let f ← m.focus
  let .cell owner := f.place.start | none
  let canonical ← sourceDeclaration? m owner
  guard (canonical.path.isPrefixOf f.path)
  guard (f.path.getLast? == some (.key LeanData.spelling))
  let leaf ← m.doc.at? f.path.dropLast
  guard (leaf.kind? == some LeanData.leaf)
  let .cell anchor ← leaf.field? LeanData.anchorKey | none
  guard (LeanData.activeEditableSpelling? m.doc anchor == some f.path)
  return (owner,anchor)

/-- The operation belongs to one canonical focused declaration, never the
    whole editor mode or an arbitrary text/token selection. -/
def structuralOwner? (m : Model) : Option CellId := do
  guard (m.nativeEquationSwap && LeanData.isAuthoritative m.doc)
  let f ← m.focus
  let .cell owner := f.place.start | none
  let canonical ← sourceDeclaration? m owner
  guard (canonical.path == f.path)
  let record ← m.doc.definition? owner
  guard ((LeanData.blockPiece? record).isSome)
  return owner

def equationOwner? (m : Model) : Option CellId := do
  let owner ← structuralOwner? m
  let record ← m.doc.definition? owner
  let piece ← LeanData.blockPiece? record
  discard <| LeanData.equationDeclaration? piece
  return owner

def draftOwner? (m : Model) (kind : LeanEquationEdit.DraftKind) : Option CellId :=
  match kind with
  | .equation => equationOwner? m
  | .term => do
    let owner ← structuralOwner? m
    let record ← m.doc.definition? owner
    guard ((LeanData.blockPiece? record).any (fun p => (LeanData.definitionParts? p).isSome))
    return owner

def equationRows (m : Model) (owner : CellId) : List Row :=
  if equationOwner? m != some owner then [] else
  match m.doc.definition? owner with
  | none => []
  | some record => (LeanEquationEdit.choices record).map fun c =>
    ⟨c.leftText ++ "   ↔   " ++ c.rightText, s!"Cases {c.index+1} and {c.index+2}",
      .swapEquations ⟨owner,c.left,c.right,m.documentRevision⟩, some owner⟩

def insertionRows (m : Model) (owner : CellId) : List Row :=
  if equationOwner? m != some owner then [] else
  match m.doc.definition? owner with
  | none => []
  | some record => (LeanEquationEdit.insertionSites record).map fun s =>
    ⟨"Before " ++ s.targetText, s!"Case {s.index+1}", .insertEquationBefore owner s.target .equation, some owner⟩

def termRows (m : Model) (owner : CellId) : List Row :=
  if draftOwner? m .term != some owner then [] else
  match m.doc.definition? owner with
  | none => []
  | some record => (LeanEquationEdit.termSites record).map fun s =>
    ⟨s.text,s.context,.insertEquationBefore owner s.target .term,some owner⟩

/-- An outline is the ordered notebook's actual occurrences, not a flat
catalog or a separate source index. Inline entries can also be focused.
For a Lean snapshot the heading and same-module links are already stored
by the importer; no name-matching invents reference edges. -/
def outline (m : Model) : List Row :=
  match Display.notebookEntries? m.doc.root with
  | none => []
  | some items => items.toList.zipIdx.filterMap fun ((position, value), index) => do
    let slot : Path := [.key Kinds.entries, .element position]
    let (path, cell, body) : Path × Option CellId × Value := match value with
      | .cell id =>
        match m.doc.definition? id with
        | some definition => (slot ++ [.follow], some id, definition)
        | none => (slot, some id, value)
      | _ => (slot, none, value)
    let place ← m.doc.location? path
    let heading := ((body.field? Kinds.name).bind Value.text?).filter (!·.isEmpty)
    let name := heading.getD (if cell.isSome then summary m value else s!"Entry {index + 1}")
    let detail := if body.kind? == some LeanData.block then
      match body.field? LeanData.references with
      | some (.list refs) => s!"{refs.size} local refs"
      | _ => ""
      else summary m body
    return ⟨name, detail, .openDefinition ⟨path, place⟩, cell⟩

def severityLabel : CheckSeverity → String
  | .error => "Error"
  | .warning => "Warning"
  | .information => "Information"

def diagnosticLocation (diagnostic : CheckDiagnostic) : String :=
  (diagnostic.range.map fun r => s!"{r.start.line}:{r.start.column + 1}").getD "No source location"

def checkSummary (report : CheckReport) : String :=
  s!"{report.errors} errors · {report.warnings} warnings · {report.information} notes" ++
    (if report.truncated then " · bounded display" else "")

def checkTitle (report : CheckReport) : String :=
  if !report.checked then "Direct Lean check · rejected"
  else if report.warnings > 0 then "Direct Lean check · elaborated with warnings"
  else "Direct Lean check · elaborated"

def diagnosticRows (m : Model) (report : CheckReport) (index : Nat) : List Row :=
  match report.diagnostics[index]? with
  | none => []
  | some diagnostic =>
    -- A compiler command link is used only where its actual stored
    -- canonical occurrence still exists. Never guess a location from text.
    let jump := (diagnostic.command.bind (sourceDeclaration? m)).toList.map fun target =>
      (⟨"Go to declaration", (diagnostic.command.map (m.doc.shown m.library)).getD "", .openDefinition target,
        diagnostic.command⟩ : Row)
    jump ++ [⟨"Copy diagnostic", if diagnostic.truncated then "Bounded message" else "Full message",
      .copy diagnostic.message, none⟩] ++
      ((diagnostic.message.splitOn "\n").map fun line => ⟨line, "", .messageLine, none⟩)

/-- Only the immutable checked document revision may expose proof states.
An exact Undo restores graph values but requires a fresh explicit check. -/
def currentProof? (m : Model) (report : CheckReport) : Option ProofInspection := do
  guard report.checked
  let p ← report.proof
  guard (p.request.revision == m.documentRevision)
  discard <| sourceDeclaration? m p.request.owner
  return p

/-- No document mutation (including exact Undo) may revive this snapshot. -/
def currentTerm? (m : Model) (report : CheckReport) : Option TermInspection :=
  if report.checked then
    match report.term with
    | some t => if t.request.revision == m.documentRevision && (sourceDeclaration? m t.request.owner).isSome
      then some t else none
    | none => none
  else none

theorem currentTerm_revision (m : Model) (report : CheckReport) (t : TermInspection)
    (h : currentTerm? m report = some t) : t.request.revision = m.documentRevision := by
  unfold currentTerm? at h
  split at h
  · split at h
    · split at h
      · rename_i found _ hguard
        have eq : found = t := Option.some.inj h
        subst t
        simp at hguard
        exact hguard.1
      · contradiction
    · contradiction
  · contradiction

def termSummary (m : Model) (report : CheckReport) : String :=
  match report.term, currentTerm? m report with
  | none,_ => ""
  | some _,none => " · Term inspection expired; check again"
  | _,some t => " · " ++ (if t.state.isSome then "Checked term context" else "Exact term context unavailable")

/-- Read-only link from a current checked use to its exact stored target.
A local binding uses the source-backed field; a same-module declaration
opens the canonical structured reading view, after verifying the exact
identifier anchor in it. Never open an external module or infer a target
from a label. Existing text editing guards are untouched. -/
def checkedDefinitionRow? (m : Model) (report : CheckReport) : Option Row := do
  let t ← currentTerm? m report
  let state ← t.state
  let destination ← t.definition
  guard (!state.binder && destination.anchor != t.request.anchor &&
    (!destination.localBinder || destination.owner == t.request.owner))
  discard <| LeanData.editableSpellingInCommand? m.doc t.request.owner t.request.anchor
  let canonical ← sourceDeclaration? m destination.owner
  let path ← LeanData.editableSpellingInCommand? m.doc destination.owner destination.anchor
  let place ← m.doc.location? path
  guard (canonical.path.isPrefixOf path && place.start == .cell destination.owner)
  let spelling ← (m.doc.at? path).bind Value.text?
  let target : Display.Focus := if destination.localBinder then ⟨path,place⟩ else canonical
  return ⟨if destination.localBinder then "Go to binding" else "Go to declaration",
    spelling ++ (if destination.localBinder then " · local binding" else " · this module"),
    .openDefinition target,some destination.owner⟩

def checkedTermRows (m : Model) (report : CheckReport) : List Row := Id.run do
  let some t := currentTerm? m report | return []
  let some state := t.state |
    return (t.problem.toList.map fun problem => ⟨problem,"",.messageLine,none⟩)
  let heading := if state.binder then "Binder" else "Term"
  let typeLines := state.type.splitOn "\n"
  let primary := state.spelling ++ " : " ++ typeLines.headD ""
  let expectedLines := if state.expected == some state.type then [] else
    state.expected.toList.flatMap (fun e => ["Expected type"] ++ e.splitOn "\n")
  let contextLines := [s!"Local context · {state.localCount}"] ++
    (if state.localCount == 0 then ["No local declarations"] else state.locals.flatMap (·.splitOn "\n"))
  let lines := typeLines.tail ++ expectedLines ++ contextLines ++
    (if state.truncated then ["Some context or text omitted"] else [])
  return [⟨primary,heading,.messageLine,none⟩] ++
    (checkedDefinitionRow? m report).toList ++ lines.map (fun line => ⟨line,"",.messageLine,none⟩) ++
    [⟨"Copy checked context","Snapshot",.copy (String.intercalate "\n" (primary :: lines)),none⟩]

def tacticAt? (m : Model) (report : CheckReport) (index : Nat) : Option TacticState := do
  guard (index ≥ report.diagnostics.length)
  let p ← currentProof? m report
  p.tactics[index - report.diagnostics.length]?

def proofSummary (m : Model) (report : CheckReport) : String :=
  match report.proof, currentProof? m report with
  | none, _ => ""
  | some _, none => " · Proof inspection expired; check again"
  | _, some p => " · " ++ (p.problem.getD (s!"{p.tactics.length} tactic states" ++
      if p.omitted == 0 then "" else s!" · {p.omitted} omitted"))

def tacticLocation (t : TacticState) : String :=
  s!"{t.range.start.line}:{t.range.start.column + 1}"

def detailTitle (m : Model) (report : CheckReport) (index : Nat) : String :=
  match tacticAt? m report index with
  | some t => "Tactic state · " ++ tacticLocation t
  | none => (report.diagnostics[index]?.map fun d => severityLabel d.severity ++ " · " ++
      diagnosticLocation d).getD "Proof inspection expired"

private def stateLines (label : String) (state : GoalState) : List String :=
  [s!"{label} tactic · {state.total} " ++ (if state.total == 1 then "goal" else "goals")] ++
    (if state.total == 0 then ["No goals"] else
      (state.goals.zipIdx.flatMap fun (g,i) => (if state.total > 1 then [s!"Goal {i+1}"] else []) ++
        g.splitOn "\n") ++ (if state.truncated then ["Some goal text or goals omitted"] else []))

def tacticRows (m : Model) (report : CheckReport) (index : Nat) : List Row := Id.run do
  let some p := currentProof? m report | return []
  let some tactic := tacticAt? m report index | return []
  let some target := sourceDeclaration? m p.request.owner | return []
  let lines := stateLines "Before" tactic.before ++ [""] ++ stateLines "After" tactic.after
  return [⟨"Go to declaration", m.doc.shown m.library p.request.owner, .openDefinition target, some p.request.owner⟩,
    ⟨"Copy proof state", "Checked snapshot", .copy (tactic.spelling ++ "\n" ++ String.intercalate "\n" lines), none⟩] ++
    (lines.map fun line => ⟨line, "", .messageLine, none⟩)

private def proofRows (m : Model) (report : CheckReport) : List Row :=
  match currentProof? m report with
  | none => []
  | some p => p.tactics.zipIdx.map fun (t,i) =>
    ⟨"Tactic · " ++ (t.spelling.splitOn "\n").headD "", s!"{tacticLocation t} · {t.before.total} to {t.after.total} goals",
      .inspect (.checkDiagnostic report (report.diagnostics.length + i)), some p.request.owner⟩

def rows (m : Model) : BrowseView → List Row
  | .catalog => catalog m false
  | .outline => outline m
  | .sourceWorkspace =>
    m.sourceModules.map fun path => ⟨path,
      (if path.endsWith ".lean.gid" then "Open saved GID" else "Import Lean source"), .openSource path, none⟩
  -- The path form's row is built in browseRows from the editable path.
  | .sourceWorkspacePath | .sourceLoading _ _ _ | .fileLoading _ _ _ => []
  | .sourceFile path =>
    if m.nativeSource then
      [⟨"Trust & import source", "", .openSourceFile path, none⟩]
    else []
  | .equationSwap owner => equationRows m owner
  | .equationInsert owner .equation => insertionRows m owner
  | .equationInsert owner .term => termRows m owner
  | .equationInsertDraft _ _ _ _ | .equationSwapWorking _ _ | .equationInsertWorking _ _ => []
  | .checkLean =>
    if m.nativeCheck && !m.sourceOnly && LeanData.isAuthoritative m.doc then
      [⟨"Run trusted Lean check", "Current unsaved graph", .runCheck, none⟩]
    else []
  | .checkResults report =>
    checkedTermRows m report ++ (report.diagnostics.zipIdx.map fun (diagnostic, i) =>
      ⟨severityLabel diagnostic.severity ++ ": " ++ (diagnostic.message.splitOn "\n").headD "",
        diagnosticLocation diagnostic, .inspect (.checkDiagnostic report i), diagnostic.command⟩) ++ proofRows m report
  | .checkDiagnostic report index =>
    if index < report.diagnostics.length then diagnosticRows m report index else tacticRows m report index
  | .libraries =>
    let files := (m.sessionSources ++ m.documentSources).map (·.path) |>.eraseDups
    (files.map fun path =>
      let portable := (m.documentSources.find? (fun s => s.path == path)).any (fun s => s.portable.isSome)
      ⟨fileName path, (if portable then "Bounded portable · " ++ path else path), .inspect (.libraryFile path), none⟩) ++ catalog m true
  | .libraryFile path =>
    (catalog m true).filter fun row => row.cell.any fun c => origin? m c == some path
  | .definition c steps => details m c steps
  | .rename _ | .defineKind _ _ _ => []
  | .references c =>
    (reachable m).filterMap fun u =>
      if u.cell != c then none else
        some ⟨u.label, if u.key then "Field" else "Reference", .showUse u, none⟩

end Progred.Graph
