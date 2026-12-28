import Progred.LeanAuthoritative.Capture
import Progred.LeanInsertion
import Lean.Util.CollectAxioms
import Lean.Meta.Eval
import Progred.Outside
import Spike.Script
import Spike.Shown
import Deui.WebWire

open Lean Progred Deui
open Progred.LeanSyntax Progred.LeanCompile Progred.LeanAuthoritative
open Lean.Elab Lean.Meta
namespace Progred.LeanAuthoritativeCheck

def sameDoc (a b : Document) : Bool :=
  equal a.root b.root && a.cells.toList == b.cells.toList

def visibleText (w : Boxed.Window) : String :=
  String.intercalate "\n" (w.presented.pieces.flatMap fun p => plainOf p.fitted.placed)

def keptRight (w : Boxed.Window) : Bool :=
  let fresh := Boxed.pieces w.setting w.m.doc w.m.seen w.m.selection
  w.page.pieces.length == fresh.length &&
    (w.page.pieces.zip fresh).all fun (a,b) =>
      a.fitted.extent == b.fitted.extent && a.fitted.occs == b.fitted.occs &&
      a.lines == b.lines && a.selection == b.selection && a.at_ == b.at_ &&
      a.room == b.room && plainOf a.fitted.placed == plainOf b.fitted.placed

def checkWindow (w : Boxed.Window) : IO Unit := do
  check (keptRight w) "Incremental editor layout differs from fresh projection"
  check w.m.log.isEmpty "Unaccounted model changes"
  check (w.m.selection.isNone || w.reading.drawn w.m) "Selection not drawn"

unsafe def play (give : Outside.Effects) (start : Boxed.Window) (keys : String) :
    IO Boxed.Window := do
  let mut w := start
  for e in script keys do
    let (next, left) ← Outside.given give (← give.input w e)
    check (!left) s!"Selection stranded by {keys}"
    check (Deui.run sceneEdits next.frame w.scene == next.scene) "Incremental scene differs"
    w := next.sent
    checkWindow w
  return w

-- Existing focus model, with absolute graph path and stored location.
-- This is the bounded navigation helper used to put a real declaration
-- / real spelling leaf in view; all writes are ordinary UI events.
def focusAt (doc : Document) (path : Path) : Except String Display.Focus := do
  let some place := doc.location? path | throw "Missing stored focus location"
  return ⟨path,place⟩

unsafe def refocus (give : Outside.Effects) (w : Boxed.Window) (path : Path) : IO Boxed.Window := do
  let f ← getOK (focusAt w.m.doc path)
  let m := ((w.m.taken.change (.select none)).change (.focus (some f)))
  let (next,left) ← Outside.given give (w.edited m.emitted).settled
  check (!left) "Focus left a stranded selection"
  let next := next.sent
  checkWindow next
  return next

def unseen (m : Model) : Boxed.Window :=
  {m := m.taken,d := ⟨1,1⟩,width := .ofDevice 1200,height := .ofDevice 800}

-- These are points in actual placed editor marks, not a mock UI or
-- hardcoded coordinates. Verify the point is inside the live window.
def pointVisible (w : Boxed.Window) (p : Point) : Bool :=
  p.x.count >= 0 && p.y.count >= 0 && p.x.count < w.width.count && p.y.count < w.height.count

def arrowAt (w : Boxed.Window) (path : Path) : IO Point := do
  for (base,piece) in w.presented.placed do
    for (mark,origin,room) in piece.fitted.placed.rooms do
      if let .target .disclosure := mark then
        let point := origin + (⟨room.width.half,0⟩ : Point)
        if let some hit := Boxed.hitAt piece point then
          if hit.target.path == path then
            let screen := w.origin + base + point
            if pointVisible w screen then return screen
  throw (IO.userError "Missing visible actual source disclosure")

def spellingPoint (w : Boxed.Window) (path : Path) : IO Point := do
  for (base,piece) in w.presented.placed do
    for (mark,origin,room) in piece.fitted.placed.rooms do
      if let .text p := mark then
        if p == path then
          let screen := w.origin + base + origin + (⟨room.width.half,0⟩ : Point)
          if pointVisible w screen then return screen
  throw (IO.userError "Missing visible actual editable source spelling")

/-- The compact metadata name starts as a selectable occurrence, not an
editable source token. Find and verify its physical hit; the ordinary
spelling line appears when that real field is selected. -/
def metadataPoint (w : Boxed.Window) (path : Path) : IO Point := do
  for (base,piece) in w.presented.placed do
    for (mark,origin,room) in piece.fitted.placed.rooms do
      if let .occ occ true := mark then
        if occ.path == path then
          let point := origin + (⟨room.width.half,0⟩ : Point)
          if (Boxed.hitAt piece point).any (fun hit => hit.target.path == path) then
            let screen := w.origin + base + point
            if pointVisible w screen then return screen
  throw (IO.userError "Missing visible actual source metadata occurrence")

def snapshot (out : System.FilePath) (label : String) (w : Boxed.Window) : IO Unit := do
  IO.FS.writeFile (out / (label ++ ".txt")) (visibleText w)
  IO.FS.writeFile (out / (label ++ "-scene.json")) (WebWire.scene w.scene).compress

-- We can also view the compiler data in the same general source tree.
-- No native editor input handler or layout theorem was changed.
def constants : List Name := [
  `Progred.CAD.Rows, `Progred.CAD.mapPaths, `Progred.CAD.mapPaths_rows,
  `Progred.CAD.mapPaths_append, `Progred.CAD.Face.inverse,
  `Progred.CAD.Face.inverse_inverse, `Progred.CAD.Face.localPoint,
  `Progred.CAD.unitDirection, `Progred.CAD.ToolAxis,
  `Progred.CAD.ToolAxis.ofDirection, `Progred.CAD.OrientedPaths,
  `Progred.CAD.OrientedPaths.ofIndexed, `Progred.CAD.ballTipAlong,
  `Progred.CAD.BallSweep.along, `Progred.CAD.orientedSweeps,
  `Progred.CAD.orientedSweeps_append, `Progred.CAD.OrientedPaths.sweeps,
  `Progred.CAD.sweptVolume, `Progred.CAD.removeSweeps, `Progred.CAD.addSweeps]

def constantOf (env : Environment) (name : Name) : IO ConstantInfo := do
  let some c := env.find? name | throw (IO.userError s!"Missing checked declaration {name}")
  return c

def axiomsOf (env : Environment) (name : Name) : IO (Array Name) := do
  let ictx := Parser.mkInputContext "" "<axiom-query>"
  let (result,_) ← commandAction (cmdContext ictx 0) (Command.mkState env {} opts)
    (collectAxioms name)
  return result

def compareEnvs (normal direct : Environment) (expectEdit : Bool := false) : IO Unit := do
  for name in constants do
    let a ← constantOf normal name
    let b ← constantOf direct name
    check (a.type == b.type && a.levelParams == b.levelParams) s!"Type changed for {name}"
    if expectEdit && name == `Progred.CAD.unitDirection then
      check (a.value? true != b.value? true) "Edited declaration body did not change"
    else
      -- Proof terms depending on an edited definition need not remain
      -- identical; compare their types and axiom sets instead.
      unless expectEdit do
        check (a.value? true == b.value? true) s!"Elaborated value differs for {name}"
    let ax ← axiomsOf normal name
    let bx ← axiomsOf direct name
    check (ax.all bx.contains && bx.all ax.contains && !bx.contains `sorryAx)
      s!"Axiom set changed or contains sorryAx: {name}"

unsafe def evaluateDirection (env : Environment) : IO Bool := do
  let ictx := Parser.mkInputContext "" "<direct-semantic-query>"
  let (value,_) ← commandAction (cmdContext ictx 0) (Command.mkState env {} opts) <|
    Command.liftTermElabM do
      let f := mkIdent `Progred.CAD.unitDirection
      let t ← `($f:ident ⟨1.000000001,0,0⟩)
      let e ← Term.elabTerm t (some (mkConst ``Bool))
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      Meta.evalExpr Bool (mkConst ``Bool) e
  return value

unsafe def evaluateNat (env : Environment) (name : Name) : IO Nat := do
  let ictx := Parser.mkInputContext "" "<compatibility-semantic-query>"
  let (value,_) ← commandAction (cmdContext ictx 0) (Command.mkState env {} opts) <|
    Command.liftTermElabM do
      let e ← Term.elabTerm (mkIdent name) (some (mkConst ``Nat))
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      Meta.evalExpr Nat (mkConst ``Nat) e
  return value


unsafe def verifyEditor (src editorPath out : System.FilePath) : IO Unit := do
  let doc ← loadGid editorPath
  let originalBytes ← IO.FS.readBinFile src
  let original ← getOK (decodeEditor doc)
  checkByteExport original originalBytes
  let (header,commands) ← captureTrusted original.file original.decoded.source original.moduleName
  assertCommands header commands original
  let compiled ← compileDecoded original
  reportErrors compiled
  check (!compiled.messages.hasErrors) "Direct original editor GID failed elaboration"
  check (!(← evaluateDirection compiled.env)) "Original actual scientific tolerance semantics"

  let paths ← getOK (editablePaths doc)
  check (paths.length > 1) "Expected several supported numeric tokens"
  let some (editable,commandPath,tokenPath) := paths.find? (fun (_,_,p) =>
    doc.find? Builtin.library p == some (.text "1e-12"))
    | throw (IO.userError "Missing actual source-backed tolerance")
  let rootFocus ← getOK (focusAt doc commandPath)
  let .cell declarationId := rootFocus.place.start
    | throw (IO.userError "Expected stable imported declaration cell")
  check ((doc.definition? declarationId).bind (·.field? Kinds.name) == some (.text "def unitDirection"))
    "Actual doc-commented declaration must have canonical initial Outline label"
  let rt ← Run.Runtime.load
  let memo ← IO.mkRef []
  let projections ← IO.mkRef ({} : Outside.Projections)
  let clipboard ← Outside.Clipboard.inMemory
  let files ← Outside.Files.inMemory (some (GidText.write doc Builtin.library))
  let give := Outside.edits rt (← IO.mkRef {}) memo projections files .none clipboard
  let folds := LeanData.initialFolds doc
  check (!(LeanData.compilerFolds doc).isEmpty &&
    (LeanData.compilerFolds doc).all (fun (p,_) => Display.containerClosed folds p))
    "Production startup must fold compiler metadata"
  let m : Model := {doc, preset := .all, focus := some rootFocus, folds := ⟨folds, []⟩, file := some "Toolpaths.lean.gid"}
  let (start,left) ← Outside.given give (unseen m)
  check (!left) "Initial source projection left a stranded selection"
  let start := start.sent
  checkWindow start
  check ((visibleText start).contains "unitDirection" && (visibleText start).contains "1e-12")
    "Existing Lean source projection must visibly render the authoritative token"
  check (!start.m.dirty && start.m.undo.isEmpty) "Initial projection wrote the document"
  snapshot out "before-slim" start

  -- Genuine disclosure pointer event, then focus the actual graph leaf
  -- with the already existing focus model so it is comfortably in view.
  let sourcePath := commandPath ++ [.key LeanData.syntaxTree]
  let point ← arrowAt start sourcePath
  let expanded ← play give start s!"@{point.x.count},{point.y.count}"
  check (sameDoc expanded.m.doc doc && !expanded.m.dirty &&
    !Display.containerClosed expanded.m.paneFolds sourcePath) "Opening the actual source tree changed the document"
  let detail ← refocus give expanded tokenPath.dropLast
  let point ← spellingPoint detail tokenPath
  let selected ← play give detail s!"@{point.x.count},{point.y.count}"
  check (selected.m.selection.any (·.path == tokenPath) &&
    selected.m.at? tokenPath == some (.text "1e-12")) "Real pointer did not select the spelling field"
  snapshot out "actual-spelling-selected" selected

  let some expected := doc.set tokenPath (.text "1e-8") | throw (IO.userError "Missing writable source atom")
  let edited ← play give selected "<c-a> 1e-8 <enter>"
  check (sameDoc edited.m.doc expected && edited.m.undo.length == selected.m.undo.length+1 && edited.m.dirty)
    "One ordinary text edit must write exactly one authoritative source field"
  let updated ← getOK (decodeEditor edited.m.doc)
  check (updated.decoded.source == original.decoded.source.replace "1e-12" "1e-8") "Unexpected byte export after edit"
  check (updated.decoded.anchors.map (·.2) == original.decoded.anchors.map (·.2) &&
    (← getOK (rootEntries doc)) == (← getOK (rootEntries edited.m.doc)))
    "Stable anchor/declaration identities changed"
  let changed ← compileDecoded updated
  reportErrors changed
  check (!changed.messages.hasErrors && (← evaluateDirection changed.env))
    "Ordinary editor edit did not change actual directly elaborated semantics"
  compareEnvs compiled.env changed.env true
  enableInitializersExecution
  let some normalEdited ← Lean.Elab.runFrontend updated.decoded.source opts updated.file updated.moduleName
    | throw (IO.userError "Exact exported editor source failed normal Lean elaboration")
  compareEnvs normalEdited changed.env
  let refs ← countAnchoredRefs (← getOK (toCompiler edited.m.doc)) updated changed
  check (refs > 0) "Actual edited compiler info trees have no cross-command links"

  let back ← play give edited "<c-z>"
  check (sameDoc back.m.doc doc) "Undo failed to restore the entire authoritative graph"
  let restored ← getOK (decodeEditor back.m.doc)
  checkByteExport restored originalBytes
  let again ← play give back "<c-s-z>"
  check (sameDoc again.m.doc expected) "Redo failed to restore the authoritative edit"

  -- Same ordinary line input can make an invalid intermediate authoring
  -- state; the compiler adapter refuses it at its durable source anchor.
  let pt ← spellingPoint again tokenPath
  let again ← play give again s!"@{pt.x.count},{pt.y.count}"
  let bad ← play give again "<c-a> bad <enter>"
  match decodeEditor bad.m.doc with
  | .ok _ => throw (IO.userError "Invalid scientific spelling was accepted")
  | .error e =>
    check (e.contains editable.hex && e.contains "Invalid scientific") "Invalid spelling did not diagnose its actual stable anchor"
    IO.FS.writeFile (out / "invalid-spelling.txt") e
    writeGid (out / "invalid.lean.gid") bad.m.doc
  let badUndo ← play give bad "<c-z>"
  check (sameDoc badUndo.m.doc expected) "Undo invalid edit did not restore good graph"

  let finalView ← refocus give badUndo commandPath
  let finalView ← if Display.containerClosed finalView.m.paneFolds sourcePath then pure finalView else do
    let point ← arrowAt finalView sourcePath
    play give finalView s!"@{point.x.count},{point.y.count}"
  check ((visibleText finalView).contains "unitDirection" && (visibleText finalView).contains "1e-8" &&
    !(visibleText finalView).contains "1e-12") "Existing source projection did not track edited graph"
  check (sameDoc finalView.m.doc expected) "Refolding changed authoritative source data"
  snapshot out "after-slim" finalView

  -- Save through existing editor workflow into its in-memory file table,
  -- then persist that exact serialized result as the test artifact.
  let saved ← play give finalView "<c-s>"
  check (!saved.m.dirty) "Ordinary Save did not record saved state"
  let bytes ← getOK (← files.read "Toolpaths.lean.gid")
  let path := out / "Toolpaths.lean.gid"
  IO.FS.writeFile path bytes
  let onDisk ← loadGid path
  check (sameDoc onDisk expected) "Saved GID differs from actual edited editor model"
  let exported ← getOK (decodeEditor onDisk)
  IO.FS.writeBinFile (out / "Toolpaths-export.lean") exported.decoded.source.toUTF8
  IO.FS.writeFile (out / "verified.txt") "true\n"
  IO.println s!"Editor authoritative GID edit verified: ordinary pointer/typing/undo/redo/save, real source projection, {refs} direct compiler references, actual unitDirection false→true."

/-- Generic natural authoring uses the same ordinary graph field/event
path as the verified scientific case, not a tolerance-specific builder. -/
unsafe def numericEditor (path out : System.FilePath) : IO Unit := do
  let doc ← loadGid path
  let initial ← getOK (decodeEditor doc)
  let actual ← compileDecoded initial
  check (!actual.messages.hasErrors) "Natural fixture failed direct elaboration"
  check ((← evaluateNat actual.env `AuthoritativeLiterals.answer) == 7) "Unexpected original natural"
  let paths ← getOK (editablePaths doc)
  let some (_,_,tokenPath) := paths.find? (fun (_,_,p) =>
    doc.find? Builtin.library p == some (.text "7"))
    | throw (IO.userError "Expected genuine source-backed natural")
  let f ← getOK (focusAt doc tokenPath.dropLast)
  let rt ← Run.Runtime.load
  let clipboard ← Outside.Clipboard.inMemory
  let files ← Outside.Files.inMemory (some (GidText.write doc Builtin.library))
  let give := Outside.edits rt (← IO.mkRef {}) (← IO.mkRef []) (← IO.mkRef {}) files .none clipboard
  let m : Model := {doc, preset := .all, focus := some f, file := some "AuthoritativeLiterals.lean.gid"}
  let (w,left) ← Outside.given give (unseen m)
  check (!left) "Natural spelling was not navigable"
  let w := w.sent
  let point ← spellingPoint w tokenPath
  let selected ← play give w s!"@{point.x.count},{point.y.count}"
  let changed ← play give selected "<c-a> 8 <enter>"
  let some expected := doc.set tokenPath (.text "8") | throw (IO.userError "Missing natural field")
  check (sameDoc changed.m.doc expected && changed.m.undo.length == 1) "Natural UI edit wrote more than its single actual field"
  let decoded ← getOK (decodeEditor changed.m.doc)
  check (decoded.decoded.anchors.map (·.2) == initial.decoded.anchors.map (·.2)) "Natural edit replaced source anchors"
  let compiled ← compileDecoded decoded
  check (!compiled.messages.hasErrors) "Natural source edit failed direct compiler"
  check ((← evaluateNat compiled.env `AuthoritativeLiterals.answer) == 8) "Natural edit did not change actual Lean declaration"
  let back ← play give changed "<c-z>"
  check (sameDoc back.m.doc doc) "Natural undo did not restore graph"
  let again ← play give back "<c-s-z>"
  let saved ← play give again "<c-s>"
  check (!saved.m.dirty) "Natural editor Save failed"
  IO.FS.writeFile out (← getOK (← files.read "AuthoritativeLiterals.lean.gid"))
  let reread ← loadGid out
  check (sameDoc reread expected) "Natural save changed graph"
  IO.println "Verified generic natural literal editor event and direct GID semantics 7→8."

/-- Find an actual encoded identifier without using source spelling to
infer its semantic identity. This is used only for negative codec probes. -/
partial def encodedIdent (name : Name) (v : Value) : Option Value := do
  match (tagOf v).toOption with
  | some ("ident",[_,_,n,_]) => if (decodeName n).toOption == some name then some v else none
  | some ("node",[_,_,args]) => (← (listOf args).toOption).findSome? (encodedIdent name)
  | _ => none

unsafe def verifyIdentCodec (m : DecodedModule) (header : Syntax) (commands : Array Captured) :
    IO Unit := do
  let v1 ← makeDocument m.file m.moduleName m.decoded.source header commands
  let anchors ← getOK (anchorCells v1)
  let ids ← getOK (commandCells v1)
  let some ident := ids.findSome? (fun id => do
    let cmd ← (defnOf v1 id).toOption
    let ("command",[_,stx]) ← (tagOf cmd).toOption | none
    encodedIdent `seed stx)
    | throw (IO.userError "Missing actual compiler identifier")
  let ("ident",[info,raw,name,pre]) ← getOK (tagOf ident)
    | throw (IO.userError "Expected exact encoded identifier")
  check ((candidateIdentifier v1 anchors ident).isSome) "Actual original identifier not eligible"
  let e ← getOK (sourceInfoEdit info "" "")
  for bad in [
      tagged "ident" [info,raw,name,Value.listOf [encPreresolved (.decl `seed [])]],
      tagged "ident" [info,raw,name,Value.listOf [encPreresolved (.namespace `IdentifierAuthoring)]],
      tagged "ident" [tagged "synthetic" [.cell e.start,.cell e.stop,Value.text "true"],raw,name,pre],
      tagged "ident" [info,tagged "detached" [Value.text "«seed»",natVal 0,natVal 8],name,pre],
      tagged "ident" [info,raw,encodeName `IdentifierAuthoring.seed,pre],
      tagged "ident" [info,raw,encodeName (.num (.str .anonymous "seed") 1),pre],
      tagged "ident" [info,raw,encodeName `different,pre]] do
    check ((candidateIdentifier v1 anchors bad).isNone) "Unsafe identifier shape was marked editable"

/-- Independently change a declaration and ordinary references through
actual graph-backed editor fields. The direct frontend sees derived
Syntax.ident constructors, not an edited source reparse. -/
unsafe def identifierEditor (source path out : System.FilePath) : IO Unit := do
  let piece : LeanData.Piece := .leaf "identifier" "snapshotName".toUTF8.data.toList
  let snapshot := LeanData.blockValue "Snapshot label" piece
  let label := Prelude.part Kinds.name.hex
  let syntaxField := Prelude.part LeanData.syntaxTree.hex
  let expectedSnapshotLayout := Prelude.column [
    Prelude.column (Prelude.addressedSourceLines piece.readingRuns),
    Prelude.indent (Prelude.either [Prelude.row [label, Prelude.faint "   ·   ", syntaxField],
      Prelude.column [label, syntaxField]])]
  check (Prelude.leanSourceProjection snapshot == expectedSnapshotLayout &&
    (LeanData.blockPiece? snapshot).any (fun p => p.bytes == piece.bytes))
    "Imported source snapshot must lead with original source and retain independent editable fields"
  let doc ← loadGid path
  let initial ← getOK (decodeEditor doc)
  checkByteExport initial (← IO.FS.readBinFile source)
  let (header,commands) ← captureTrusted initial.file initial.decoded.source initial.moduleName
  assertCommands header commands initial
  verifyIdentCodec initial header commands
  let actual ← compileDecoded initial
  check (!actual.messages.hasErrors) "Original identifier fixture failed direct elaboration"
  check ((← evaluateNat actual.env `IdentifierAuthoring.seed) == 7) "Original declaration semantics"
  let paths ← getOK (editablePaths doc)
  let selectedPaths := paths.filterMap fun (id,cmd,p) => do
    let text ← (doc.find? Builtin.library p).bind Value.text?
    let new ← if text == "«seed»" then some "«renamedValue»"
      else if text == "plain" then some "«if»" else none
    return (id,cmd,p,text,new)
  check (selectedPaths.length == 5) s!"Expected five ordinary declaration/use identifiers; got {selectedPaths.length}"
  let keys := selectedPaths.map (fun (id,_,_,_,_) => id)
  check (keys.eraseDups == keys) "Source-backed identifier anchors must be distinct"
  let selectedAnchors := keys
  let rt ← Run.Runtime.load
  let clipboard ← Outside.Clipboard.inMemory
  let files ← Outside.Files.inMemory (some (GidText.write doc Builtin.library))
  let give := Outside.edits rt (← IO.mkRef {}) (← IO.mkRef []) (← IO.mkRef {}) files .none clipboard
  let m : Model := {
    doc, preset := .all, file := some "IdentifierAuthoring.lean.gid"
    folds := ⟨LeanData.initialFolds doc, []⟩ }
  let (w,left) ← Outside.given give (unseen m)
  check (!left) "Identifier authoring window not navigable"
  let mut w := w.sent
  let mut expected := doc
  let mut changedDocs : Array Document := #[doc]
  for (id,cmd,token,old,new) in selectedPaths do
    -- Focus the real source block, open its actual source disclosure,
    -- then click its graph-backed text field. No special edit handler.
    w ← refocus give w cmd
    let sourcePath := cmd ++ [.key LeanData.syntaxTree]
    if Display.containerClosed w.m.paneFolds sourcePath then
      let arrow ← arrowAt w sourcePath
      w ← play give w s!"@{arrow.x.count},{arrow.y.count}"
    w ← refocus give w token.dropLast
    let pt ← spellingPoint w token
    w ← play give w s!"@{pt.x.count},{pt.y.count}"
    check (w.m.selection.any (·.path == token) && w.m.at? token == some (.text old))
      "Pointer failed to select actual identifier field"
    let some next := expected.set token (.text new) | throw (IO.userError "Missing identifier field")
    let undoLength := w.m.undo.length
    w ← play give w s!"<c-a> {new} <enter>"
    check (sameDoc w.m.doc next && w.m.undo.length == undoLength+1)
      s!"Identifier edit changed something other than source anchor {id.hex}"
    expected := next
    changedDocs := changedDocs.push expected
  let changed ← getOK (decodeEditor w.m.doc)
  check (changed.decoded.anchors.map (·.2) == initial.decoded.anchors.map (·.2) &&
    (← getOK (rootEntries w.m.doc)) == (← getOK (rootEntries doc)))
    "Identifier edit replaced stable source anchors or declaration identities"
  let oldBytes := initial.decoded.source.toUTF8
  let mut actualBytes : Array UInt8 := #[]
  for i in [:initial.decoded.anchors.length] do
    let (a,id) := initial.decoded.anchors[i]!
    let b := (initial.decoded.anchors[i+1]?).map (·.1) |>.getD oldBytes.size
    if let some (_,_,_,_,new) := selectedPaths.find? (fun (c,_,_,_,_) => id == c) then
      actualBytes := actualBytes ++ new.toUTF8.data
    else
      actualBytes := actualBytes ++ (oldBytes.extract a b).data
  check (changed.decoded.source.toUTF8.data == actualBytes) "Non-identifier source bytes changed"
  let compiled ← compileDecoded changed
  reportErrors compiled
  check (!compiled.messages.hasErrors) "Edited direct identifier graph failed elaboration"
  check (compiled.env.find? `IdentifierAuthoring.seed |>.isNone) "Old declaration still exists"
  check (compiled.env.find? `IdentifierAuthoring.plain |>.isNone) "Old plain declaration still exists"
  for (name,value) in [(`IdentifierAuthoring.renamedValue,7),(`IdentifierAuthoring.copied,7),
      (`IdentifierAuthoring.applied,8),(`IdentifierAuthoring.if,11),(`IdentifierAuthoring.plainUse,11),
      (`IdentifierAuthoring.untouched,0)] do
    check ((← evaluateNat compiled.env name) == value) s!"Edited direct declaration semantics differ for {name}"
  -- Independent test only: stock Lean's parser and frontend must recover
  -- exactly the direct edited Syntax (including source info and raw/name).
  let (normalHeader,normalCommands) ← captureTrusted changed.file changed.decoded.source changed.moduleName
  assertCommands normalHeader normalCommands changed
  enableInitializersExecution
  let some normal ← Lean.Elab.runFrontend changed.decoded.source opts changed.file changed.moduleName
    | throw (IO.userError "Export failed ordinary Lean frontend")
  for name in [`IdentifierAuthoring.renamedValue,`IdentifierAuthoring.copied,`IdentifierAuthoring.applied,
      `IdentifierAuthoring.if,`IdentifierAuthoring.plainUse,`IdentifierAuthoring.untouched] do
    let a ← constantOf normal name
    let b ← constantOf compiled.env name
    check (a.type == b.type && a.value? true == b.value? true)
      s!"Stock/export and direct identifier semantics differ: {name}"
    let ax ← axiomsOf compiled.env name
    check (!ax.contains `sorryAx) s!"Unexpected sorry axiom: {name}"

  -- Unknown macro island, qualified name and dotted escaped component
  -- remain fixed, as well as every other unsupported lexical shape.
  let mut fixed := 0
  for id in ← getOK (rootEntries doc) do
    let chunks ← getOK (collectChunks (← getOK (blockPieceValue (← getOK (defnOf doc id)))))
    for chunk in chunks do
      let text := (String.fromUTF8? ⟨chunk.raw.toArray⟩).getD ""
      if ["Nat.succ","«a.b»","«seed»"].contains text && !selectedAnchors.contains chunk.anchor then
        fixed := fixed+1
        check (!(paths.any (fun (id,_,_) => id == chunk.anchor))) "Unsupported identifier unexpectedly editable"
        let (_,p) ← getOK (spellingPathFor doc chunk.anchor)
        let some bad := doc.set p (.text "«other»") | throw (IO.userError "Fixed field missing")
        match decodeEditor bad with
        | .ok _ => throw (IO.userError "Unsupported identifier edit accepted")
        | .error e => check (e.contains chunk.anchor.hex) "Fixed edit diagnostic lacks anchor"
  check (fixed >= 4) "Expected tested qualified/dotted/macro identifiers"

  let (badAnchor,_,badPath,_,_) := selectedPaths.head!
  for invalid in ["renamedValue","«a.b»","«»","«_»","«a b»","«a»»","«a\nb»","«a>;»","«open» \n def x := 0"] do
    let some bad := expected.set badPath (.text invalid) | throw (IO.userError "Missing invalid test path")
    match decodeEditor bad with
    | .ok _ => throw (IO.userError s!"Invalid identifier accepted: {invalid}")
    | .error e => check (e.contains badAnchor.hex) "Invalid identifier diagnostic lacks stable anchor"

  -- A lexically valid explicit quote can nevertheless be a registered
  -- syntax token. The real direct command environment must reject it
  -- before elaboration, without reparsing source or guessing hygiene.
  let some collisionDoc := expected.set badPath (.text "«blockedName»")
    | throw (IO.userError "Missing collision test path")
  let collision ← getOK (decodeEditor collisionDoc)
  let problem ← try
      let _ ← compileDecoded collision
      pure none
    catch e => pure (some e.toString)
  check (problem.any (fun e => e.contains badAnchor.hex && e.contains "active Lean syntax token"))
    "Quoted identifier conflicting with registered syntax was not rejected"

  -- Actual UI undo/redo of each independent token and then persisted save.
  for i in [:selectedPaths.length] do
    w ← play give w "<c-z>"
    check (sameDoc w.m.doc changedDocs[selectedPaths.length-i-1]!)
      "Identifier undo did not restore exactly one independent graph edit"
  check (sameDoc w.m.doc doc) "Identifier undo did not restore initial graph"
  for i in [:selectedPaths.length] do
    w ← play give w "<c-s-z>"
    check (sameDoc w.m.doc changedDocs[i+1]!) "Identifier redo differs"
  -- The stored notebook label is independent descriptive metadata. Do
  -- not present it as the editable Lean declaration name after a rename.
  let (_,firstCommand,_,_,_) := selectedPaths.head!
  let labelPath := firstCommand ++ [.key Kinds.name]
  check (w.m.doc.find? Builtin.library labelPath == doc.find? Builtin.library labelPath)
    "Identifier authoring unexpectedly rewrote the notebook label"
  w ← refocus give w firstCommand
  let shown := visibleText w
  check ((shown.splitOn "\n").any (fun line => (line.splitOn " ").contains "Outline") &&
    shown.contains "«renamedValue»")
    s!"Authoritative projection must show updated code and a distinct label affordance: {shown}"
  let labelPoint ← metadataPoint w labelPath
  let revealed ← play give w s!"@{labelPoint.x.count},{labelPoint.y.count}"
  check (revealed.m.selection.any (·.path == labelPath) && sameDoc revealed.m.doc w.m.doc)
    "Selecting outline metadata must reveal the actual independent field without a write"
  let labelSpelling ← spellingPoint revealed labelPath
  let caret ← play give revealed s!"@{labelSpelling.x.count},{labelSpelling.y.count}"
  check (caret.m.seen.selection == revealed.m.seen.selection && sameDoc caret.m.doc revealed.m.doc)
    "Ordinary metadata caret placement needlessly changed layout state or graph"
  let labelEdited ← play give caret "<c-a> customOutlineLabel <enter>"
  let some expectedLabel := w.m.doc.set labelPath (Value.text "customOutlineLabel") |
    throw (IO.userError "Outline metadata field not writable")
  check (sameDoc labelEdited.m.doc expectedLabel &&
    (← getOK (LeanData.exportBytes labelEdited.m.doc)) == (← getOK (LeanData.exportBytes w.m.doc)))
    "Editing the independent metadata changed source or another occurrence"
  let labelUndone ← play give labelEdited "<c-z>"
  check (sameDoc labelUndone.m.doc w.m.doc) "Compact metadata Undo did not restore the graph"
  let plain ← play give w "<c-2>"
  let some originalLabel := (doc.find? Builtin.library labelPath).bind Value.text? |
    throw (IO.userError "Original outline metadata label missing")
  check (plain.m.preset == .plain && (visibleText plain).contains originalLabel && sameDoc plain.m.doc w.m.doc)
    "Plain projection did not expose the original stored label"
  let raw ← play give plain "<c-3>"
  check (raw.m.preset == .raw && sameDoc raw.m.doc w.m.doc) "Raw projection changed graph metadata"
  w ← play give w "<c-s>"
  check (!w.m.dirty) "Identifier editor Save failed"
  IO.FS.createDirAll out
  let savedPath := out / "IdentifierAuthoring.lean.gid"
  IO.FS.writeFile savedPath (← getOK (← files.read "IdentifierAuthoring.lean.gid"))
  let reread ← loadGid savedPath
  check (sameDoc reread expected) "Saved identifier graph differs from actual editor edits"
  IO.FS.writeBinFile (out / "IdentifierAuthoring-export.lean") changed.decoded.source.toUTF8
  writeGid (out / "collision.lean.gid") collisionDoc
  IO.FS.writeFile (out / "identifiers-verified.txt") "true\n"
  IO.println "Verified five actual editor identifier edits, independent stable anchors, exact exported Syntax/raw Name, direct semantic and axiom parity, reserved quoted identifier, fixed macro/qualified names, undo/redo/save."

def entryPathFor (doc : Document) (id : CellId) : Except String Path := do
  let some (.list entries) := (← rootOf doc).field? Kinds.entries | throw "Missing notebook entries"
  let some (p,_) := entries.toList.find? (fun (_,v) => v == .cell id)
    | throw "Missing active command occurrence"
  return [.key Kinds.entries,.element p]

def deleteEntry (doc : Document) (id : CellId) : Except String Document := do
  let path ← entryPathFor doc id
  let some out := doc.delete path | throw "Cannot remove actual notebook occurrence"
  return out

def rejectStructure (doc : Document) : IO Unit := do
  match decodeEditor doc with
  | .ok _ => throw (IO.userError "Unsupported structural edit was accepted")
  | .error _ => pure ()

-- Actual trusted original syntax for negative fixtures; no parser is
-- invoked when validating the altered authoritative graph below.
unsafe def rejectTailFixture (tag source : String) (entry : Nat) : IO Unit := do
  let moduleName := Name.str .anonymous tag
  let (header,commands) ← captureTrusted (tag ++ ".lean") source moduleName
  let editor ← getOK (toEditor (← makeDocument (tag ++ ".lean") moduleName source header commands))
  let original ← getOK (decodeEditor editor)
  assertCommands header commands original
  check (original.decoded.source == source) "Negative fixture did not originally round-trip"
  let section_ ← getOK (fieldOf (← getOK (rootOf editor)) chunksKey)
  let order ← getOK (listOf (← getOK (fieldOf section_ Kinds.sectionBody)))
  check (order.length == 1) "Unsupported declaration or scope unexpectedly received a removal permit"
  let ids ← getOK (rootEntries editor)
  let some id := ids[entry]? | throw (IO.userError "Missing negative fixture entry")
  let changed ← getOK (deleteEntry editor id)
  rejectStructure changed

/-- A real ordinary notebook entry removal. Existing pointer navigation,
Select Parent, Backspace, Undo/Redo and Save are the only editor actions;
the native authoritative adapter independently checks the narrow deletion. -/
unsafe def tailRemovalEditor (source path out : System.FilePath) : IO Unit := do
  let doc ← loadGid path
  let before ← getOK (decodeEditor doc)
  checkByteExport before (← IO.FS.readBinFile source)
  let (header,commands) ← captureTrusted before.file before.decoded.source before.moduleName
  assertCommands header commands before
  let original ← compileDecoded before
  check (!original.messages.hasErrors && (← evaluateNat original.env `disposableValue) == 7)
    "Original trailing definition did not elaborate"
  let ids ← getOK (rootEntries doc)
  let some id := ids.dropLast.getLast? | throw (IO.userError "Missing final declaration")
  let entry ← getOK (entryPathFor doc id)
  let expected ← getOK (deleteEntry doc id)
  let plan ← getOK (sourcePlan expected)
  let some (removed,owned) := plan.removed | throw (IO.userError "No actual eligible trailing declaration removal")
  check (removed == id && !owned.isEmpty) "Wrong owned source anchors"
  let root := (← getOK (rootOf doc))
  let .list originalItems ← getOK (fieldOf root Kinds.entries)
    | throw (IO.userError "Missing original actual entry positions")

  let rt ← Run.Runtime.load
  let clipboard ← Outside.Clipboard.inMemory
  let files ← Outside.Files.inMemory (some (GidText.write doc Builtin.library))
  let give := Outside.edits rt (← IO.mkRef {}) (← IO.mkRef []) (← IO.mkRef {}) files .none clipboard
  let m : Model := {
    doc, preset := .all, folds := ⟨LeanData.initialFolds doc,[]⟩
    file := some "TailRemoval.lean.gid" }
  let (w,left) ← Outside.given give (unseen m)
  check (!left) "Trailing declaration not navigable"
  let mut w := w.sent
  -- Click the actual named field of the visible trailing declaration,
  -- then use the editor's ordinary Select Parent action to select its
  -- list element, not the followed cell definition.
  let title := entry ++ [.follow,.key Kinds.name]
  let pt ← metadataPoint w title
  w ← play give w s!"@{pt.x.count},{pt.y.count}"
  check (w.m.selection.any (·.path == title)) "Pointer did not select actual trailing declaration label"
  let _ ← spellingPoint w title
  for _ in [:4] do
    if w.m.selection.any (fun sel => sel.path == entry && sel.stage == .edge && sel.editing.isNone) then
      break
    w ← play give w "<c-u>"
  check (w.m.selection.any (fun sel => sel.path == entry && sel.stage == .edge && sel.editing.isNone))
    s!"Select Parent did not select actual command occurrence {w.m.selection.map (·.path.length)}"
  let undoLength := w.m.undo.length
  let erased ← play give w "<back>"
  check (sameDoc erased.m.doc expected && erased.m.undo.length == undoLength+1 && erased.m.dirty)
    "Ordinary Backspace did not remove exactly the selected notebook occurrence"
  check (erased.m.doc.cells.toList == doc.cells.toList && (erased.m.doc.definition? id).isSome)
    "Ordinary occurrence removal unexpectedly purged its definition cell"
  let .list activeItems ← getOK (fieldOf (← getOK (rootOf erased.m.doc)) Kinds.entries)
    | throw (IO.userError "Missing changed entry positions")
  check (activeItems.toList == originalItems.toList.filter (fun (_,v) => v != .cell id))
    "Surviving notebook entry identities/positions changed"
  check (!(visibleText erased).contains "disposableValue") "Removed declaration still appears in the active projection"
  let after ← getOK (decodeEditor erased.m.doc)
  let some candidate := before.commands[before.commands.size-2]?
    | throw (IO.userError "Missing original trailing Syntax")
  let retainedBytes := before.decoded.source.toUTF8.extract 0 candidate.beginPos.byteIdx
  check (after.decoded.source.toUTF8.data == retainedBytes.data &&
      after.commands.size+1 == before.commands.size)
    "Removed declaration did not export exactly the retained source prefix"
  check (after.decoded.anchors.map (·.2) == before.decoded.anchors.map (·.2))
    "Stable source anchor identities changed"
  for (p,c) in before.decoded.anchors do
    if p < candidate.beginPos.byteIdx then
      check (after.decoded.anchors.contains (p,c)) "Preceding active source anchor shifted"
  let paths ← getOK (editablePaths erased.m.doc)
  check (!(paths.any (fun (c,_,_) => owned.contains c))) "Removed identifier/literal still treated as editable authoring"
  check (after.authoredIdentifiers.all (fun (_,c) => !owned.contains c))
    "Removed identifier anchors leaked into the direct command lexer guard"

  let direct ← compileDecoded after
  reportErrors direct
  check (!direct.messages.hasErrors && (direct.env.find? `disposableValue).isNone)
    "Removed definition still exists or remaining direct module failed"
  check ((← evaluateNat direct.env `retainedValue) == 6) "Surviving definition changed"
  for name in [`retainedValue,`retainedLaw] do
    let a ← constantOf original.env name
    let b ← constantOf direct.env name
    check (a.type == b.type && a.value? true == b.value? true &&
      !(← axiomsOf direct.env name).contains `sorryAx) s!"Surviving declaration changed: {name}"
  -- Independent acceptance comparison only. The actual decode/compile
  -- above never used stock source parsing.
  let (freshHeader,freshCommands) ← captureTrusted after.file after.decoded.source after.moduleName
  assertCommands freshHeader freshCommands after
  enableInitializersExecution
  let some fresh ← Lean.Elab.runFrontend after.decoded.source opts after.file after.moduleName
    | throw (IO.userError "Clean shortened export failed ordinary Lean frontend")
  for name in [`retainedValue,`retainedLaw] do
    let a ← constantOf fresh name
    let b ← constantOf direct.env name
    check (a.type == b.type && a.value? true == b.value? true) "Stock/direct shortened export differs"

  -- Earlier dependent declarations, header and EOI are not removable.
  for i in [0,1,2,ids.length-1] do
    let some other := ids[i]? | throw (IO.userError "Missing negative command")
    rejectStructure (← getOK (deleteEntry doc other))
  let some reordered := doc.set [.key Kinds.entries] (Value.listOf (ids.reverse.map .cell))
    | throw (IO.userError "Missing notebook for reorder test")
  rejectStructure reordered
  let some inserted := doc.set [.key Kinds.entries] (Value.listOf ((ids ++ [id]).map .cell))
    | throw (IO.userError "Missing notebook for insertion test")
  rejectStructure inserted
  let orderSec ← getOK (fieldOf root chunksKey)
  let [order,guarded] ← getOK (listOf (← getOK (fieldOf orderSec Kinds.sectionBody)))
    | throw (IO.userError "Missing actual removal permit")
  let ("tailDeclarationDeletionGuard",[payload,checksum]) ← getOK (tagOf guarded)
    | throw (IO.userError "Wrong removal guard")
  let badGuard := tagged "tailDeclarationDeletionGuard" [payload,natVal ((← getOK (natOf checksum))+1)]
  let some forged := expected.set [.key chunksKey,.key Kinds.sectionBody] (Value.listOf [order,badGuard])
    | throw (IO.userError "Missing removal guard path")
  rejectStructure forged
  let (_,fixedPath) ← getOK (spellingPathFor doc owned.head!)
  let some malformed := doc.set fixedPath (.text "theorem")
    | throw (IO.userError "Missing fixed declaration token")
  rejectStructure (← getOK (deleteEntry malformed id))
  -- Stored permission still cannot be fabricated for an unknown source
  -- shape. These fixtures exercise real prior scoped and custom parsing.
  rejectTailFixture "RemovalScope" "namespace ScopeRemoval\ndef scopeValue : Nat := 1\nend ScopeRemoval\n" 2
  rejectTailFixture "RemovalCustom" "syntax \"tailCustom!\" : term\nmacro_rules | `(tailCustom!) => `(7)\ndef customTail : Nat := tailCustom!\n" 3
  rejectTailFixture "RemovalTrivia" "def tailWithComment : Nat := 7 -- keep comment\n" 1
  rejectTailFixture "RemovalDoc" "/-- important documentation -/\ndef documentedTail : Nat := 7\n" 1
  rejectTailFixture "RemovalAttribute" "@[simp] def attrTail : Nat := 7\n" 1
  rejectTailFixture "RemovalBinder" "def binderTail (n : Nat) := n\n" 1

  let undone ← play give erased "<c-z>"
  check (sameDoc undone.m.doc doc) "Ordinary undo did not restore complete graph"
  let restored ← getOK (decodeEditor undone.m.doc)
  checkByteExport restored (← IO.FS.readBinFile source)
  assertCommands header commands restored
  let redone ← play give undone "<c-s-z>"
  check (sameDoc redone.m.doc expected) "Ordinary redo did not restore exact list removal"
  let saved ← play give redone "<c-s>"
  check (!saved.m.dirty) "Ordinary Save failed after structural removal"
  IO.FS.createDirAll out
  let savedPath := out / "TailRemoval.lean.gid"
  IO.FS.writeFile savedPath (← getOK (← files.read "TailRemoval.lean.gid"))
  let reread ← loadGid savedPath
  check (sameDoc reread expected) "Saved structural removal is not the actual editor graph"
  let rereadModule ← getOK (decodeEditor reread)
  IO.FS.writeBinFile (out / "TailRemoval-export.lean") rereadModule.decoded.source.toUTF8
  IO.FS.writeFile (out / "tail-removal-verified.txt") "true\n"
  IO.println "Verified actual pointer and Select Parent to notebook entry, Backspace removes only final declaration occurrence, stable cells/positions/anchors, prefix export and exact fresh stock Syntax, direct proofs, rejected unsupported structure, undo/redo/save."


-- Commit the trusted typed builder result as one ordinary graph transaction,
-- preserving the editor's existing undo, redo and Save machinery.
unsafe def insertionStep (give : Outside.Effects) (w : Boxed.Window)
    (result : Progred.LeanInsertion.TailInsertion) : IO Boxed.Window := do
  let definitions := result.document.cells.toList.filter (fun (c,v) =>
    w.m.doc.definition? c != some v)
  let writes := definitions.map (fun (c,v) => Model.Write.define c v) ++
    [.set [] (← getOK (rootOf result.document))]
  let some m := w.m.taken.write writes
    | throw (IO.userError "Typed insertion writes refused")
  let (next,left) ← Outside.given give (w.edited m.emitted).settled
  check (!left && sameDoc next.m.doc result.document &&
    next.m.undo.length == w.m.undo.length+1 && next.m.dirty)
    "Typed insertion did not form one actual editor transaction"
  check (Deui.run sceneEdits next.frame w.scene == next.scene) "Insertion incremental scene differs"
  let next := next.sent
  checkWindow next
  return next

def insertionIdentity (old : Document) (inserted : Progred.LeanInsertion.TailInsertion) : IO Unit := do
  let before ← getOK (sourcePlan old)
  let after ← getOK (sourcePlan inserted.document)
  let some eoi := before.activeEntries.getLast? | throw (IO.userError "Missing original end occurrence")
  check (before.anchors.getLast? == some inserted.previousEnd &&
    after.anchors == before.anchors ++ inserted.freshAnchors &&
    after.activeEntries == before.activeEntries.dropLast ++ [inserted.command,eoi])
    "Insertion changed existing source/command identities"
  let freshCells := inserted.document.cells.toList.filter (fun (c,_) => !old.cells.contains c)
  check (freshCells.length == inserted.freshAnchors.length+1 &&
    freshCells.all (fun (c,_) => (inserted.command :: inserted.freshAnchors).contains c))
    "Unexpected inserted definition cells"
  for (c,v) in old.cells.toList do
    if c != eoi then
      check (inserted.document.definition? c == some v) "Prior cell definition changed"
  let .list a ← getOK (fieldOf (← getOK (rootOf old)) Kinds.entries)
    | throw (IO.userError "Missing original notebook list")
  let .list b ← getOK (fieldOf (← getOK (rootOf inserted.document)) Kinds.entries)
    | throw (IO.userError "Missing inserted notebook list")
  check (b.toList.filter (fun (p,_) => p != inserted.position) == a.toList &&
    b.get? inserted.position == some (.cell inserted.command)) "Prior occurrence position changed"
  let a ← getOK (decodeEditor old)
  let b ← getOK (decodeEditor inserted.document)
  check (b.decoded.anchors.take a.decoded.anchors.length == a.decoded.anchors)
    "Prior anchor byte positions changed"

unsafe def rejectInsertion (doc : Document) (spec : Progred.LeanInsertion.TailNatDeclaration) : IO Unit := do
  let accepted ← try
    let _ ← Progred.LeanInsertion.appendNatDeclaration doc spec
    pure true
  catch _ => pure false
  check (!accepted) s!"Unsupported declaration insertion accepted: {spec.name}"


unsafe def rejectInsertionFixture (tag source : String) : IO Unit := do
  let moduleName := Name.mkSimple tag
  let (header,commands) ← captureTrusted (tag ++ ".lean") source moduleName
  let editor ← getOK (toEditor (← makeDocument (tag ++ ".lean") moduleName source header commands))
  let original ← getOK (decodeEditor editor)
  assertCommands header commands original
  check (original.decoded.source == source) "Unsupported insertion fixture failed original round trip"
  rejectInsertion editor ⟨"newValue",.numeral 7⟩

unsafe def insertionEditor (source path out : System.FilePath) : IO Unit := do
  let doc ← loadGid path
  let before ← getOK (decodeEditor doc)
  checkByteExport before (← IO.FS.readBinFile source)
  let original ← compileDecoded before
  check (!original.messages.hasErrors) "Original insertion module failed"
  let first ← Progred.LeanInsertion.appendNatDeclaration doc ⟨"createdValue",.numeral 21⟩
  insertionIdentity doc first
  let second ← Progred.LeanInsertion.appendNatDeclaration first.document ⟨"createdNext",.successor "createdValue"⟩
  insertionIdentity first.document second
  let after ← getOK (decodeEditor second.document)
  check (after.decoded.source == before.decoded.source ++
    "def «createdValue» : Nat := 21\n" ++ "def «createdNext» : Nat := Nat.succ «createdValue»\n")
    "Canonical typed declaration source differs"
  let (header,commands) ← captureTrusted after.file after.decoded.source after.moduleName
  assertCommands header commands after
  let direct ← compileDecoded after
  reportErrors direct
  check (!direct.messages.hasErrors && (← evaluateNat direct.env (Name.mkSimple "createdValue")) == 21)
    "Inserted numeral evaluation differs"
  check ((← evaluateNat direct.env (Name.mkSimple "createdNext")) == 22) "Inserted successor evaluation differs"
  for name in [Name.mkSimple "keptValue",Name.mkSimple "keptLaw"] do
    let a ← constantOf original.env name
    let b ← constantOf direct.env name
    check (a.type == b.type && a.value? true == b.value? true &&
      !(← axiomsOf direct.env name).contains `sorryAx) "Prior declaration/proof changed"
  let removed ← getOK (deleteEntry second.document second.command)
  check ((← getOK (decodeEditor removed)).decoded.source == (← getOK (decodeEditor first.document)).decoded.source)
    "Appended trailing declaration cannot be removed by the ordinary structural operation"
  rejectStructure (← getOK (deleteEntry second.document first.command))
  rejectInsertion removed ⟨"newAfterRemoved",.numeral 1⟩
  for spec in [⟨"a.b",.numeral 1⟩,⟨"keptValue",.numeral 1⟩,
      ⟨"Nat",.numeral 1⟩,⟨"huge",.numeral (10^20)⟩,
      ⟨"unknown",.successor "missingValue"⟩,⟨"badType",.successor "keptLaw"⟩] do
    rejectInsertion doc spec
  rejectInsertionFixture "InsertionHeader" "import Init\ndef prior : Nat := 1\n"
  rejectInsertionFixture "InsertionScope" "namespace InsertionScope\ndef prior : Nat := 1\nend InsertionScope\n"
  rejectInsertionFixture "InsertionCustom" "syntax \"insertionCustom!\" : term\nmacro_rules | `(insertionCustom!) => `(7)\ndef prior : Nat := insertionCustom!\n"
  rejectInsertionFixture "InsertionAttribute" "@[simp] def prior : Nat := 1\n"
  rejectInsertionFixture "InsertionComment" "def prior : Nat := 1 -- preserve terminal comment\n"
  rejectInsertionFixture "InsertionNoLF" "def prior : Nat := 1"
  rejectInsertionFixture "InsertionWarning" "def prior : Nat := by sorry\n"

  let rt ← Run.Runtime.load
  let clipboard ← Outside.Clipboard.inMemory
  let files ← Outside.Files.inMemory (some (GidText.write doc Builtin.library))
  let give := Outside.edits rt (← IO.mkRef {}) (← IO.mkRef []) (← IO.mkRef {}) files .none clipboard
  let m : Model := {
    doc, preset := .all, folds := ⟨LeanData.initialFolds doc,[]⟩
    file := some "TailInsertion.lean.gid" }
  let (window,left) ← Outside.given give (unseen m)
  check (!left) "Insertion module not navigable"
  let one ← insertionStep give window.sent first
  let two ← insertionStep give one second
  let undoOne ← play give two "<c-z>"
  check (sameDoc undoOne.m.doc first.document) "Undo did not restore first insertion"
  let undoTwo ← play give undoOne "<c-z>"
  check (sameDoc undoTwo.m.doc doc) "Undo did not restore initial exact graph"
  let redoOne ← play give undoTwo "<c-s-z>"
  check (sameDoc redoOne.m.doc first.document) "Redo did not restore first insertion"
  let redoTwo ← play give redoOne "<c-s-z>"
  check (sameDoc redoTwo.m.doc second.document) "Redo did not restore second insertion"
  let saved ← play give redoTwo "<c-s>"
  check (!saved.m.dirty) "Save failed after insertion"
  IO.FS.createDirAll out
  let savedPath := out / "TailInsertion.lean.gid"
  IO.FS.writeFile savedPath (← getOK (← files.read "TailInsertion.lean.gid"))
  let reread ← loadGid savedPath
  check (sameDoc reread second.document) "Saved insertion graph differs"
  IO.FS.writeBinFile (out / "TailInsertion-export.lean") after.decoded.source.toUTF8
  IO.FS.writeFile (out / "tail-insertion-verified.txt") "true\n"
  IO.println "Verified typed insertion, fresh/retained graph identities, exact stock Syntax, direct proofs, rejected unsupported requests, atomic model transaction, undo/redo/save."

end Progred.LeanAuthoritativeCheck

open Progred.LeanAuthoritativeCheck
unsafe def main (args : List String) : IO Unit := do
  enableInitializersExecution
  initSearchPath (← findSysroot) [".lake/build/lib/lean"]
  match args with
  | ["verify",sourcePath,gidPath,outPath] =>
    verifyEditor sourcePath gidPath outPath
  | ["natural",gidPath,outPath] =>
    numericEditor gidPath outPath
  | ["identifiers",sourcePath,gidPath,outPath] =>
    identifierEditor sourcePath gidPath outPath
  | ["tail-removal",sourcePath,gidPath,outPath] =>
    tailRemovalEditor sourcePath gidPath outPath
  | ["insertions",sourcePath,gidPath,outPath] =>
    insertionEditor sourcePath gidPath outPath
  | _ => throw (IO.userError "lean_authoritative_check verify SOURCE GID OUTDIR | natural GID OUT-GID | identifiers SOURCE GID OUTDIR | tail-removal SOURCE GID OUTDIR | insertions SOURCE GID OUTDIR")
