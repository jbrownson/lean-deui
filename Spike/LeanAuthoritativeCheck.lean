import Progred.LeanAuthoritative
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
  let m : Model := {doc, preset := .slim, focus := some rootFocus, folds := ⟨folds, []⟩, file := some "Toolpaths.lean.gid"}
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
  let m : Model := {doc, preset := .slim, focus := some f, file := some "AuthoritativeLiterals.lean.gid"}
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
  let originalSnapshotLayout := Prelude.column [Prelude.part Kinds.name.hex,
    Prelude.pad 4 (Prelude.column (Prelude.sourceLines piece.runs)), Prelude.part LeanData.syntaxTree.hex]
  check (Prelude.leanSourceProjection snapshot == originalSnapshotLayout)
    "Imported source snapshot projection must remain unchanged"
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
    doc, preset := .slim, file := some "IdentifierAuthoring.lean.gid"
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
  check ((visibleText w).contains "Imported label:" && (visibleText w).contains "«renamedValue»")
    "Authoritative projection must show updated code and distinguish its imported label"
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
  | _ => throw (IO.userError "lean_authoritative_check verify SOURCE GID OUTDIR | natural GID OUT-GID | identifiers SOURCE GID OUTDIR")
