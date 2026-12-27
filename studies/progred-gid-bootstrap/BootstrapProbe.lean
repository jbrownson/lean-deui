import Spike.BootstrapSyntax
import Lean.Util.CollectAxioms
import Lean.Meta.Eval

open Lean Progred
open Lean.Elab Lean.Meta
namespace GidBootstrap

def opts : Options := Elab.async.set {} false

def cmdContext (ictx : Parser.InputContext) (pos : String.Pos.Raw) : Command.Context :=
  { fileName := ictx.fileName, fileMap := ictx.fileMap, cmdPos := pos,
    snap? := none, cancelTk? := none }

def commandAction {α : Type} (ctx : Command.Context) (state : Command.State)
    (action : Command.CommandElabM α) : IO (α × Command.State) := do
  match ← (action ctx |>.run state).toBaseIO with
  | .ok result => return result
  | .error e => throw (IO.userError (← e.toMessageData.toString))

def step (ictx : Parser.InputContext) (state : Command.State) (cmd : Captured)
    (prior : Array Syntax) : IO Command.State := do
  let fresh : Command.State := { state with messages := {}, traceState := {}, snapshotTasks := #[] }
  let (_, next) ← commandAction (cmdContext ictx cmd.beginPos) fresh
    (Command.elabCommandTopLevel cmd.stx prior)
  return next

-- Capture source is an explicitly trusted one-time operation. Dynamic
-- notation/syntax introduced by earlier commands is available to Lean's
-- real parser. No parser is invoked by compileDecoded below.
unsafe def captureTrusted (file source : String) (moduleName : Name) :
    IO (Syntax × Array Captured) := do
  let ictx := Parser.mkInputContext source file
  let (header, initialParser, msgs) ← Parser.parseHeader ictx
  enableInitializersExecution
  let (env, msgs) ← Elab.processHeader header opts msgs ictx (mainModule := moduleName)
  check (!msgs.hasErrors) "Source header import failed"
  let mut ps := initialParser
  let mut state := Command.mkState env msgs opts
  let mut prior : Array Syntax := #[]
  let mut commands : Array Captured := #[]
  repeat
    let scope := state.scopes.head!
    let (stx,next,parseMsgs) := Parser.parseCommand ictx
      {env := state.env, options := scope.opts,
        currNamespace := scope.currNamespace, openDecls := scope.openDecls} ps {}
    check (!parseMsgs.hasErrors) "Original source failed parsing"
    let cmd : Captured := ⟨ps.pos,stx⟩
    state ← step ictx state cmd prior
    check (!state.messages.hasErrors) "Original source failed elaboration during capture"
    commands := commands.push cmd
    prior := prior.push stx
    if Parser.isTerminalCommand stx then return (header.raw,commands)
    check (next.pos != ps.pos) "Source parser made no progress"
    ps := next
  return (header.raw,commands)

structure Compilation where
  env : Environment
  messages : MessageLog
  trees : Array InfoTree

-- Actual direct compiler frontend. Construct the virtual FileMap and
-- reuse Lean's header processor + full command state, not a sequence of
-- separate elaboration environments. No parseHeader/parseCommand here.
unsafe def compileDecoded (m : DecodedModule) : IO Compilation := do
  check (m.header.isOfKind ``Parser.Module.header) "GID header has wrong syntax kind"
  let header : HeaderSyntax := ⟨m.header⟩
  let some last := m.commands.back? | throw (IO.userError "No module commands")
  check (last.stx.isOfKind ``Parser.Command.eoi) "Expected actual end-of-input command"
  check (!(m.commands.toList.dropLast.any (fun c => Parser.isTerminalCommand c.stx))) "Early terminal command in GID"
  let ictx := Parser.mkInputContext m.decoded.source m.file
  enableInitializersExecution
  let (env,msgs) ← Elab.processHeader header opts {} ictx (mainModule := m.moduleName)
  let mut messages := msgs
  let mut state := Command.mkState env msgs opts
  let mut trees : Array InfoTree := #[]
  let mut prior : Array Syntax := #[]
  for cmd in m.commands do
    state ← step ictx state cmd prior
    messages := messages ++ state.messages
    trees := trees ++ state.infoState.trees.toArray
    prior := prior.push cmd.stx
  return ⟨state.env,messages,trees⟩

def writeGid (file : System.FilePath) (doc : Document) : IO Unit :=
  IO.FS.writeFile file (GidText.write doc Builtin.library)

def loadGid (file : System.FilePath) : IO Document := do
  getOK (← GidText.parse (← IO.FS.readFile file))

def reportErrors (c : Compilation) : IO Unit := do
  for m in c.messages.toList do
    if m.severity matches .error then IO.eprintln (← m.toString)

def assertCommands (header : Syntax) (commands : Array Captured) (m : DecodedModule) : IO Unit := do
  check (header.eqWithInfo m.header) "Complete header syntax/source info changed"
  check (commands.size == m.commands.size) "Command count changed"
  check ((commands.toList.zip m.commands.toList).all (fun (a,b) =>
    a.beginPos == b.beginPos && a.stx.eqWithInfo b.stx)) "Complete syntax/source info changed"

structure TokenEdit where
  start : CellId
  stop : CellId
  old : String
  new : String

def sourceInfoEdit (info : Value) (old new : String) : Except String TokenEdit := do
  let ("original",[_,p,_,q]) ← tagOf info | throw "Edit needs original source positions"
  return ⟨← cellOf p,← cellOf q,old,new⟩

-- Both decoded atom value and its original spelling change together.
partial def rewriteAtom (old new : String) (v : Value) :
    Except String (Value × List TokenEdit) := do
  match ← tagOf v with
  | ("atom",[info,val]) =>
    if (← textOf val) == old then
      return (tagged "atom" [info,Value.text new],[← sourceInfoEdit info old new])
    else return (v,[])
  | ("node",[info,k,args]) =>
    let rs ← (← listOf args).mapM (rewriteAtom old new)
    return (tagged "node" [info,k,Value.listOf (rs.map (·.1))],rs.flatMap (·.2))
  | _ => return (v,[])

partial def containsIdent (name : Name) (v : Value) : Except String Bool := do
  match ← tagOf v with
  | ("ident",[_,_,val,_]) => return (← decodeName val) == name
  | ("node",[_,_,args]) =>
    return (← (← listOf args).mapM (containsIdent name)).any id
  | _ => return false

-- First use within one chosen theorem, not a spelling-global rename.
partial def rewriteIdent (old new : String) (v : Value) :
    Except String (Value × Option TokenEdit) := do
  match ← tagOf v with
  | ("ident",[info,raw,val,pre]) =>
    if (← decodeName val) == Name.mkSimple old then
      unless (← listOf pre).isEmpty do throw "Hygienic identifier edit not supported by this study"
      let ("slice",[a,b]) ← tagOf raw | throw "Identifier without source-backed raw spelling"
      let edit : TokenEdit := ⟨← cellOf a,← cellOf b,old,new⟩
      return (tagged "ident" [info,raw,encodeName (Name.mkSimple new),pre],some edit)
    else return (v,none)
  | ("node",[info,k,args]) =>
    let mut changed : Option TokenEdit := none
    let mut out : Array Value := #[]
    for x in ← listOf args do
      if changed.isSome then out := out.push x
      else
        let (y,e) ← rewriteIdent old new x
        out := out.push y
        changed := e
    return (tagged "node" [info,k,Value.listOf out.toList],changed)
  | _ => return (v,none)

def applyToken (doc : Document) (e : TokenEdit) : Except String Document := do
  let ids ← anchorCells doc
  unless (ids.zip (ids.drop 1)).any (fun (a,b) => a == e.start && b == e.stop) do
    throw "Study edit needs exactly one anchored token chunk"
  unless (← chunkBytes doc e.start) == e.old.toUTF8.data.toList do
    throw "Actual original token spelling differs"
  return {doc with cells := doc.cells.insert e.start (.blob e.new.toUTF8.data.toList)}

def editTolerance (doc : Document) : Except String (Document × TokenEdit) := do
  let mut result := doc
  let mut edits : List TokenEdit := []
  for c in ← commandCells doc do
    let ("command",[p,stx]) ← tagOf (← defnOf doc c) | throw "Malformed command"
    let (stx,es) ← rewriteAtom "1e-12" "1e-8" stx
    if !es.isEmpty then
      result := {result with cells := result.cells.insert c (tagged "command" [p,stx])}
      edits := edits ++ es
  let [e] := edits | throw "Expected one actual tolerance literal"
  return (← applyToken result e,e)

def editBadIdentifier (doc : Document) : Except String (Document × TokenEdit) := do
  for c in ← commandCells doc do
    let ("command",[p,stx]) ← tagOf (← defnOf doc c) | throw "Malformed command"
    if ← containsIdent (Name.mkSimple "mapPaths_rows") stx then
      let (changed,e) ← rewriteIdent "mapPaths" "missing_progred_bootstrap_probe" stx
      let some e := e | throw "Expected mapPaths use in theorem"
      let updated : Document := {doc with cells := doc.cells.insert c (tagged "command" [p,changed])}
      return (← applyToken updated e,e)
  throw "No intended theorem found"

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

-- Export actual resolved same-module references from direct info trees,
-- then associate references with stable GID command identities.
def countAnchoredRefs (doc : Document) (m : DecodedModule) (c : Compilation) : IO Nat := do
  let ids ← getOK (commandCells doc)
  let entries := m.commands.toList.zip ids
  let targetFor := fun p : Nat =>
    (entries.reverse.find? (fun e => e.1.beginPos.byteIdx ≤ p)).map (·.2)
  let ictx := Parser.mkInputContext m.decoded.source m.file
  let refs := Server.findModuleRefs ictx.fileMap c.trees false
  let mut count := 0
  for (_,info) in refs.toList do
    if let some definition := info.definition then
      if let some p := definition.stx.getPos? then
        for usage in info.usages do
          if let some q := usage.stx.getPos? then
            if let some a := targetFor p.byteIdx then
              if let some b := targetFor q.byteIdx then
                if a != b then count := count+1
  return count

def checkByteExport (m : DecodedModule) (expected : ByteArray) : IO Unit :=
  check (m.decoded.source.toUTF8.data == expected.data) "Exact original byte export changed"

unsafe def verify (sourcePath basePath out : System.FilePath) : IO Unit := do
  let bytes ← IO.FS.readBinFile sourcePath
  let some source := String.fromUTF8? bytes | throw (IO.userError "Invalid UTF-8")
  let base ← loadGid basePath
  let m ← getOK (decodeDocument base)
  checkByteExport m bytes
  let (header,commands) ← captureTrusted m.file source m.moduleName
  assertCommands header commands m
  enableInitializersExecution
  let some normal ← Elab.runFrontend source opts m.file m.moduleName
    | throw (IO.userError "Normal Lean source frontend failed")
  let direct ← compileDecoded m
  reportErrors direct
  check (!direct.messages.hasErrors) "Actual GID direct compilation failed"
  compareEnvs normal direct.env
  let refs ← countAnchoredRefs base m direct
  check (refs > 0) "Expected actual stable cross-command reference links"
  let originalValue ← evaluateDirection direct.env
  check (!originalValue) "Original tolerance semantics changed"

  let (edited,_) ← getOK (editTolerance base)
  let editedPath := out / "tolerance.lean.gid"
  writeGid editedPath edited
  let edited ← loadGid editedPath
  let em ← getOK (decodeDocument edited)
  check (em.decoded.source == source.replace "1e-12" "1e-8")
    "Structural tolerance edit changed unexpected original bytes"
  check ((← getOK (commandCells base)) == (← getOK (commandCells edited)))
    "Structural edit replaced durable command identities"
  let changed ← compileDecoded em
  reportErrors changed
  check (!changed.messages.hasErrors) "Edited GID did not pass Lean elaboration"
  compareEnvs normal changed.env true
  check (← evaluateDirection changed.env) "Edited tolerance did not change actual evaluated declaration"
  -- Independent source export comparison on the verification path, not
  -- part of the direct compile command.
  enableInitializersExecution
  let some editedNormal ← Elab.runFrontend em.decoded.source opts em.file em.moduleName
    | throw (IO.userError "Edited exact source export did not elaborate")
  compareEnvs editedNormal changed.env

  let (bad,edit) ← getOK (editBadIdentifier base)
  let badPath := out / "bad-identifier.lean.gid"
  writeGid badPath bad
  let bad ← loadGid badPath
  let bm ← getOK (decodeDocument bad)
  let failure ← compileDecoded bm
  check failure.messages.hasErrors "Unknown identifier was not rejected"
  let pos ← getOK (decodePos bm.decoded (.cell edit.start))
  let ictx := Parser.mkInputContext bm.decoded.source bm.file
  let target := ictx.fileMap.toPosition pos
  let mut mapped := false
  for msg in failure.messages.toList do
    if msg.severity matches .error then
      let s ← msg.toString
      if msg.pos.line == target.line && msg.pos.column == target.column &&
          s.contains "missing_progred_bootstrap_probe" then
        IO.FS.writeFile (out / "bad-diagnostic.txt") s
        mapped := true
  check mapped "Lean diagnostic did not map to the exact edited token anchor"
  IO.FS.writeBinFile (out / "original-export.lean") m.decoded.source.toUTF8
  IO.FS.writeBinFile (out / "edited-export.lean") em.decoded.source.toUTF8
  IO.println s!"Verified complete Syntax/source-info for {m.commands.size} commands; {constants.length} normal/direct declarations, type/body/axiom parity; {refs} actual cross-command references; edited semantic false→true; exact diagnostic anchor on invalid identifier."
  IO.FS.writeFile (out / "verified.txt") "true\n"


/-! Scoped-import and local-macro compatibility extension. Keep the exact
same codec and direct compiler; only fixture identity and checks differ. -/

def compatModule : Name := `BootstrapCompat.Consumer
def compatNames : List Name := [
  `BootstrapCompat.Consumer.input, `BootstrapCompat.Consumer.score,
  `BootstrapCompat.Consumer.directNotation, `BootstrapCompat.Consumer.score_law,
  `BootstrapCompat.Consumer.notation_law]

def compareCompatEnvs (normal direct : Environment) : IO Unit := do
  for name in compatNames do
    let a ← constantOf normal name
    let b ← constantOf direct name
    check (a.type == b.type && a.levelParams == b.levelParams &&
      a.value? true == b.value? true) s!"Scoped/macro declaration differs: {name}"
    let ax ← axiomsOf normal name
    let bx ← axiomsOf direct name
    check (ax.all bx.contains && bx.all ax.contains && !bx.contains `sorryAx)
      s!"Scoped/macro axiom set differs: {name}"

unsafe def evaluateNat (env : Environment) (name : Name) : IO Nat := do
  let ictx := Parser.mkInputContext "" "<compatibility-semantic-query>"
  let (value,_) ← commandAction (cmdContext ictx 0) (Command.mkState env {} opts) <|
    Command.liftTermElabM do
      let e ← Term.elabTerm (mkIdent name) (some (mkConst ``Nat))
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      Meta.evalExpr Nat (mkConst ``Nat) e
  return value

def editCompatLiteral (doc : Document) : Except String (Document × TokenEdit) := do
  let mut result := doc
  let mut edits : List TokenEdit := []
  for c in ← commandCells doc do
    let ("command",[p,stx]) ← tagOf (← defnOf doc c) | throw "Malformed compatibility command"
    let (stx,es) ← rewriteAtom "7" "12" stx
    if !es.isEmpty then
      result := {result with cells := result.cells.insert c (tagged "command" [p,stx])}
      edits := edits ++ es
  let [e] := edits | throw "Expected one structural input numeral"
  return (← applyToken result e,e)

unsafe def importCompat (sourcePath outPath : System.FilePath) : IO Unit := do
  let bytes ← IO.FS.readBinFile sourcePath
  let some source := String.fromUTF8? bytes | throw (IO.userError "Invalid UTF-8")
  let (header,commands) ← captureTrusted sourcePath.toString source compatModule
  let doc ← makeDocument sourcePath.toString compatModule source header commands
  writeGid outPath doc
  let decoded ← getOK (decodeDocument (← loadGid outPath))
  assertCommands header commands decoded
  checkByteExport decoded bytes
  IO.println s!"Scoped imports and local macros: complete pre-expansion syntax roundtrip for {commands.size} commands."

unsafe def verifyCompat (sourcePath gidPath out : System.FilePath) : IO Unit := do
  let bytes ← IO.FS.readBinFile sourcePath
  let some source := String.fromUTF8? bytes | throw (IO.userError "Invalid UTF-8")
  let doc ← loadGid gidPath
  let m ← getOK (decodeDocument doc)
  check (m.moduleName == compatModule) "Wrong compatibility module identity"
  checkByteExport m bytes
  let (header,commands) ← captureTrusted m.file source m.moduleName
  assertCommands header commands m
  enableInitializersExecution
  let some normal ← Elab.runFrontend source opts m.file m.moduleName
    | throw (IO.userError "Normal scoped/macro source frontend failed")
  let direct ← compileDecoded m
  reportErrors direct
  check (!direct.messages.hasErrors) "Direct scoped/macro GID compilation failed"
  compareCompatEnvs normal direct.env
  check ((← evaluateNat direct.env `BootstrapCompat.Consumer.input) == 7 &&
    (← evaluateNat direct.env `BootstrapCompat.Consumer.score) == 20 &&
    (← evaluateNat direct.env `BootstrapCompat.Consumer.directNotation) == 15)
    "Original imported notation / nested macro semantics changed"

  let (changed,edit) ← getOK (editCompatLiteral doc)
  let editedPath := out / "Consumer.edited.lean.gid"
  writeGid editedPath changed
  let edited ← loadGid editedPath
  let em ← getOK (decodeDocument edited)
  check (em.decoded.source == source.replace "7" "12") "Unexpected source bytes changed"
  check ((← getOK (commandCells doc)) == (← getOK (commandCells edited)))
    "Compatibility edit replaced command identities"
  check ((← getOK (chunkBytes edited edit.start)) == "12".toUTF8.data.toList)
    "Edited source anchor did not retain its identity/spelling"
  let actual ← compileDecoded em
  reportErrors actual
  check (!actual.messages.hasErrors) "Edited scoped/macro GID did not elaborate"
  check ((← evaluateNat actual.env `BootstrapCompat.Consumer.input) == 12 &&
    (← evaluateNat actual.env `BootstrapCompat.Consumer.score) == 30 &&
    (← evaluateNat actual.env `BootstrapCompat.Consumer.directNotation) == 20)
    "Direct edit did not change actual nested macro and notation semantics"
  enableInitializersExecution
  let some stock ← Elab.runFrontend em.decoded.source opts em.file em.moduleName
    | throw (IO.userError "Edited exported stock source failed")
  compareCompatEnvs stock actual.env
  check ((← evaluateNat stock `BootstrapCompat.Consumer.score) == 30 &&
    (← evaluateNat stock `BootstrapCompat.Consumer.directNotation) == 20)
    "Edited stock semantics did not agree"
  IO.FS.writeBinFile (out / "original-export.lean") m.decoded.source.toUTF8
  IO.FS.writeBinFile (out / "edited-export.lean") em.decoded.source.toUTF8
  IO.FS.writeFile (out / "scoped-macro-verified.txt") "true\n"
  IO.println "Exact imported scoped notation/local macro syntax, five declaration/type/body/axiom checks, structural input 7→12, nested macro score 20→30, direct notation 15→20."

unsafe def compileCompat (inputPath oleanPath : System.FilePath) : IO Unit := do
  check (inputPath.toString.endsWith ".lean.gid") "Expected authoritative .lean.gid"
  check (!(← (inputPath.withExtension "").pathExists)) "Ambiguous authoritative module: both .lean and .lean.gid"
  let m ← getOK (decodeDocument (← loadGid inputPath))
  check (m.moduleName == compatModule) "Wrong compatibility logical module identity"
  let result ← compileDecoded m
  reportErrors result
  check (!result.messages.hasErrors) "GID scoped/macro module did not elaborate"
  Lean.writeModule result.env oleanPath
  IO.println s!"Wrote checked compatibility module {m.moduleName} directly from GID Syntax."

end GidBootstrap

open GidBootstrap
unsafe def main (args : List String) : IO Unit := do
  match args with
  | ["import",sourcePath,outPath,"--trusted"] =>
    enableInitializersExecution
    initSearchPath (← findSysroot) [".lake/build/lib/lean"]
    let bytes ← IO.FS.readBinFile sourcePath
    let some source := String.fromUTF8? bytes | throw (IO.userError "Invalid UTF-8")
    let moduleName : Name := `Progred.Toolpaths
    let (header,commands) ← captureTrusted sourcePath source moduleName
    let doc ← makeDocument sourcePath moduleName source header commands
    writeGid outPath doc
    let reread ← loadGid outPath
    let decoded ← getOK (decodeDocument reread)
    codecControl
    assertCommands header commands decoded
    checkByteExport decoded bytes
    IO.println s!"Imported complete Lean Syntax into authoritative GID, {commands.size} commands."
  | ["verify",sourcePath,gidPath,outPath,"--trusted"] =>
    enableInitializersExecution
    initSearchPath (← findSysroot) [".lake/build/lib/lean"]
    verify sourcePath gidPath outPath
  | ["compile",inputPath,oleanPath,"--trusted"] =>
    enableInitializersExecution
    initSearchPath (← findSysroot) [".lake/build/lib/lean"]
    let input := System.FilePath.mk inputPath
    if inputPath.endsWith ".lean.gid" then
      check (!(← (input.withExtension "").pathExists)) "Ambiguous authoritative module: both .lean and .lean.gid"
      let doc ← loadGid input
      let m ← getOK (decodeDocument doc)
      check (m.moduleName == `Progred.Toolpaths) "Unexpected logical module identity in study"
      let result ← compileDecoded m
      reportErrors result
      check (!result.messages.hasErrors) "GID module did not elaborate"
      Lean.writeModule result.env oleanPath
      IO.println s!"Wrote actual checked module {m.moduleName}; direct syntax path, no text parser."
    else if inputPath.endsWith ".lean" then
      check (!(← (input.addExtension "gid").pathExists)) "Ambiguous authoritative module: both .lean and .lean.gid"
      let source ← IO.FS.readFile input
      enableInitializersExecution
      let some _ ← Elab.runFrontend source opts inputPath `Progred.Toolpaths
          (oleanFileName? := some (System.FilePath.mk oleanPath))
        | throw (IO.userError "Normal Lean source did not elaborate")
      IO.println "Wrote actual checked module Progred.Toolpaths using standard Lean text frontend."
    else throw (IO.userError "Expected .lean or .lean.gid")
  | ["import-compat",sourcePath,gidPath,"--trusted"] =>
    enableInitializersExecution
    initSearchPath (← findSysroot) [".lake/build/lib/lean"]
    importCompat sourcePath gidPath
  | ["verify-compat",sourcePath,gidPath,outPath,"--trusted"] =>
    enableInitializersExecution
    initSearchPath (← findSysroot) [".lake/build/lib/lean"]
    verifyCompat sourcePath gidPath outPath
  | ["compile-compat",gidPath,oleanPath,"--trusted"] =>
    enableInitializersExecution
    initSearchPath (← findSysroot) [".lake/build/lib/lean"]
    compileCompat gidPath oleanPath
  | ["export",gidPath,outPath] =>
    let m ← getOK (decodeDocument (← loadGid gidPath))
    IO.FS.writeBinFile outPath m.decoded.source.toUTF8
  | _ => throw (IO.userError "bootstrap_probe import SOURCE GID --trusted | verify SOURCE GID OUTDIR --trusted | compile SOURCE.lean|SOURCE.lean.gid OLEAN --trusted | import-compat SOURCE GID --trusted | verify-compat SOURCE GID OUTDIR --trusted | compile-compat GID OLEAN --trusted | export GID SOURCE")
