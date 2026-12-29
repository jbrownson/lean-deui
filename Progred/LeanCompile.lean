import Progred.LeanSyntax
import Progred.LeanNumeric
import Lean.Language.Lean
import Lean.Compiler.Options

open Lean Progred
open Lean.Elab
open Progred.LeanSyntax
namespace Progred.LeanCompile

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

def requireNoErrors (log : MessageLog) (message : String) : IO Unit := do
  if log.hasErrors then
    for msg in log.toList do IO.eprintln (← msg.toString)
    throw (IO.userError message)

/-- Captured source commands are real Lean parser Syntax, including an
incomplete prefix on failure. Retain only actually resolved local uses;
a failed capture never becomes authoritative merely by being readable. -/
structure SourceCapture where
  header : Syntax
  commands : Array Captured
  refs : List (Nat × Nat) := []
  problem : Option String := none

private def firstError (log : MessageLog) (message : String) : IO String := do
  let detail ← (log.toList.find? (fun m => m.severity == .error)).mapM (·.toString)
  return message ++ (detail.map (fun d => ": " ++ d)).getD ""

private def resolvedUses (ictx : Parser.InputContext) (trees : Array InfoTree) :
    List (Nat × Nat) := Id.run do
  let refs := Server.findModuleRefs ictx.fileMap trees false
  let mut out := #[]
  for (_,info) in refs.toList do
    if let some definition := info.definition then
      if let some dest := definition.stx.getPos? then
        for use in info.usages do
          if let some source := use.stx.getPos? then
            out := out.push (source.byteIdx,dest.byteIdx)
  return out.toList

-- Capture source is an explicitly trusted one-time operation. Dynamic
-- notation introduced by earlier commands is available to the real parser.
-- On failure return the parsed prefix, with exact source handled by the
-- caller; never run the source a second time for a fallback reading view.
unsafe def captureSource (file source : String) (moduleName : Name)
    (readReferences : Bool := false) : IO SourceCapture := do
  let ictx := Parser.mkInputContext source file
  let (header, initialParser, msgs) ← Parser.parseHeader ictx
  if msgs.hasErrors then
    return ⟨header.raw,#[],[],some (← firstError msgs "Source header parsing failed")⟩
  enableInitializersExecution
  let imported : Except String (Environment × MessageLog) ← try
    pure (.ok (← Elab.processHeader header opts msgs ictx (mainModule := moduleName)))
    catch e => pure (.error (toString e))
  let .ok (env,msgs) := imported | return ⟨header.raw,#[],[],some
    (match imported with | .error e => "Source header import failed: " ++ e | _ => "Source header import failed")⟩
  if msgs.hasErrors then
    return ⟨header.raw,#[],[],some (← firstError msgs "Source header import failed")⟩
  let mut ps := initialParser
  let mut state := Command.mkState env msgs opts
  let mut prior : Array Syntax := #[]
  let mut commands : Array Captured := #[]
  let mut trees : Array InfoTree := #[]
  let finish := fun commands trees problem =>
    (⟨header.raw,commands,(if readReferences then resolvedUses ictx trees else []),problem⟩ : SourceCapture)
  repeat
    let scope := state.scopes.head!
    let (stx,next,parseMsgs) := Parser.parseCommand ictx
      {env := state.env, options := scope.opts,
        currNamespace := scope.currNamespace, openDecls := scope.openDecls} ps {}
    let cmd : Captured := ⟨ps.pos,stx⟩
    commands := commands.push cmd
    if parseMsgs.hasErrors then
      return finish commands trees (some (← firstError parseMsgs "Original source failed parsing"))
    try
      state ← step ictx state cmd prior
    catch e => return finish commands trees (some ("Original source failed elaboration during capture: " ++ toString e))
    -- Lean clears InfoState at every top-level command. Retain each
    -- command's genuine trees once; the EOF command alone has no uses.
    if readReferences then trees := trees ++ state.infoState.trees.toArray
    if state.messages.hasErrors then
      return finish commands trees (some (← firstError state.messages "Original source failed elaboration during capture"))
    prior := prior.push stx
    if Parser.isTerminalCommand stx then return finish commands trees none
    if next.pos == ps.pos then
      return finish commands trees (some "Source parser made no progress")
    ps := next
  return finish commands trees none

/-- The strict compiler import API retains its fail-closed contract. The
native editor can additionally use the captured prefix for a visibly
non-authoritative, exact reading snapshot when compilation fails. -/
unsafe def captureTrusted (file source : String) (moduleName : Name) :
    IO (Syntax × Array Captured) := do
  let capture ← captureSource file source moduleName
  if let some problem := capture.problem then throw (IO.userError problem)
  return (capture.header,capture.commands)

/-- Build-only configuration supplied by the ordinary Lake setup file.
The existing editor and trusted Check entry points stay unchanged. -/
structure BuildContext where
  setup : ModuleSetup
  virtualFile : String
  cliOptions : Options := {}

structure Compilation where
  env : Environment
  messages : MessageLog
  trees : Array InfoTree
  /-- Real per-command trees, shared with the aggregate used for references. -/
  commandTrees : Array (Array InfoTree) := #[]
  finalOptions : Options := {}
  commandLints : Array (Option Syntax × MessageLog) := #[]

/-- A quoted name can itself be a dynamic syntax token. Check the real
token table in the current command environment, using Lean's lexer
precedence comparison (Parser.Basic.mkIdResult/isToken). This is a trie
lookup, not a parser call. Only anchored editor identifiers participate. -/
partial def checkIdentifierTokens (tokens : Parser.TokenTable) (source : String)
    (anchors : Std.ExtTreeMap Nat CellId) : Syntax → IO Unit
  | .ident _ raw _ _ => do
    if raw.str == source && raw.toString.startsWith "«" then
      if let some id := anchors.get? raw.startPos.byteIdx then
        if let some token := tokens.matchPrefix source raw.startPos then
          if token.utf8ByteSize ≥ raw.startPos.byteDistance raw.stopPos then
            throw (IO.userError s!"Quoted identifier conflicts with active Lean syntax token at source anchor {id.hex}")
  | .node _ _ args => args.forM (checkIdentifierTokens tokens source anchors)
  | _ => pure ()

/-- Numeric syntax is an actual Lean literal atom. Guard edited spelling
against the real single-number lexer on the complete source context:
e.g. a valid isolated hex token cannot absorb following source digits,
and a bare decimal point cannot absorb a following projection name.
Check only authored markers with exact original positions. -/
private partial def numericTokens (env : Environment) (ctx : Parser.InputContext)
    (anchors : Std.ExtTreeMap Nat CellId) : Syntax → IO Nat
  | .node _ kind args => do
    if kind == numLitKind || kind == scientificLitKind then
      if let [.atom (.original _ start _ stop) text] := args.toList then
        if let some id := anchors.get? start.byteIdx then
          unless LeanNumeric.matchesToken env ctx start stop kind text do
            throw (IO.userError s!"Numeric spelling changes the actual lexical boundary at source anchor {id.hex}")
          return 1
    args.foldlM (fun n x => do return n + (← numericTokens env ctx anchors x)) 0
  | _ => pure 0

/-- Pure source/command semantics remain in the GID. This validator uses
Lean's token lexer only at the authored atomic spans, not the ordinary
source term or command frontend. It runs before any trusted elaboration
and is also available for non-executing exact ordinary source export. -/
def validateNumericTokens (m : DecodedModule) : IO Unit := do
  if m.authoredNumerals.isEmpty then return
  let anchors := m.authoredNumerals.foldl (fun (a : Std.ExtTreeMap Nat CellId) (p,id) => a.insert p id) {}
  check (anchors.size == m.authoredNumerals.length) "Duplicate numeric source anchor"
  let env ← mkEmptyEnvironment
  let ctx := Parser.mkInputContext m.decoded.source m.file (normalizeLineEndings := false)
  let seen ← m.commands.foldlM (fun n cmd => do return n + (← numericTokens env ctx anchors cmd.stx)) 0
  check (seen == anchors.size) "Authorized numeric anchors do not match actual compiler syntax"

/-- Parse precisely one intentionally changed command in the real preceding
    elaboration environment, not its unrelated neighbors. Its terminal
    cursor must still equal the stored next command boundary. -/
private def parseOneChanged (ictx : Parser.InputContext) (state : Command.State)
    (m : DecodedModule) (index : Nat) (cmd : Captured) : IO Captured := do
  let some following := m.commands[index+1]? | throw (IO.userError "No following command boundary")
  let ps ← if index == 0 then do
      let (header,ps,msgs) ← Parser.parseHeader ictx
      requireNoErrors msgs "Cannot verify the original module header"
      check (header.raw.eqWithInfo m.header && ps.pos == cmd.beginPos && !ps.recovering)
        "Changed command lost its original header boundary"
      pure ps
    else pure {pos := cmd.beginPos, recovering := false, hasLeading := false : Parser.ModuleParserState}
  let scope := state.scopes.head!
  let (stx,next,msgs) := Parser.parseCommand ictx
    {env := state.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls} ps {}
  requireNoErrors msgs "Edited equation failed genuine Lean parsing"
  check (!next.recovering && next.pos == following.beginPos && !Parser.isTerminalCommand stx &&
    stx.getKind == cmd.stx.getKind) "Edited equation changed the command boundary or parser category"
  return ⟨cmd.beginPos,stx⟩

-- The normal route still never calls parseHeader/parseCommand. The explicit
-- structural operation is a bounded exception: all commands but the one
-- selected are existing decoded Syntax, and the selected one is parsed in
-- the exact preceding direct elaboration state. One pass executes commands.
private unsafe def compileCore (m : DecodedModule) (edited : Option Nat)
    (validateEdited : Syntax → IO Unit) (build? : Option BuildContext := none) :
    IO (Compilation × Array Captured) := do
  check (!(edited.isSome && build?.isSome)) "Build frontend does not accept a structural parser edit"
  if edited.isNone then validateNumericTokens m
  else check (edited.any (· + 1 < m.commands.size)) "Structural edit needs an active non-terminal command"
  check (m.header.isOfKind ``Parser.Module.header) "GID header has wrong syntax kind"
  let header : HeaderSyntax := ⟨m.header⟩
  let some last := m.commands.back? | throw (IO.userError "No module commands")
  check (last.stx.isOfKind ``Parser.Command.eoi) "Expected actual end-of-input command"
  check (!(m.commands.toList.dropLast.any (fun c => Parser.isTerminalCommand c.stx))) "Early terminal command in GID"
  let file := (build?.map (·.virtualFile)).getD m.file
  let ictx := Parser.mkInputContext m.decoded.source file
  let numericAnchors := m.authoredNumerals.foldl (fun (a : Std.ExtTreeMap Nat CellId) (p,id) => a.insert p id) {}
  let numericEnv ← if edited.isSome && !numericAnchors.isEmpty then some <$> mkEmptyEnvironment else pure none
  if edited.isSome then check (numericAnchors.size == m.authoredNumerals.length) "Duplicate numeric anchor"
  enableInitializersExecution
  let (env,msgs,initialOpts,headerTrees) ← match build? with
    | none => do
      let (env,msgs) ← Elab.processHeader header opts {} ictx (mainModule := m.moduleName)
      pure (env,msgs,opts,(#[] : Array InfoTree))
    | some cfg => do
      let setup := cfg.setup
      check (setup.name == m.moduleName) "Build setup/module identity mismatch"
      -- This first pilot deliberately tests the ordinary legacy module path.
      check (!(setup.isModule || header.isModule)) "Module-system output is not implemented by this pilot"
      let imports := header.imports
      check (setup.imports?.getD imports == imports) "Build setup must agree with stored header imports"
      setup.dynlibs.forM Lean.loadDynlib
      let merged := cfg.cliOptions.mergeBy (fun _ _ hOpt => hOpt) setup.options.toOptions
      let merged := Elab.async.set merged false
      let (env,msgs) ← Elab.processHeaderCore header.startPos imports false merged {} ictx
        (trustLevel := 0) (plugins := setup.plugins) (mainModule := setup.name)
        (package? := setup.package?) (arts := setup.importArts)
        (headerStx? := header) (origHeaderStx? := header)
      requireNoErrors msgs "Direct build header failed"
      let resolved ← Lean.Language.Lean.reparseOptions merged
      check (!Compiler.compiler.postponeCompile.get resolved) "Postponed compilation is not implemented by this pilot"
      -- Match Lean.Language.Lean's actual header import information tree.
      let headerTree := InfoTree.context (.commandCtx {
        env, fileMap := ictx.fileMap, ngen := { namePrefix := `_import }
      }) (InfoTree.node (Info.ofCommandInfo { elaborator := `header, stx := header.raw })
          (header.raw[2].getArgs.toList.map (fun importStx =>
            InfoTree.node (Info.ofCommandInfo { elaborator := `import, stx := importStx }) #[].toPArray'
          )).toPArray')
      pure (env,msgs,resolved,#[headerTree])
  let mut messages := msgs
  let mut state := Command.mkState env msgs initialOpts
  if build?.isSome then state := {state with infoState := {enabled := true}}
  let mut trees : Array InfoTree := headerTrees
  let mut commandTrees : Array (Array InfoTree) := #[]
  let mut commandLints : Array (Option Syntax × MessageLog) := #[(none,msgs)]
  let mut prior : Array Syntax := #[]
  let mut actual : Array Captured := #[]
  let identifiers := m.authoredIdentifiers.foldl (fun (a : Std.ExtTreeMap Nat CellId) (p,id) => a.insert p id) {}
  for (stored,i) in m.commands.toList.zipIdx do
    let cmd ← if edited == some i then do
        requireNoErrors messages "Prior authoritative commands failed before equation editing"
        let parsed ← parseOneChanged ictx state m i stored
        validateEdited parsed.stx
        pure parsed
      else pure stored
    if let some empty := numericEnv then
      let n ← numericTokens empty ictx numericAnchors cmd.stx
      let stop := (m.commands[i+1]?.map (·.beginPos.byteIdx)).getD m.decoded.source.utf8ByteSize
      let expected := (m.authoredNumerals.filter (fun (p,_) => cmd.beginPos.byteIdx ≤ p && p < stop)).length
      check (n == expected) "Edited command changed authorized numeric occurrences"
    unless identifiers.isEmpty do
      checkIdentifierTokens (Parser.getTokenTable state.env) m.decoded.source identifiers cmd.stx
    state ← step ictx state cmd prior
    messages := messages ++ state.messages
    if build?.isSome then commandLints := commandLints.push (some cmd.stx,state.messages)
    let current := state.infoState.trees.toArray
    trees := trees ++ current
    commandTrees := commandTrees.push current
    prior := prior.push cmd.stx
    actual := actual.push cmd
  let compilation : Compilation := {
    env := state.env
    messages := messages
    trees := trees
    commandTrees := commandTrees
    finalOptions := state.scopes[0]!.opts
    commandLints := commandLints
  }
  return (compilation,actual)

/-- The normal direct-Syntax compiler remains parser-free. -/
unsafe def compileDecoded (m : DecodedModule) : IO Compilation := do
  return (← compileCore m none (fun _ => pure ())).1

/-- Ordinary build frontend with a verified Lake setup, still no source parser. -/
unsafe def compileBuildDecoded (m : DecodedModule) (cfg : BuildContext) : IO Compilation := do
  return (← compileCore m none (fun _ => pure ()) (build? := some cfg)).1

/-- Native trusted explicit structural edit: one real parser command,
    then the same direct compiler. Return exactly the Syntax elaborated
    so the edited command can be sealed and roundtripped against it. -/
unsafe def compileEditedCommand (m : DecodedModule) (index : Nat)
    (validate : Syntax → IO Unit) : IO (Compilation × Array Captured) :=
  compileCore m (some index) validate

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



/-- Native direct compiler diagnostics retain the same virtual source paths
and can also identify the source-anchor cell to which an error belongs. -/
def reportMessages (m : DecodedModule) (c : Compilation) : IO Unit := do
  let fmap := FileMap.ofString m.decoded.source
  for message in c.messages.toList do
    IO.eprintln (← message.toString)
    if message.severity matches .error then
      if message.fileName == m.file then
        let pos := (fmap.ofPosition message.pos).byteIdx
        if let some (_,anchor) := m.decoded.anchors.reverse.find? (fun a => a.1 ≤ pos) then
          IO.eprintln s!"  GID source anchor: {anchor.hex}"

end Progred.LeanCompile
