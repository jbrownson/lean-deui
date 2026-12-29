import Progred.LeanAuthoritative
import Lean.Elab.Frontend
import Lean.Compiler.LCNF.EmitC
import Lean.Linter.PersistentLintLog

/-! Isolated native artifact pilot for the already graph-authoritative
Colors module. This is not the native editor's Open action, and it does
not replace Lake's stock compilation facet yet. -/
open Lean Progred Progred.LeanSyntax Progred.LeanCompile Progred.LeanAuthoritative

namespace Bootstrap.DirectCompile

private def colors (input : System.FilePath) : IO DecodedModule := do
  check (input.toString.endsWith ".lean.gid") "Expected a compiler GID"
  check (!(← (input.withExtension "").pathExists)) "Competing textual source authority"
  let doc ← loadGid input
  check (LeanData.isAuthoritative doc) "Unsupported compiler graph"
  let m ← getOK (decodeEditor doc)
  check (m.moduleName == `Progred.Colors) "Direct artifact pilot restricted to Progred.Colors"
  validateNumericTokens m
  return m

private def emitHeader (input : System.FilePath) : IO Unit := do
  let m ← colors input
  check (m.header.isOfKind ``Parser.Module.header) "Malformed stored header"
  let header : Elab.HeaderSyntax := ⟨m.header⟩
  IO.println (toJson header.toModuleHeader).compress

-- Preserve the compiler's virtual source name for artifact identity.
-- Only display copies of diagnostics are relabeled. Their positions are
-- decoded Lean source coordinates, NOT serialized GID line numbers.
private def reportBuildErrors (m : DecodedModule) (log : MessageLog)
    (virtualFile authority : String) : IO Unit := do
  let fmap := FileMap.ofString m.decoded.source
  for message in log.toList do
    if message.fileName == virtualFile then
      IO.eprintln (← Lean.Message.toString ({message with fileName := authority} : Message) (includeEndPos := true))
      if message.severity == .error then
        let start := (fmap.ofPosition message.pos).byteIdx
        let finish := message.endPos.map (fun p => (fmap.ofPosition p).byteIdx)
        -- Only a nonempty adjacent anchor interval owns this exact start.
        -- Retired/empty anchors cannot win at collapsed boundaries.
        if let some ((_,id),_) := (m.decoded.anchors.zip (m.decoded.anchors.drop 1)).find?
            (fun ((a,_),(b,_)) => a ≤ start && start < b) then
          IO.eprintln s!"  GID source anchor: {id.hex}"
          match finish with
          | some stop => IO.eprintln s!"  GID decoded Lean byte range: {start}-{stop} (not serialized GID offsets)"
          | none => IO.eprintln s!"  GID decoded Lean byte point: {start} (not serialized GID offset)"
    else
      IO.eprintln (← message.toString (includeEndPos := true))

-- A graph-only negative fixture changes the first supported UInt32 type
-- occurrence into an unbound quoted identifier, preserving source anchors.
private def diagnosticFixture (input out : System.FilePath) : IO Unit := do
  check (!(← out.pathExists)) "Diagnostic fixture output already exists"
  let original ← colors input
  let doc ← loadGid input
  let paths ← getOK (editablePaths doc)
  let some (id,_,path) := paths.find? (fun (_,_,p) =>
      (doc.find? [] p).bind Value.text? == some "UInt32")
    | throw (IO.userError "Expected a supported UInt32 type anchor")
  let replacement := "«__progred_direct_missing_type»"
  let some changed := doc.set path (.text replacement)
    | throw (IO.userError "Missing diagnostic fixture graph field")
  let encoded := GidText.writeCompactIds changed
  let reread ← getOK (← GidText.parse encoded)
  let result ← getOK (decodeEditor reread)
  check (result.decoded.anchors.map Prod.snd == original.decoded.anchors.map Prod.snd)
    "Diagnostic fixture changed source identity"
  let some (start,_) := result.decoded.anchors.find? (fun (_,anchor) => anchor == id)
    | throw (IO.userError "Missing fixture anchor after graph roundtrip")
  let some (oldStart,_) := original.decoded.anchors.find? (fun (_,anchor) => anchor == id)
    | throw (IO.userError "Missing original fixture anchor")
  let oldBytes := original.decoded.source.toUTF8
  let expected := (oldBytes.extract 0 oldStart).data ++ replacement.toUTF8.data ++
    (oldBytes.extract (oldStart + "UInt32".utf8ByteSize) oldBytes.size).data
  check (result.decoded.source.toUTF8.data == expected) "Diagnostic fixture changed another source occurrence"
  -- Lean's autoImplicit accepts the unknown type as a parameter, so
  -- elaboration fails at its dependent OfNat constraint, not at the
  -- edited type token. Independently locate the genuine numeral's
  -- source-backed field and exact span in the reread authored graph.
  let numberPaths ← getOK (editablePaths reread)
  let numeralCandidates := numberPaths.filter (fun (_,_,p) =>
    (reread.find? [] p).bind Value.text? == some "0xFCFBF8")
  let [(numberId,_,_)] := numeralCandidates
    | throw (IO.userError "Expected exactly one paper numeral source anchor")
  let some ((numberStart,_),(numberStop,_)) :=
      (result.decoded.anchors.zip (result.decoded.anchors.drop 1)).find?
        (fun ((_,a),_) => a == numberId)
    | throw (IO.userError "Missing paper numeral source span")
  check (numberId != id && start < numberStart &&
    (result.decoded.source.toUTF8.extract numberStart numberStop).data == "0xFCFBF8".toUTF8.data)
    "Paper numeral fixture did not retain exact dependent occurrence"
  let fmap := FileMap.ofString result.decoded.source
  let fromPos := fmap.toPosition ⟨numberStart⟩
  let toPos := fmap.toPosition ⟨numberStop⟩
  IO.FS.writeFile out encoded
  IO.println s!"{numberId.hex} {fromPos.line}:{fromPos.column}-{toPos.line}:{toPos.column} {numberStart}-{numberStop}"

private unsafe def emitArtifacts (input setupPath : System.FilePath)
    (virtualFile authority : String) (out : System.FilePath) : IO Unit := do
  check (!(← out.pathExists)) "Output already exists; use a fresh build directory"
  let staged := out.addExtension "partial"
  check (!(← staged.pathExists)) "Partial output already exists"
  let graphBytes ← IO.FS.readBinFile input
  let setupBytes ← IO.FS.readBinFile setupPath
  let m ← colors input
  let setup ← ModuleSetup.load setupPath
  check (setup.name == m.moduleName) "Lake setup has wrong module"
  initSearchPath (← findSysroot)
  let compiled ← compileBuildDecoded m {setup, virtualFile}
  if compiled.messages.hasErrors then
    reportBuildErrors m compiled.messages virtualFile authority
    throw (IO.userError "Stored Syntax did not elaborate")
  for msg in compiled.messages.toList do
    let description ← msg.toString
    check ((description.splitOn "declaration uses 'sorry'").length == 1)
      "Direct build must not emit a sorry"
    if msg.severity == .warning then IO.eprintln description
  check (!Compiler.compiler.postponeCompile.get compiled.finalOptions)
    "Postponed native code generation not supported by this pilot"
  let fileMap := (Parser.mkInputContext m.decoded.source virtualFile).fileMap
  let header : Elab.HeaderSyntax := ⟨m.header⟩
  -- Same persistent lint information, module serializer and reference format
  -- as Lean.Elab.runFrontend, with synchronous command elaboration.
  let env ← Linter.recordLints fileMap compiled.env compiled.commandLints
  let refs := Server.findModuleRefs fileMap compiled.trees (localVars := false)
  let (moduleRefs,decls) ← refs.toLspModuleRefs
  let ilean : Server.Ilean := {
    module := m.moduleName
    directImports := Server.collectImports header
    references := moduleRefs
    decls := decls
  }
  -- C emission is exactly the pinned Lean shell's compiler backend.
  let c ← Compiler.LCNF.emitC m.moduleName
    |>.toIO' {fileName := virtualFile, fileMap := default} {env := compiled.env}
  -- No outputs were written before elaboration and code generation succeeded.
  IO.FS.createDir staged
  try
    IO.FS.createDir (staged / "Progred")
    Lean.writeModule env (staged / "Progred" / "Colors.olean")
    IO.FS.writeFile (staged / "Progred" / "Colors.ilean") (Json.compress (toJson ilean))
    IO.FS.writeBinFile (staged / "Colors.c") c.toUTF8
    check ((← IO.FS.readBinFile input) == graphBytes) "Graph changed during compilation"
    check ((← IO.FS.readBinFile setupPath) == setupBytes) "Lake setup changed during compilation"
    check (!(← (input.withExtension "").pathExists)) "Text authority appeared during compilation"
    check (!(← out.pathExists)) "Output appeared during compilation"
    IO.FS.rename staged out
  catch e =>
    IO.FS.removeDirAll staged
    throw e
  IO.println s!"Direct Colors compiler emitted olean, ilean and C from {m.commands.size} stored commands"

end Bootstrap.DirectCompile

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | ["--header",input] => Bootstrap.DirectCompile.emitHeader input; return 0
  | ["--compile",input,setup,virtualFile,out] =>
    Bootstrap.DirectCompile.emitArtifacts input setup virtualFile input out
    return 0
  | ["--compile",input,setup,virtualFile,out,authority] =>
    Bootstrap.DirectCompile.emitArtifacts input setup virtualFile authority out
    return 0
  | ["--diagnostic-fixture",input,out] =>
    Bootstrap.DirectCompile.diagnosticFixture input out
    return 0
  | _ => throw (IO.userError "Direct pilot: --header GID | --compile GID SETUP VIRTUAL_SOURCE_NAME FRESH_OUT [AUTHORITY] | --diagnostic-fixture GID FRESH_OUT")
