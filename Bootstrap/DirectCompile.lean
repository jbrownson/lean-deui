import Progred.LeanAuthoritative
import Lean.Elab.Frontend
import Lean.Compiler.LCNF.EmitC
import Lean.Linter.PersistentLintLog

/-! Direct native artifact compiler for a graph-authoritative legacy module
in ordinary Lake. This trusted repository build tool is not the native
editor's Open action. The normal compiler takes an explicit logical module,
canonical package authority and build-local byte-identical GID snapshot. -/
open Lean Progred Progred.LeanSyntax Progred.LeanCompile Progred.LeanAuthoritative

namespace Bootstrap.DirectCompile

-- Negative-control fixture only; the normal direct route never uses this.
private def colorsFixture (input : System.FilePath) : IO DecodedModule := do
  check (input.toString.endsWith ".lean.gid") "Expected a compiler GID"
  check (!(← (input.withExtension "").pathExists)) "Competing textual source authority"
  let doc ← loadGid input
  check (LeanData.isAuthoritative doc) "Unsupported compiler graph"
  let m ← getOK (decodeEditor doc)
  check (m.moduleName == `Progred.Colors) "Direct artifact pilot restricted to Progred.Colors"
  validateNumericTokens m
  return m

/-- Restrict path derivation to single ordinary name components. A parsed
module Name must also agree with the complete expected logical name. -/
private def moduleRel (name ext : String) : Except String System.FilePath := do
  let parts := name.splitOn "."
  unless !parts.isEmpty && parts.all (fun p => (simpleIdentifier p).any fun (quoted,_) => !quoted) do
    throw "Unsupported direct module path"
  pure ⟨String.intercalate "/" parts ++ "." ++ ext⟩

private def hasEntry (path : System.FilePath) : BaseIO Bool := do
  return (← path.symlinkMetadata.toBaseIO).isOk

private def authorityPath (expected : String)
    (root authority : System.FilePath) : IO System.FilePath := do
  let root ← IO.FS.realPath root
  let rel ← getOK (moduleRel expected "lean.gid")
  let actual ← IO.FS.realPath authority
  let info ← authority.symlinkMetadata
  check (actual == root / rel && info.type == .file) "Wrong canonical GID module authority"
  check (!(← hasEntry (actual.withExtension ""))) "Competing textual source authority"
  return actual

private structure ValidatedInput where
  doc : Document
  decoded : DecodedModule
  bytes : ByteArray
  authority : System.FilePath
  snapshot : System.FilePath

private def snapshotPath (input : System.FilePath) (expected : String)
    (buildRoot actualAuthority : System.FilePath) (allowAuthority : Bool) : IO System.FilePath := do
  let root ← IO.FS.realPath buildRoot
  let rel ← getOK (moduleRel expected "lean.gid")
  let actual ← IO.FS.realPath input
  let info ← input.symlinkMetadata
  check (info.type == .file && (actual == root / "gid-direct-input" / rel ||
    (allowAuthority && actual == actualAuthority))) "Wrong build-local GID snapshot path"
  return actual

private def validatedInput (input : System.FilePath) (expected : String)
    (root buildRoot authority : System.FilePath) (allowAuthority : Bool := false) : IO ValidatedInput := do
  let actual ← authorityPath expected root authority
  let snapshot ← snapshotPath input expected buildRoot actual allowAuthority
  let bytes ← IO.FS.readBinFile snapshot
  check ((← IO.FS.readBinFile actual) == bytes) "Snapshot differs from canonical GID authority"
  let some text := String.fromUTF8? bytes | throw (IO.userError "Invalid compiler GID UTF-8")
  let doc ← getOK (← GidText.parse text)
  check (LeanData.isAuthoritative doc) "Unsupported compiler graph"
  let m ← getOK (decodeEditor doc)
  check (m.moduleName.toString == expected) "Direct GID logical module does not match Lake target"
  check (m.header.isOfKind ``Parser.Module.header) "Malformed stored header"
  let header : Elab.HeaderSyntax := ⟨m.header⟩
  check (!header.isModule) "Module-system output is not supported by direct GID"
  validateNumericTokens m
  return ⟨doc,m,bytes,actual,snapshot⟩

private def stillCurrent (input : System.FilePath) (expected : String)
    (root buildRoot authority : System.FilePath) (v : ValidatedInput) (allowAuthority : Bool := false) : IO Unit := do
  let actual ← authorityPath expected root authority
  let snapshot ← snapshotPath input expected buildRoot actual allowAuthority
  check (actual == v.authority && snapshot == v.snapshot &&
      (← IO.FS.readBinFile snapshot) == v.bytes && (← IO.FS.readBinFile actual) == v.bytes)
    "Direct GID snapshot or authority changed; retry"

/-- A header miss validates the actual graph and computes its conservative
canonical identity. It is NOT ordinary text source and is never a compiler
input. Re-parsing ensures aliases/format do not drop any graph cells or IDs. -/
private def emitHeader (input : System.FilePath) (expected : String)
    (root buildRoot authority canonical : System.FilePath) : IO Unit := do
  let v ← validatedInput input expected root buildRoot authority
  check (canonical == input.addExtension "canonical.partial" && !(← hasEntry canonical))
    "Expected a fresh canonical GID sibling"
  let text := GidText.writeCompactIds v.doc
  let reread ← getOK (← GidText.parse text)
  check (reread.root == v.doc.root && reread.cells.toList == v.doc.cells.toList)
    "Canonical GID changed graph identity"
  stillCurrent input expected root buildRoot authority v
  IO.FS.writeBinFile canonical text.toUTF8
  let header : Elab.HeaderSyntax := ⟨v.decoded.header⟩
  IO.println (toJson header.toModuleHeader).compress

/-- Explicit native measurement of raw validation versus full canonical
validation on the same actual graph. Never a build fallback. -/
private def measureHeader (input : System.FilePath) (expected : String)
    (root buildRoot authority : System.FilePath) : IO Unit := do
  let start ← IO.monoMsNow
  let v ← validatedInput input expected root buildRoot authority true
  let raw ← IO.monoMsNow
  let text := GidText.writeCompactIds v.doc
  let encoded ← IO.monoMsNow
  let reread ← getOK (← GidText.parse text)
  check (reread.root == v.doc.root && reread.cells.toList == v.doc.cells.toList)
    "Canonical GID changed graph identity"
  stillCurrent input expected root buildRoot authority v true
  let checked ← IO.monoMsNow
  IO.println (Json.mkObj [("module",toJson expected),("rawBytes",toJson v.bytes.size),
    ("canonicalBytes",toJson text.utf8ByteSize),("rawValidationMs",toJson (raw - start)),
    ("serializeMs",toJson (encoded - raw)),("roundtripAndRecheckMs",toJson (checked - encoded))]).compress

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
  let original ← colorsFixture input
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
    (virtualFile : String) (out : System.FilePath) (expected : String)
    (root buildRoot authority : System.FilePath) : IO Unit := do
  let build ← IO.FS.realPath buildRoot
  let some parent := out.parent | throw (IO.userError "Direct output needs a build directory parent")
  let actualParent ← IO.FS.realPath parent
  -- Compare the path below the declared build root to its canonical
  -- counterpart. The root itself may be reached through macOS /var.
  let relative ← if parent == buildRoot then pure "" else
    match parent.toString.dropPrefix? (buildRoot.toString ++ "/") with
    | some r => pure r.toString
    | none => throw (IO.userError "Direct artifacts need a build-relative parent")
  let parts := relative.splitOn "/"
  check (relative.isEmpty || parts.all (fun p => !p.isEmpty && p != "." && p != ".."))
    "Noncanonical direct output path"
  check (actualParent == (if relative.isEmpty then build else build / relative))
    "Direct artifacts must remain inside the build directory"
  check (!(← hasEntry out)) "Output already exists; use a fresh build directory"
  let staged := out.addExtension "partial"
  check (!(← hasEntry staged)) "Partial output already exists"
  let setupRel ← getOK (moduleRel expected "setup.json")
  let actualSetup ← IO.FS.realPath setupPath
  check (actualSetup == build / "ir" / setupRel && (← setupPath.symlinkMetadata).type == .file)
    "Wrong canonical Lake setup path"
  let setupBytes ← IO.FS.readBinFile setupPath
  let v ← validatedInput input expected root buildRoot authority true
  let m := v.decoded
  let leanPath ← getOK (moduleRel expected "lean")
  check (System.FilePath.mk virtualFile == buildRoot / "gid-source" / leanPath &&
    !(← hasEntry ⟨virtualFile⟩)) "Wrong or present virtual Lean source label"
  let setup ← ModuleSetup.load setupPath
  check (setup.name == m.moduleName && setup.name.toString == expected) "Lake setup has wrong module"
  initSearchPath (← findSysroot)
  let compiled ← compileBuildDecoded m {setup, virtualFile}
  if compiled.messages.hasErrors then
    reportBuildErrors m compiled.messages virtualFile v.authority.toString
    throw (IO.userError "Stored Syntax did not elaborate")
  for msg in compiled.messages.toList do
    let description ← msg.toString
    check ((description.splitOn "declaration uses 'sorry'").length == 1)
      "Direct build must not emit a sorry"
    if msg.severity == .warning then IO.eprintln description
  check (!Compiler.compiler.postponeCompile.get compiled.finalOptions)
    "Postponed native code generation not supported by direct GID"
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
  let op ← getOK (moduleRel expected "olean")
  let ip ← getOK (moduleRel expected "ilean")
  let cp ← getOK (moduleRel expected "c")
  IO.FS.createDir staged
  try
    IO.FS.createDirAll ((staged / op).parent.getD staged)
    Lean.writeModule env (staged / op)
    IO.FS.writeFile (staged / ip) (Json.compress (toJson ilean))
    IO.FS.writeBinFile (staged / cp) c.toUTF8
    stillCurrent input expected root buildRoot authority v true
    check ((← IO.FS.realPath setupPath) == actualSetup && (← setupPath.symlinkMetadata).type == .file &&
      (← IO.FS.readBinFile setupPath) == setupBytes) "Lake setup changed during compilation"
    check (!(← hasEntry ⟨virtualFile⟩)) "Text source appeared during compilation"
    check (!(← hasEntry out)) "Output appeared during compilation"
    IO.FS.rename staged out
  catch e =>
    IO.FS.removeDirAll staged
    throw e
  IO.println s!"Direct GID compiler emitted {expected}: olean, ilean and C from {m.commands.size} stored commands"

end Bootstrap.DirectCompile

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | ["--header",input,expected,root,buildRoot,authority,canonical] =>
    Bootstrap.DirectCompile.emitHeader input expected root buildRoot authority canonical
    return 0
  | ["--compile",input,setup,virtualFile,out,expected,root,buildRoot,authority] =>
    Bootstrap.DirectCompile.emitArtifacts input setup virtualFile out expected root buildRoot authority
    return 0
  | ["--measure-header",input,expected,root,buildRoot,authority] =>
    Bootstrap.DirectCompile.measureHeader input expected root buildRoot authority
    return 0
  | ["--diagnostic-fixture",input,out] =>
    Bootstrap.DirectCompile.diagnosticFixture input out
    return 0
  | _ => throw (IO.userError "Direct GID: --header SNAPSHOT MODULE ROOT BUILD AUTHORITY CANONICAL | --compile GID SETUP VIRTUAL FRESH_OUT MODULE ROOT BUILD AUTHORITY | --measure-header GID MODULE ROOT BUILD AUTHORITY | --diagnostic-fixture GID FRESH_OUT")
