import Progred.GidText.CompactPositions
import Progred.LeanImport
import Progred.LeanAuthoritative.Capture
import Progred.LeanCompilerStore
import Progred.LeanInsertion
import Progred.LeanMixedPlan
import Progred.LeanSidecar

open Lean Progred

namespace Progred.LeanSourceCLI

open Progred.LeanSyntax Progred.LeanCompile Progred.LeanAuthoritative

def freshOutput (output : String) : IO Unit := do
  if ← (System.FilePath.mk output).pathExists then
    throw (IO.userError "Output exists; choose a new filename")

def trustedRoot (flags : List String) : IO (Option System.FilePath) :=
  match flags with
  | ["--trusted"] => pure none
  | ["--trusted","--root",dir] | ["--root",dir,"--trusted"] =>
    pure (some (System.FilePath.mk dir))
  | _ => throw (IO.userError "This operation requires --trusted (and optionally --root DIR for text module identity)")

unsafe def compilerSearch : IO Unit := do
  enableInitializersExecution
  initSearchPath (← findSysroot) [".lake/build/lib/lean"]

/-- The actual stored version distinguishes compiler GID from the legacy
source snapshot. An unknown compiler encoding never falls back to
reparsing its spelling as a source snapshot. -/
def compilerDocument (doc : Document) : IO (Option (Document × DecodedModule)) := do
  match LeanData.compilerGraphVersion? doc with
  | none =>
    if doc.root.any (fun r => (r.field? LeanData.compilerGraphVersionField).isSome) then
      throw (IO.userError "Malformed authoritative Lean graph version")
    else return none
  | some "Lean4.34/EditorSyntax1" | some "Lean4.34/EditorSyntax2" =>
    return some (← getOK (decodeEditorWithCompiler doc))
  | some v => throw (IO.userError s!"Unsupported authoritative Lean graph schema: {v}")

unsafe def importAuthoritative (input output : String) (flags : List String) : IO UInt32 := do
  let (flags,sidecar) ← getOK (LeanSidecar.takeSidecar flags)
  let compact := flags.contains "--compact"
  let rootDir ← trustedRoot (flags.filter (· != "--compact"))
  unless input.endsWith ".lean" && output.endsWith ".lean.gid" do
    throw (IO.userError "Import-authoritative expects INPUT.lean OUTPUT.lean.gid")
  freshOutput output
  compilerSearch
  if let some sidecarFile := sidecar then
    return ← LeanSidecar.restore input output rootDir sidecarFile compact
  let path := System.FilePath.mk input
  let moduleName ← moduleNameOfFileName path rootDir
  let bytes ← IO.FS.readBinFile path
  let some source := String.fromUTF8? bytes | throw (IO.userError "Source is not valid UTF-8")
  let (header,commands) ← captureTrusted input source moduleName
  let complete ← makeDocument input moduleName source header commands
  let editor ← getOK (toEditor complete)
  -- Validate actual serialized graph before writing the requested output.
  let gid := if compact then GidText.writeCompact editor Builtin.library else GidText.write editor Builtin.library
  let back ← getOK (← GidText.parse gid)
  let decoded ← getOK (decodeEditor back)
  assertCommands header commands decoded
  checkByteExport decoded bytes
  let ids ← getOK (editableAnchors (← getOK (rootOf back)))
  let mut names := 0
  for id in ids do
    let (mode,_) ← getOK (tagOf (← getOK (fieldOf (← getOK (defnOf back id)) modeKey)))
    if mode == "identifier" then names := names + 1
  IO.FS.writeFile output gid
  IO.println s!"Imported authoritative module {moduleName}: {commands.size} complete Syntax commands, {ids.length-names} editable numeric tokens, {names} editable identifier tokens, exact bytes verified."
  IO.println "Open from Progred’s File menu; checked compilation requires progred_lean check or compile --trusted."
  let order ← getOK (fieldOf (← getOK (rootOf back)) chunksKey)
  let orderItems ← getOK (listOf (← getOK (fieldOf order Kinds.sectionBody)))
  if orderItems.length == 2 then
    IO.println "The original trailing value declaration can be removed as an ordinary notebook entry (Select Parent, then Backspace)."
  IO.println "The .lean input is not changed. Remove/select it separately before using .lean.gid as sole compile authority."
  return 0

/-- Explicit lossless graph-format conversion. Do not check or elaborate
Lean source merely to choose compact GID text. -/
def compactSource (input output : String) : IO UInt32 := do
  unless input.endsWith ".gid" && output.endsWith ".gid" do
    throw (IO.userError "Compact expects INPUT.gid OUTPUT.gid")
  freshOutput output
  let doc ← loadGid input
  let compact := GidText.writeCompact doc Builtin.library
  IO.FS.writeFile output compact
  IO.println s!"Wrote compact GID {output}: {compact.utf8ByteSize} bytes, unchanged graph."
  return 0

/-- Nonexecuting, explicit conversion to the same compact GID grammar
    with a bounded set of frequent ID aliases. Existing source and graph
    remain untouched; the input may use either former representation. -/
def compactSelective (input output : String) (implicitPositions : Bool := false) : IO UInt32 := do
  unless input.endsWith ".gid" && output.endsWith ".gid" do
    throw (IO.userError "Compact-selective expects INPUT.gid OUTPUT.gid")
  freshOutput output
  let doc ← loadGid input
  let text := if implicitPositions then GidText.CompactPositions.writeImplicitPositions doc
    else GidText.writeCompactSelective doc
  let back ← getOK (← GidText.parse text)
  check (equal back.root doc.root && back.cells.toList == doc.cells.toList)
    "Selective compact GID changed cell identities or values"
  IO.FS.writeFile output text
  if implicitPositions then
    IO.println s!"Wrote selective compact GID with implicit canonical positions {output}: {text.utf8ByteSize} bytes; exact graph verified, unchanged input."
  else
    IO.println s!"Wrote selective compact GID {output}: {text.utf8ByteSize} bytes; exact graph verified, unchanged input."
  return 0

/-- Explicit migration of an already authoritative V1 graph, without
    opening ordinary source or invoking Lean elaboration. The destination
    is a separate new file, and every original source/command identity
    remains the same. -/
def detachCompiler (input output : String) : IO UInt32 := do
  unless input.endsWith ".lean.gid" && output.endsWith ".lean.gid" do
    throw (IO.userError "Detach-compiler expects INPUT.lean.gid OUTPUT.lean.gid")
  freshOutput output
  let inputDoc ← loadGid input
  let before ← getOK (decodeEditor inputDoc)
  let result ← LeanCompilerStore.detach inputDoc
  let encoded := GidText.writeCompactIds result.graph
  let reread ← getOK (← GidText.parse encoded)
  check (equal reread.root result.graph.root && reread.cells.toList == result.graph.cells.toList)
    "Detached transport changed stored graph identities or values"
  let after ← getOK (decodeEditor reread)
  assertCommands before.header before.commands after
  checkByteExport after before.decoded.source.toUTF8
  check (before.moduleName == after.moduleName && before.file == after.file &&
    before.decoded.anchors == after.decoded.anchors &&
    before.authoredIdentifiers == after.authoredIdentifiers &&
    before.authoredNumerals == after.authoredNumerals)
    "Detached graph changed module or source identities"
  IO.FS.writeFile output encoded
  IO.println s!"Detached {result.compilerCells.length} complete compiler Syntax values into ordinary referenced GID cells; exact source, Syntax, and original identities preserved. Input unchanged."
  return 0

/-- A typed append (not source text) checks the existing and resulting
authoritative module before writing a separate graph. -/
unsafe def appendNat (input output name mode argument : String) (flags : List String) : IO UInt32 := do
  let compact := flags.contains "--compact"
  unless flags.filter (· != "--compact") == ["--trusted"] do
    throw (IO.userError "Append-nat requires --trusted (and optional --compact)")
  unless input.endsWith ".lean.gid" && output.endsWith ".lean.gid" do
    throw (IO.userError "Append-nat expects INPUT.lean.gid OUTPUT.lean.gid")
  freshOutput output
  compilerSearch
  let body ← match mode with
    | "numeral" =>
      unless natural argument do throw (IO.userError "Expected a supported decimal natural")
      let some n := argument.toNat? | throw (IO.userError "Invalid natural")
      pure (LeanInsertion.TailNatBody.numeral n)
    | "succ" => pure (LeanInsertion.TailNatBody.successor argument)
    | _ => throw (IO.userError "Expected append-nat mode numeral or succ")
  let doc ← loadGid input
  let result ← LeanInsertion.appendNatDeclaration doc ⟨name,body⟩
  let gid := if compact then GidText.writeCompact result.document Builtin.library else
    GidText.write result.document Builtin.library
  let back ← getOK (← GidText.parse gid)
  check (equal back.root result.document.root && back.cells.toList == result.document.cells.toList)
    "Serialized insertion graph changed identities or values"
  IO.FS.writeFile output gid
  IO.println s!"Inserted checked ordinary Nat declaration «{name}» into authoritative GID {output}; no source parser."
  IO.println "The existing input graph is unchanged. The new trailing declaration may be removed as an ordinary notebook entry."
  return 0

def exportSource (input output : String) : IO UInt32 := do
  freshOutput output
  let doc ← loadGid input
  match ← compilerDocument doc with
  | some (_,m) =>
    validateNumericTokens m
    IO.FS.writeBinFile output m.decoded.source.toUTF8
    IO.println s!"Exported authoritative graph {m.moduleName}: {m.decoded.source.utf8ByteSize} exact source bytes."
  | none =>
    let bytes ← getOK (LeanData.exportBytes doc)
    IO.FS.writeBinFile output ⟨bytes.toArray⟩
    IO.println s!"Exported {bytes.length} exact source bytes from imported snapshot."
  return 0

unsafe def checkSource (input : String) : IO UInt32 := do
  let doc ← loadGid input
  compilerSearch
  match ← compilerDocument doc with
  | some (normalized,m) =>
    let c ← compileDecoded m
    reportMessages m c
    if c.messages.hasErrors then
      IO.eprintln "Authoritative graph did not elaborate."
      return 1
    let refs ← countAnchoredRefs normalized m c
    IO.println s!"Authoritative GID {m.moduleName} elaborates directly: {m.commands.size} Syntax commands, {refs} resolved cross-command references. No source reparse."
    return 0
  | none =>
    let bytes ← getOK (LeanData.exportBytes doc)
    let result ← LeanImport.importSource (System.FilePath.mk input) ⟨bytes.toArray⟩ true
    for msg in result.diagnostics do IO.eprintln msg
    if result.hasErrors then
      IO.eprintln "Imported snapshot's exported text does not elaborate."
      return 1
    IO.println s!"Imported snapshot's exported text elaborates: {result.blocks.length} blocks, {result.refs.length} resolved reference occurrences (normal text frontend)."
    return 0

unsafe def compileSource (input output : String) (flags : List String) : IO UInt32 := do
  let rootDir ← trustedRoot flags
  let inPath := System.FilePath.mk input
  let outPath := System.FilePath.mk output
  unless output.endsWith ".olean" do throw (IO.userError "Compile output must end in .olean")
  freshOutput output
  compilerSearch
  if input.endsWith ".lean.gid" then
    unless rootDir.isNone do
      throw (IO.userError "A GID already stores its logical module identity; --root applies to ordinary .lean inputs")
    if ← (inPath.withExtension "").pathExists then
      throw (IO.userError "Ambiguous authoritative module: both .lean and .lean.gid")
    let doc ← loadGid inPath
    let some (_,m) ← compilerDocument doc
      | throw (IO.userError "Imported source snapshots are not compiler graphs; use import-authoritative")
    let c ← compileDecoded m
    reportMessages m c
    if c.messages.hasErrors then return 1
    Lean.writeModule c.env outPath
    IO.println s!"Wrote {output}: actual checked module {m.moduleName}, direct GID frontend (no source parser)."
    return 0
  else if input.endsWith ".lean" then
    if ← (inPath.addExtension "gid").pathExists then
      throw (IO.userError "Ambiguous authoritative module: both .lean and .lean.gid")
    let moduleName ← moduleNameOfFileName inPath rootDir
    let source ← IO.FS.readFile inPath
    enableInitializersExecution
    let result ← Elab.runFrontend source opts input moduleName (oleanFileName? := some outPath)
    if result.isNone then return 1
    IO.println s!"Wrote {output}: module {moduleName}, ordinary Lean source frontend."
    return 0
  else throw (IO.userError "Compile input must end in .lean or .lean.gid")

end Progred.LeanSourceCLI

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | "import" :: input :: output :: flags =>
    -- The original snapshot mode remains available, parser-only by default.
    Progred.LeanSourceCLI.freshOutput output
    Progred.LeanSourceCLI.compilerSearch
    let path : System.FilePath := input
    let bytes ← IO.FS.readBinFile path
    let result ← LeanImport.importSource path bytes (flags.contains "--elaborate")
    let doc ← LeanImport.asDocument input result
    let .ok restored := LeanData.exportBytes doc | throw (IO.userError "Source graph export failed")
    if restored != bytes.data.toList then throw (IO.userError "Source graph did not roundtrip")
    let gid := if flags.contains "--compact" then GidText.writeCompact doc Builtin.library else GidText.write doc Builtin.library
    IO.FS.writeFile output gid
    IO.println s!"Imported {result.blocks.length} structured source blocks; exact byte roundtrip verified."
    IO.println s!"{result.recoveredRegions} raw recovery blocks; {result.diagnostics.length} parser/elaboration messages; {result.refs.length} resolved reference occurrences."
    for msg in result.diagnostics.take 10 do IO.eprintln msg
    return 0
  | "import-authoritative" :: input :: output :: flags =>
    Progred.LeanSourceCLI.importAuthoritative input output flags
  | ["export", input, output] =>
    Progred.LeanSourceCLI.exportSource input output
  | ["export", input, output, "--sidecar", sidecarFile] =>
    Progred.LeanSidecar.exportPair input output sidecarFile
  | ["compact", input, output] =>
    Progred.LeanSourceCLI.compactSource input output
  | ["compact-selective", input, output] =>
    Progred.LeanSourceCLI.compactSelective input output
  | ["compact-selective", input, output, "--implicit-positions"] =>
    Progred.LeanSourceCLI.compactSelective input output true
  | ["detach-compiler", input, output] =>
    Progred.LeanSourceCLI.detachCompiler input output
  | "append-nat" :: input :: output :: name :: mode :: argument :: flags =>
    Progred.LeanSourceCLI.appendNat input output name mode argument flags
  | ["check", input, "--trusted"] =>
    Progred.LeanSourceCLI.checkSource input
  | "mixed-plan" :: root :: external :: "--trusted" :: inputs =>
    Progred.LeanMixedPlan.run root external inputs
  | "compile" :: input :: output :: flags =>
    Progred.LeanSourceCLI.compileSource input output flags
  | _ =>
    IO.eprintln "Usage:"
    IO.eprintln "  progred_lean import INPUT.lean OUTPUT.gid [--elaborate] [--compact]  (snapshot)"
    IO.eprintln "  progred_lean import-authoritative INPUT.lean OUTPUT.lean.gid --trusted [--root DIR] [--compact] [--sidecar META.progred-meta.gid]"
    IO.eprintln "  progred_lean export INPUT.gid OUTPUT.lean"
    IO.eprintln "  progred_lean export INPUT.lean.gid OUTPUT.lean --sidecar META.progred-meta.gid"
    IO.eprintln "  progred_lean compact INPUT.gid OUTPUT.gid"
    IO.eprintln "  progred_lean compact-selective INPUT.gid OUTPUT.gid [--implicit-positions]"
    IO.eprintln "  progred_lean detach-compiler INPUT.lean.gid OUTPUT.lean.gid"
    IO.eprintln "  progred_lean append-nat INPUT.lean.gid OUTPUT.lean.gid NAME numeral|succ VALUE|REFERENCE --trusted [--compact]"
    IO.eprintln "  progred_lean check INPUT.gid --trusted"
    IO.eprintln "  progred_lean mixed-plan ROOT EXTERNAL --trusted INPUT.lean|INPUT.lean.gid ..."
    IO.eprintln "  progred_lean compile INPUT.lean|INPUT.lean.gid OUTPUT.olean --trusted [--root DIR]"
    return 2
