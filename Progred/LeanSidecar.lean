import Progred.LeanAuthoritative
import Progred.Builtin

/-! Optional sidecar for clean ordinary Lean interchange. The sidecar is
the complete stored GID graph, not a table of guessed byte positions.
Restore is explicit, source-authoritative and conservative: fresh
ordinary capture must agree with all decoded Syntax and source information. -/

open Lean Progred
open Progred.LeanSyntax Progred.LeanCompile Progred.LeanAuthoritative
namespace Progred.LeanSidecar

def suffix := ".progred-meta.gid"

def sidecarPath (path : String) : IO Unit :=
  check (path.endsWith suffix) s!"Sidecar must end in {suffix}, not .lean.gid"

def takeSidecar : List String → Except String (List String × Option String)
  | [] => pure ([],none)
  | "--sidecar" :: path :: rest => do
    if path.startsWith "--" then throw "Expected a sidecar path"
    let (flags,other) ← takeSidecar rest
    unless other.isNone do throw "Choose exactly one sidecar"
    return (flags,some path)
  | ["--sidecar"] => throw "Expected a sidecar path"
  | flag :: rest => do
    let (flags,sidecar) ← takeSidecar rest
    return (flag :: flags,sidecar)

def readGraph (path : System.FilePath) : IO (ByteArray × Document × DecodedModule) := do
  let raw ← IO.FS.readBinFile path
  let some text := String.fromUTF8? raw | throw (IO.userError "Sidecar graph is not valid UTF-8")
  let graph ← getOK (← GidText.parse text)
  check (LeanData.isAuthoritative graph)
    "Sidecar requires the current authoritative compiler graph, not a source snapshot"
  let module_ ← getOK (decodeEditor graph)
  validateNumericTokens module_
  return (raw,graph,module_)

def requireFresh (path : String) : IO Unit := do
  check (!(← (System.FilePath.mk path).pathExists)) "Output exists; choose a new filename"

/-- Source is exactly the normal plain export. Copies the original graph
transport verbatim; no special text comments or hidden source authority. -/
def exportPair (input output sidecarFile : String) : IO UInt32 := do
  check (input.endsWith ".lean.gid" && output.endsWith ".lean")
    "Sidecar export expects INPUT.lean.gid OUTPUT.lean"
  sidecarPath sidecarFile
  requireFresh output
  requireFresh sidecarFile
  let (raw,_,m) ← readGraph input
  -- Both outputs are explicit new files. If the second write fails,
  -- remove only the first file created by this operation.
  IO.FS.writeBinFile sidecarFile raw
  try
    IO.FS.writeBinFile output m.decoded.source.toUTF8
  catch e =>
    IO.FS.removeFile sidecarFile
    throw e
  IO.println s!"Exported {m.moduleName}: {m.decoded.source.utf8ByteSize} exact ordinary Lean source bytes and an optional complete GID sidecar."
  return 0

/-- Stock re-capture is an explicit import validation step, not a GID
compiler path. No sidecar is trusted merely because its bytes or its
noncryptographic editor guards agree. A differing virtual source filename
can change filename-dependent Lean code even if Syntax is identical. -/
unsafe def validate (input : String) (root : Option System.FilePath)
    (sidecarFile : String) : IO (ByteArray × Document × DecodedModule) := do
  sidecarPath sidecarFile
  let (raw,graph,m) ← readGraph sidecarFile
  let sourceBytes ← IO.FS.readBinFile input
  let some source := String.fromUTF8? sourceBytes | throw (IO.userError "Ordinary Lean source is not valid UTF-8")
  let name ← moduleNameOfFileName input root
  check (m.moduleName == name) "Sidecar logical module differs from ordinary source"
  check (m.file == input)
    "Sidecar virtual source filename differs; use the original project-relative filename or import fresh"
  check (m.decoded.source.toUTF8.data == sourceBytes.data) "Ordinary source bytes changed since this sidecar"
  let (header,commands) ← captureTrusted input source name
  assertCommands header commands m
  -- The ordinary capture checks Lean elaboration; also check the direct
  -- authoritative route, including its stricter authored-token guards.
  let checked ← compileDecoded m
  requireNoErrors checked.messages "Sidecar's direct compiler graph does not elaborate"
  return (raw,graph,m)

unsafe def restore (input output : String) (root : Option System.FilePath)
    (sidecarFile : String) (compact : Bool) : IO UInt32 := do
  check (input.endsWith ".lean" && output.endsWith ".lean.gid")
    "Sidecar import expects INPUT.lean OUTPUT.lean.gid"
  requireFresh output
  let (raw,graph,m) ← try validate input root sidecarFile catch e =>
    throw (IO.userError s!"Sidecar rejected: {e}. No graph was restored; omit --sidecar to import fresh with new identities.")
  let bytes := if compact then (GidText.writeCompact graph Builtin.library).toUTF8 else raw
  let some text := String.fromUTF8? bytes | throw (IO.userError "Invalid restored graph transport")
  let parsed ← getOK (← GidText.parse text)
  check (equal parsed.root graph.root && parsed.cells.toList == graph.cells.toList)
    "Restored sidecar transport changed graph identities or metadata"
  IO.FS.writeBinFile output bytes
  IO.println s!"Restored {m.moduleName}: exact source, full Lean Syntax and all GID graph identities/metadata verified."
  return 0

end Progred.LeanSidecar
