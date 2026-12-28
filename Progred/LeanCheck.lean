import Progred.LeanAuthoritative
import Progred.CheckReport
import Progred.LeanGoals
import Progred.LeanTermContext

/-! Read-only direct compiler check of an authoritative editor graph.
This intentionally does not accept snapshot/text import, produce a module
artifact, mutate document/history, or enable trust in the UI. Run only in
the explicitly trusted native compiler context chosen by the caller. -/
open Lean Progred
open Progred.LeanSyntax Progred.LeanCompile Progred.LeanAuthoritative
namespace Progred.LeanCheck

private structure Region where
  start : Nat
  stop : Nat
  owner : CellId
  anchor : CellId
  editable : Bool

/-- Associate exact active source chunks with their stored command cells.
Retained deletion tombstones are not active occurrences. No command is
inferred from a heading, rendered text or a previous compiled document. -/
private def regions (doc : Document) (m : DecodedModule) : Except String (Array Region) := do
  let plan ← sourcePlan doc
  let editable ← activeEditableAnchors doc
  let edits := (editable.foldl (fun s c => s.insert c) ({} : Std.HashSet CellId))
  let positions := m.decoded.anchors.foldl (fun s (p,c) => s.insert c p) ({} : Std.HashMap CellId Nat)
  let source := m.decoded.source.toUTF8
  let mut result := #[]
  for command in plan.activeEntries do
    let chunks ← collectChunks (← blockPieceValue (← defnOf doc command))
    for chunk in chunks do
      let some start := positions[chunk.anchor]? | throw "Active diagnostic anchor has no source position"
      let stop := start + chunk.raw.length
      unless stop ≤ source.size && (source.extract start stop).data.toList == chunk.raw do
        throw "Active diagnostic source chunk does not match decoded bytes"
      if start < stop then
        result := result.push ⟨start,stop,command,chunk.anchor,edits.contains chunk.anchor⟩
  return result

/-- Exact current file-position roundtrip prevents FileMap's out-of-range
clamping from yielding a plausible but wrong source occurrence. EOF,
foreign-file and ambiguous zero-width locations are left unanchored.
Only the start of an active editable chunk gets a token anchor. The
containing active command is adequate for other valid source positions. -/
private def target (m : DecodedModule) (rs : Array Region) (fmap : FileMap)
    (message : Message) : Option (CellId × Option CellId) := do
  guard (message.fileName == m.file && message.pos.line > 0)
  let offset := fmap.ofPosition message.pos
  guard (offset.byteIdx < m.decoded.source.utf8ByteSize && fmap.toPosition offset == message.pos)
  let found := rs.filter (fun r => r.start ≤ offset.byteIdx && offset.byteIdx < r.stop)
  guard (found.size == 1)
  let region ← found[0]?
  return (region.owner, if region.editable && region.start == offset.byteIdx then some region.anchor else none)

private def severity : MessageSeverity → CheckSeverity
  | .information => .information
  | .warning => .warning
  | .error => .error

private def position (p : Lean.Position) : CheckPosition := ⟨p.line,p.column⟩

private def diagnostic (m : DecodedModule) (rs : Array Region) (fmap : FileMap)
    (message : Message) : IO CheckDiagnostic := do
  let formatted ← message.data.toString
  let text := if message.caption.isEmpty then formatted else message.caption ++ ":\n" ++ formatted
  let short := (text.take CheckReport.maxText).toString
  let range := if message.fileName.length ≤ CheckReport.maxText then
    some ⟨message.fileName,position message.pos,message.endPos.map position⟩ else none
  let found := if range.isSome then target m rs fmap message else none
  return {
    severity := severity message.severity
    message := short
    range
    command := found.map Prod.fst
    anchor := found.bind Prod.snd
    truncated := short != text || range.isNone }

private def report (m : DecodedModule) (rs : Array Region) (c : Compilation) : IO CheckReport := do
  -- Lean has both reported and unreported diagnostics. The same set is
  -- included by hasErrors; counting only MessageLog.toList would miss
  -- messages already reported within a command.
  let messages := c.messages.reportedPlusUnreported.toList
  let errors := messages.filter (·.severity == .error)
  let warnings := messages.filter (·.severity == .warning)
  let info := messages.filter (·.severity == .information)
  let selected := (errors ++ warnings ++ info).take CheckReport.maxDiagnostics
  let fmap := FileMap.ofString m.decoded.source
  let diagnostics ← selected.mapM (diagnostic m rs fmap)
  let name := m.moduleName.toString
  let moduleName := if name.length ≤ CheckReport.maxText then some name else none
  return {
    checked := !c.messages.hasErrors
    moduleName
    errors := errors.length
    warnings := warnings.length
    information := info.length
    diagnostics
    truncated := selected.length != messages.length || diagnostics.any (·.truncated) || moduleName.isNone }

unsafe def checkDocument (doc : Document) (proofRequest : Option ProofRequest := none)
    (termRequest : Option TermRequest := none) : IO CheckReport := do
  unless LeanData.isAuthoritative doc do
    return CheckReport.rejected "Check requires a current authoritative Lean GID, not a source snapshot."
  let m ← match decodeEditor doc with
    | .ok value => pure value
    | .error e => return CheckReport.rejected ("Authoritative GID rejected: " ++ e)
  let name := m.moduleName.toString
  let moduleName := if name.length ≤ CheckReport.maxText then some name else none
  if proofRequest.any (fun request => !LeanGoals.validOwner doc request.owner) then
    return CheckReport.rejected "Selected proof declaration is no longer an active compiler command." moduleName
  let rs ← match regions doc m with
    | .ok value => pure value
    | .error e => return CheckReport.rejected ("Authoritative GID source map rejected: " ++ e) moduleName
  try
    let checked ← compileDecoded m
    let result ← report m rs checked
    if let some request := proofRequest then
      if result.checked then
        let proof ← try LeanGoals.inspect doc m checked request catch _ =>
          pure {request,tactics := [],problem := some "Exact proof context could not be rendered."}
        return {result with proof := some proof}
    if let some request := termRequest then
      if result.checked then
        let term ← try LeanTermContext.inspect doc m checked request catch _ =>
          pure {request,problem := some "Exact term context could not be rendered."}
        return {result with term := some term}
    return result
  catch e =>
    -- A compiler exception may contain a formatted anchor from an older
    -- CLI diagnostic, but it is not a structured location. Do not parse it.
    return CheckReport.rejected (toString e) moduleName

end Progred.LeanCheck
