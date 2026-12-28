import Progred.LeanAuthoritative
import Progred.LeanAuthoritative.Capture

open Lean Progred
open Progred.LeanSyntax Progred.LeanCompile Progred.LeanAuthoritative

def sameDoc (a b : Document) : Bool :=
  equal a.root b.root && a.cells.toList == b.cells.toList

unsafe def verify (file source : String) (name : Name) (headings : List String) (output : Option String := none) : IO Unit := do
  let (header,commands) ← captureTrusted file source name
  let old ← makeDocument file name source header commands
  let original ← getOK (decodeDocument old)
  let ids ← getOK (commandCells old)
  let headerId ← getOK (cellOf (← getOK (fieldOf (← getOK (rootOf old)) headerKey)))
  let editor ← getOK (toEditor old)
  let decoded ← getOK (decodeEditor editor)
  assertCommands header commands decoded
  check (decoded.decoded.source == source && decoded.decoded.anchors == original.decoded.anchors &&
    (← getOK (rootEntries editor)) == headerId :: ids) "Canonical heading changed source/IDs"
  for heading in headings do
    let some (_,id) := (commands.toList.zip ids).find? (fun (command,_) =>
        LeanImport.declarationHeading? source.toUTF8 command.stx == some heading)
      | throw (IO.userError s!"Missing actual captured declaration {heading}")
    let block ← getOK (defnOf editor id)
    check (block.field? Kinds.name == some (.text heading)) s!"Native outline label not canonical: {heading}"
    -- Stored existing metadata remains independent. This simulates an
    -- older imported label or user's own decoration. Decode must not
    -- regenerate or normalize labels behind the editor's back.
    let some decorated := block.set [.key Kinds.name] (.text "Retained imported label")
      | throw (IO.userError "Label field unavailable")
    let prior := {editor with cells := editor.cells.insert id decorated}
    let priorModule ← getOK (decodeEditor prior)
    assertCommands header commands priorModule
    check (priorModule.decoded.source == source && priorModule.decoded.anchors == decoded.decoded.anchors &&
      (← getOK (rootEntries prior)) == headerId :: ids) "Retained label altered authoritative data"
    let .ok reread ← GidText.parse (GidText.writeCompact prior Builtin.library)
      | throw (IO.userError "Retained label transport invalid")
    check (sameDoc prior reread) "Existing imported label silently rewritten"
  let .ok reread ← GidText.parse (GidText.writeCompact editor Builtin.library)
    | throw (IO.userError "New heading graph transport invalid")
  check (sameDoc editor reread) "Canonical heading graph transport differs"
  if let some path := output then
    IO.FS.writeFile path (GidText.writeCompact editor Builtin.library)
  let direct ← compileDecoded decoded
  reportErrors direct
  check (!direct.messages.hasErrors) "Canonical heading graph failed actual direct compilation"
  IO.println s!"Canonical actual declaration labels {headings}, exact source/Syntax/anchors/command identities, old labels retained, direct elaboration verified."

unsafe def verifyFixture : IO Unit := do
  verify "HeadingFixture.lean"
    "/-- A real docstring with UTF-8: café. -/\ndef «space name» : Nat := 4\n@[simp] theorem attrLaw : «space name» = 4 := rfl\n"
    `HeadingFixture ["def «space name»","theorem attrLaw"]

unsafe def main (args : List String) : IO Unit := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  if args == ["--fixture-only"] then
    verifyFixture
    return
  let [real, output] := args | throw (IO.userError "CanonicalHeadingCheck ACTUAL_TOOLPATHS.lean OUTPUT.lean.gid or --fixture-only")
  verify "Progred/Toolpaths.lean" (← IO.FS.readFile real) `Progred.Toolpaths ["def unitDirection","def ballTipAlong","theorem orientedSweeps_append"] (some output)
  verifyFixture
