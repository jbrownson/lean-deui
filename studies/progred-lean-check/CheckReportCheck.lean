import Progred.LeanCheck
import Progred.LeanAuthoritative.Capture
import Progred.CheckReportJson

open Lean Progred
open Progred.LeanSyntax Progred.LeanCompile Progred.LeanAuthoritative
namespace Progred.LeanCheckTest

unsafe def capture (tag source : String) : IO Document := do
  let name := Name.mkSimple tag
  let file := tag ++ ".lean"
  let (header,commands) ← captureTrusted file source name
  getOK (toEditor (← makeDocument file name source header commands))

def changedToken (doc : Document) (spelling replacement : String) : IO (Document × CellId) := do
  let paths ← getOK (editablePaths doc)
  let some (id,_,path) := paths.find? (fun (_,_,p) => doc.at? p == some (.text spelling))
    | throw (IO.userError s!"Missing actual editable token {spelling}")
  let some updated := doc.set path (.text replacement)
    | throw (IO.userError "Actual editable token not writable")
  return (updated,id)

def wireExact (r : CheckReport) : IO Unit := do
  let json := CheckReport.toWire r
  let parsed ← getOK (Json.parse json.compress)
  check ((← getOK (CheckReport.fromWire parsed)) == r) "Structured check report wire parity failed"

def say (label : String) (r : CheckReport) : IO Unit := do
  IO.println s!"{label}: elaborated={r.checked}, errors={r.errors}, warnings={r.warnings}, information={r.information}, shown={r.diagnostics.length}, truncated={r.truncated}"
  for d in r.diagnostics.take 3 do
    IO.println s!"  {d.command.map CellId.hex} / {d.anchor.map CellId.hex}: {d.message}"

unsafe def run : IO Unit := do
  let doc ← capture "CheckFixture" "def sourceValue : Nat := 7\ndef referenced : Nat := «sourceValue»\ntheorem sameValue : referenced = 7 := rfl\n#check referenced\n"
  let initial ← LeanCheck.checkDocument doc
  wireExact initial
  say "valid" initial
  check (initial.checked && initial.errors == 0 && initial.warnings == 0 &&
    initial.information ≥ 1 && initial.moduleName == some "CheckFixture") "Valid direct check did not elaborate"
  let plan ← getOK (sourcePlan doc)
  let some theoremId := plan.activeEntries[3]? | throw (IO.userError "Missing actual theorem command")
  let (changed,_) ← changedToken doc "7" "8"
  let invalid ← LeanCheck.checkDocument changed
  wireExact invalid
  say "proof failed" invalid
  check (!invalid.checked && invalid.errors > 0 &&
    invalid.diagnostics.any (fun d => d.severity == .error && d.command == some theoremId &&
      d.range.any (fun r => r.file == "CheckFixture.lean" && r.start.line == 3)))
    "Actual changed proof did not point to the stable theorem command"
  check (!(equal doc.root changed.root && doc.cells.toList == changed.cells.toList))
    "Fixture edit did not change graph"
  let (unknown,anchor) ← changedToken doc "«sourceValue»" "«missingValue»"
  let invalidName ← LeanCheck.checkDocument unknown
  wireExact invalidName
  say "unknown identifier" invalidName
  let some reference := plan.activeEntries[2]? | throw (IO.userError "Missing actual reference command")
  check (!invalidName.checked && invalidName.errors > 0 &&
    invalidName.diagnostics.any (fun d => d.severity == .error && d.command == some reference &&
      d.anchor == some anchor)) "Actual edited unknown identifier did not resolve stable active source anchor"
  let (malformed,_) ← changedToken doc "«sourceValue»" "invalid name"
  let refused ← LeanCheck.checkDocument malformed
  wireExact refused
  say "malformed graph" refused
  check (!refused.checked && refused.errors == 1 && refused.diagnostics.all (fun d =>
    d.command.isNone && d.anchor.isNone && d.range.isNone)) "Malformed GID was guessed as a source location"
  let snapshot ← LeanCheck.checkDocument {}
  wireExact snapshot
  check (!snapshot.checked && snapshot.errors == 1 && snapshot.moduleName.isNone)
    "Non-authoritative graph accepted or reparsed"

  let warned ← capture "CheckWarning" "theorem warningLaw : True := by sorry\n"
  let warning ← LeanCheck.checkDocument warned
  wireExact warning
  say "warning retained" warning
  check (warning.checked && warning.errors == 0 && warning.warnings > 0 &&
    warning.diagnostics.any (fun d => d.severity == .warning && d.command.isSome))
    "Lean acceptance with warning was hidden or misrepresented"

  let tail ← capture "CheckTail" "def kept : Nat := 7\ntheorem keptLaw : kept = 7 := rfl\ndef disposable : Nat := 12\n"
  let tailBefore ← getOK (sourcePlan tail)
  let some removed := tailBefore.activeEntries.dropLast.getLast? | throw (IO.userError "Missing removable tail")
  let some heading := (← getOK (rootOf tail)).field? Kinds.entries | throw (IO.userError "Missing entries")
  let .list entries := heading | throw (IO.userError "Missing ordered entries")
  let some (p,_) := entries.toList.find? (fun (_,v) => v == .cell removed)
    | throw (IO.userError "Missing removable occurrence")
  let some erased := tail.delete [.key Kinds.entries,.element p] | throw (IO.userError "Removal refused")
  let after ← getOK (sourcePlan erased)
  let some (_,retiredAnchors) := after.removed | throw (IO.userError "Missing retained tombstone")
  let (badTail,_) ← changedToken erased "7" "8"
  let tr ← LeanCheck.checkDocument badTail
  wireExact tr
  say "retired source check" tr
  check (!tr.checked && tr.errors > 0 &&
    tr.diagnostics.all (fun d =>
      d.command != some removed && !d.anchor.any retiredAnchors.contains) &&
    tr.diagnostics.any (fun d => d.severity == .error && d.command == tailBefore.activeEntries[2]?))
    "Diagnostic linked to retired occurrence or lost active theorem owner"

  let many ← capture "CheckBudget" (String.join (List.replicate 132 "#check Nat\n"))
  let bounded ← LeanCheck.checkDocument many
  wireExact bounded
  say "bounded large report" bounded
  check (bounded.checked && bounded.information == 132 && bounded.diagnostics.length == CheckReport.maxDiagnostics &&
    bounded.truncated) "Diagnostic cap lost total count or truncation"
  let malformedWire := Json.mkObj [("schema",toJson "ProgredCheck/1"),("checked",toJson true),
    ("module",Json.null),("errors",toJson (1 : Nat)),("warnings",toJson (0 : Nat)),
    ("information",toJson (0 : Nat)),("diagnostics",Json.arr #[]),("truncated",toJson true)]
  check ((CheckReport.fromWire malformedWire).toOption.isNone) "Inconsistent wire result accepted"
  IO.println "Verified actual direct-GID valid/error/warning checks, exact active command/token identities, retired exclusion, no snapshot fallback, bounded structured wire."

end Progred.LeanCheckTest

unsafe def main : IO Unit := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  Progred.LeanCheckTest.run
