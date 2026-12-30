import Progred.CheckReport
import Lean.Data.Json

/-! Wire format for the explicitly trusted, short-lived native checker.
Finite data only; no arbitrary messages parsed as source positions or IDs. -/
open Lean
namespace Progred.CheckReport

private def optionJson (f : α → Json) : Option α → Json
  | none => .null
  | some x => f x

private def readOption (f : Json → Except String α) : Json → Except String (Option α)
  | .null => pure none
  | j => some <$> f j

private def boundedText (j : Json) : Except String String := do
  let s ← j.getStr?
  if s.length > maxText then throw "Oversized check text"
  return s

private def readCell (j : Json) : Except String CellId := do
  let s ← j.getStr?
  let some id := CellId.ofHex? s | throw "Malformed check cell identity"
  return id

private def severityName : CheckSeverity → String
  | .information => "information"
  | .warning => "warning"
  | .error => "error"

private def readSeverity (j : Json) : Except String CheckSeverity := do
  match ← j.getStr? with
  | "information" => pure .information
  | "warning" => pure .warning
  | "error" => pure .error
  | _ => throw "Unknown check severity"

private def positionJson (p : CheckPosition) : Json :=
  Json.mkObj [("line",toJson p.line),("column",toJson p.column)]

private def readPosition (j : Json) : Except String CheckPosition := do
  return ⟨← (← j.getObjVal? "line").getNat?,← (← j.getObjVal? "column").getNat?⟩

private def rangeJson (r : CheckRange) : Json :=
  Json.mkObj [("file",toJson r.file),("start",positionJson r.start),
    ("end",optionJson positionJson r.end_)]

private def readRange (j : Json) : Except String CheckRange := do
  return ⟨← boundedText (← j.getObjVal? "file"),← readPosition (← j.getObjVal? "start"),
    ← readOption readPosition (← j.getObjVal? "end")⟩

private def diagnosticJson (d : CheckDiagnostic) : Json :=
  Json.mkObj [("severity",toJson (severityName d.severity)),("message",toJson d.message),
    ("range",optionJson rangeJson d.range),("anchor",optionJson (toJson ∘ CellId.hex) d.anchor),
    ("command",optionJson (toJson ∘ CellId.hex) d.command),("truncated",toJson d.truncated)]

private def readDiagnostic (j : Json) : Except String CheckDiagnostic := do
  let range ← readOption readRange (← j.getObjVal? "range")
  let anchor ← readOption readCell (← j.getObjVal? "anchor")
  let command ← readOption readCell (← j.getObjVal? "command")
  if (anchor.isSome && command.isNone) || (command.isSome && range.isNone) then
    throw "Malformed check location"
  return ⟨← readSeverity (← j.getObjVal? "severity"),← boundedText (← j.getObjVal? "message"),
    range,anchor,command,← (← j.getObjVal? "truncated").getBool?⟩

private def requestJson (r : ProofRequest) : Json :=
  Json.mkObj [("owner",toJson r.owner.hex),("revision",toJson r.revision),
    ("nonce",toJson r.nonce.hex)]

private def readRequest (j : Json) : Except String ProofRequest := do
  return ⟨← readCell (← j.getObjVal? "owner"),← (← j.getObjVal? "revision").getNat?,
    ← readCell (← j.getObjVal? "nonce")⟩

private def goalJson (g : GoalState) : Json :=
  Json.mkObj [("total",toJson g.total),("goals",toJson g.goals),("truncated",toJson g.truncated)]

private def readGoal (j : Json) : Except String GoalState := do
  let total ← (← j.getObjVal? "total").getNat?
  let gs ← (← j.getObjVal? "goals").getArr?
  unless gs.size ≤ maxGoals && gs.size ≤ total do throw "Oversized proof goal list"
  let goals ← gs.toList.mapM boundedText
  unless goals.all (·.length ≤ maxGoalText) do throw "Oversized proof goal text"
  let truncated ← (← j.getObjVal? "truncated").getBool?
  unless truncated || goals.length == total do throw "Unmarked omitted proof goals"
  return ⟨total,goals,truncated⟩

private def tacticJson (t : TacticState) : Json :=
  Json.mkObj [("anchor",toJson t.anchor.hex),("range",rangeJson t.range),
    ("spelling",toJson t.spelling),("before",goalJson t.before),("after",goalJson t.after),
    ("truncated",toJson t.truncated),("context",optionJson toJson t.contextName)]

private def readTactic (j : Json) : Except String TacticState := do
  let anchor ← readCell (← j.getObjVal? "anchor")
  let range ← readRange (← j.getObjVal? "range")
  let spelling ← boundedText (← j.getObjVal? "spelling")
  unless spelling.length ≤ maxTacticText && !spelling.isEmpty && range.start.line > 0 &&
      range.end_.isSome do throw "Malformed proof tactic source span"
  return ⟨anchor,range,spelling,← readGoal (← j.getObjVal? "before"),
    ← readGoal (← j.getObjVal? "after"),← (← j.getObjVal? "truncated").getBool?,
    ← readOption boundedText (← j.getObjVal? "context")⟩

private def proofJson (p : ProofInspection) : Json :=
  Json.mkObj [("request",requestJson p.request),("tactics",.arr (p.tactics.map tacticJson).toArray),
    ("omitted",toJson p.omitted),("problem",optionJson toJson p.problem)]

private def readProof (j : Json) : Except String ProofInspection := do
  let request ← readRequest (← j.getObjVal? "request")
  let items ← (← j.getObjVal? "tactics").getArr?
  unless items.size ≤ maxTactics do throw "Oversized proof tactic list"
  let tactics ← items.toList.mapM readTactic
  let ids := tactics.map (·.anchor)
  unless ids.eraseDups == ids do throw "Ambiguous proof tactic anchor"
  return ⟨request,tactics,← (← j.getObjVal? "omitted").getNat?,
    ← readOption boundedText (← j.getObjVal? "problem")⟩

private def termRequestJson (r : TermRequest) : Json :=
  Json.mkObj [("owner",toJson r.owner.hex),("anchor",toJson r.anchor.hex),
    ("revision",toJson r.revision),("nonce",toJson r.nonce.hex)]

private def readTermRequest (j : Json) : Except String TermRequest := do
  return ⟨← readCell (← j.getObjVal? "owner"),← readCell (← j.getObjVal? "anchor"),
    ← (← j.getObjVal? "revision").getNat?,← readCell (← j.getObjVal? "nonce")⟩

private def termStateJson (s : TermState) : Json :=
  Json.mkObj [("spelling",toJson s.spelling),("type",toJson s.type),("expected",optionJson toJson s.expected),
    ("binder",toJson s.binder),("locals",toJson s.locals),("localCount",toJson s.localCount),
    ("truncated",toJson s.truncated)]

private def readTermText (j : Json) : Except String String := do
  let s ← boundedText j
  unless s.length ≤ maxTermText do throw "Oversized term text"
  return s

private def readTermState (j : Json) : Except String TermState := do
  let spelling ← readTermText (← j.getObjVal? "spelling")
  let type ← readTermText (← j.getObjVal? "type")
  let expected ← readOption readTermText (← j.getObjVal? "expected")
  let items ← (← j.getObjVal? "locals").getArr?
  let total ← (← j.getObjVal? "localCount").getNat?
  let truncated ← (← j.getObjVal? "truncated").getBool?
  unless !spelling.isEmpty && !type.isEmpty && items.size ≤ maxLocals && items.size ≤ total &&
      (truncated || items.size == total) do throw "Malformed term inspection"
  return ⟨spelling,type,expected,← (← j.getObjVal? "binder").getBool?,
    ← items.toList.mapM readTermText,total,truncated⟩

private def termDefinitionJson (d : TermDefinition) : Json :=
  Json.mkObj [("owner",toJson d.owner.hex),("anchor",toJson d.anchor.hex),
    ("localBinder",toJson d.localBinder)]

private def readTermDefinition (j : Json) : Except String TermDefinition := do
  return ⟨← readCell (← j.getObjVal? "owner"),← readCell (← j.getObjVal? "anchor"),
    ← (← j.getObjVal? "localBinder").getBool?⟩

private def termJson (t : TermInspection) : Json :=
  Json.mkObj [("request",termRequestJson t.request),("state",optionJson termStateJson t.state),
    ("problem",optionJson toJson t.problem),("definition",optionJson termDefinitionJson t.definition)]

private def readTerm (j : Json) : Except String TermInspection := do
  let request ← readTermRequest (← j.getObjVal? "request")
  let state ← readOption readTermState (← j.getObjVal? "state")
  let problem ← readOption boundedText (← j.getObjVal? "problem")
  -- An older ephemeral report has no definition field. A present malformed
  -- field is not silently ignored.
  let definition ← match j.getObjVal? "definition" with
    | .ok value => readOption readTermDefinition value
    | .error _ => pure none
  unless state.isSome != problem.isSome do throw "Malformed term inspection availability"
  if let some d := definition then
    unless state.any (fun s => !s.binder) && d.anchor != request.anchor &&
        (!d.localBinder || d.owner == request.owner) do
      throw "Malformed term definition target"
  return ⟨request,state,problem,definition⟩

def toWire (r : CheckReport) : Json :=
  Json.mkObj [("schema",toJson "ProgredCheck/1"),("checked",toJson r.checked),
    ("module",optionJson toJson r.moduleName),("errors",toJson r.errors),
    ("warnings",toJson r.warnings),("information",toJson r.information),
    ("diagnostics",.arr (r.diagnostics.map diagnosticJson).toArray),
    ("truncated",toJson r.truncated),("proof",optionJson proofJson r.proof),("term",optionJson termJson r.term)]

def fromWire (j : Json) : Except String CheckReport := do
  unless (← (← j.getObjVal? "schema").getStr?) == "ProgredCheck/1" do
    throw "Unsupported check report schema"
  let ds ← (← j.getObjVal? "diagnostics").getArr?
  unless ds.size ≤ maxDiagnostics do throw "Oversized check report"
  let diagnostics ← ds.toList.mapM readDiagnostic
  let checked ← (← j.getObjVal? "checked").getBool?
  let errors ← (← j.getObjVal? "errors").getNat?
  let warnings ← (← j.getObjVal? "warnings").getNat?
  let information ← (← j.getObjVal? "information").getNat?
  let truncated ← (← j.getObjVal? "truncated").getBool?
  let ec := (diagnostics.filter (·.severity == .error)).length
  let wc := (diagnostics.filter (·.severity == .warning)).length
  let ic := (diagnostics.filter (·.severity == .information)).length
  unless checked == (errors == 0) && ec ≤ errors && wc ≤ warnings && ic ≤ information do
    throw "Inconsistent check report counts"
  unless truncated || (ec == errors && wc == warnings && ic == information &&
    !(diagnostics.any (·.truncated))) do throw "Unmarked truncated check report"
  let proof ← match j.getObjVal? "proof" with
    | .error _ => pure none -- older diagnostics-only wire replies
    | .ok value => readOption readProof value
  let term ← match j.getObjVal? "term" with
    | .error _ => pure none
    | .ok value => readOption readTerm value
  unless checked || (proof.isNone && term.isNone) do throw "Failed checks cannot claim inspection states"
  unless proof.isNone || term.isNone do throw "Unexpected multiple inspection kinds"
  return {
    checked, moduleName := ← readOption boundedText (← j.getObjVal? "module")
    errors, warnings, information, diagnostics, truncated, proof, term }

end Progred.CheckReport
