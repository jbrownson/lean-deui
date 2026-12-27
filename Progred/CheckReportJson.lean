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

def toWire (r : CheckReport) : Json :=
  Json.mkObj [("schema",toJson "ProgredCheck/1"),("checked",toJson r.checked),
    ("module",optionJson toJson r.moduleName),("errors",toJson r.errors),
    ("warnings",toJson r.warnings),("information",toJson r.information),
    ("diagnostics",.arr (r.diagnostics.map diagnosticJson).toArray),
    ("truncated",toJson r.truncated)]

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
  return {
    checked, moduleName := ← readOption boundedText (← j.getObjVal? "module")
    errors, warnings, information, diagnostics, truncated }

end Progred.CheckReport
