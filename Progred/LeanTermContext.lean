import Progred.LeanAuthoritative
import Progred.CheckReport
import Lean.Server.InfoUtils

/-! Inspect an exact, original scalar token's actual compiler term information.
No evaluated program, guessed type, generated span or persisted FVarId. -/
open Lean Lean.Elab Progred
open Progred.LeanSyntax Progred.LeanCompile Progred.LeanAuthoritative
namespace Progred.LeanTermContext

private structure Region where
  index : Nat
  start : Nat
  stop : Nat
  spelling : String

private def region (doc : Document) (m : DecodedModule) (r : TermRequest) : Except String Region := do
  let plan ← sourcePlan doc
  let some index := plan.activeEntries.tail.findIdx? (· == r.owner) | throw "Inactive source command"
  unless plan.activeEntries.tail.length == m.commands.size do throw "Command order mismatch"
  unless (← activeEditableAnchors doc).contains r.anchor do throw "Inactive scalar anchor"
  let chunks ← collectChunks (← blockPieceValue (← defnOf doc r.owner))
  let [chunk] := chunks.filter (·.anchor == r.anchor) | throw "Ambiguous scalar anchor"
  let [(start,_)] := m.decoded.anchors.filter (fun e => e.2 == r.anchor) | throw "Ambiguous source position"
  let stop := start + chunk.raw.length
  unless start < stop && stop ≤ m.decoded.source.utf8ByteSize &&
      (m.decoded.source.toUTF8.extract start stop).data.toList == chunk.raw do throw "Source bytes mismatch"
  let some spelling := String.fromUTF8? ⟨chunk.raw.toArray⟩ | throw "Invalid source spelling"
  return ⟨index,start,stop,spelling⟩

private def exactRange (r : Region) (stx : Syntax) : Bool :=
  (stx.getHeadInfo matches .original ..) &&
    (stx.getRange? (canonicalOnly := true)).any (fun p => p.start.byteIdx == r.start && p.stop.byteIdx == r.stop)

private partial def originals (r : Region) (stx : Syntax) : List Syntax :=
  (if exactRange r stx then [stx] else []) ++ stx.getArgs.toList.flatMap (originals r)

private structure Candidate where
  ctx : ContextInfo
  info : TermInfo

private def render (r : Region) (c : Candidate) : IO TermState :=
  c.info.runMetaM c.ctx do
    let type ← Meta.ppExpr (← instantiateMVars (← Meta.inferType c.info.expr))
    let expected ← c.info.expectedType?.mapM (fun t => do Meta.ppExpr (← instantiateMVars t))
    let mut lines := #[]
    let mut count := 0
    for d in c.info.lctx do
      if !d.isImplementationDetail then
        count := count+1
        if lines.size < CheckReport.maxLocals then
          let ty ← Meta.ppExpr (← instantiateMVars d.type)
          lines := lines.push (s!"{d.userName} : {ty}")
    let shorten := fun (s : String) => (s.take CheckReport.maxTermText).toString
    let ty := toString type
    let ex := expected.map toString
    let ls := lines.toList
    return {
      spelling := shorten r.spelling, type := shorten ty, expected := ex.map shorten,
      binder := c.info.isBinder, locals := ls.map shorten, localCount := count,
      truncated := shorten r.spelling != r.spelling || shorten ty != ty ||
        ex.map shorten != ex || ls.map shorten != ls || count > ls.length }

/-- Only unique genuine pre-expansion source syntax matches qualify. A
duplicate InfoTree observation is accepted only when the complete bounded
display agrees; disagreement, missing context or traversal exhaustion is
reported as unavailable, not chosen arbitrarily. -/
def inspect (doc : Document) (m : DecodedModule) (compiled : Compilation)
    (request : TermRequest) : IO TermInspection := do
  let base : TermInspection := {request}
  let unavailable := fun problem => {base with problem := some problem}
  unless !compiled.messages.hasErrors do return unavailable "Check must succeed first."
  let .ok r := region doc m request | return unavailable "Selected source token has no exact active compiler occurrence."
  let some command := m.commands[r.index]? | return unavailable "Selected compiler command unavailable."
  let some trees := compiled.commandTrees[r.index]? | return unavailable "Selected compiler information unavailable."
  let actual := originals r command.stx
  let count ← IO.mkRef 0
  let candidates : IO.Ref (Array Candidate) ← IO.mkRef #[]
  let exhausted ← IO.mkRef false
  for tree in trees do
    tree.visitM' (preNode := fun ctx info _ => do
      let n ← count.get
      if n ≥ 20000 then
        exhausted.set true
        return false
      count.set (n+1)
      if let .ofTermInfo ti := info then
        if ctx.fileMap.source == m.decoded.source && exactRange r ti.stx &&
            (actual.filter (fun s => ti.stx.eqWithInfo s)).length == 1 then
          let a ← candidates.get
          if a.size ≥ 16 then exhausted.set true
          else candidates.set (a.push ⟨ctx,ti⟩)
      return true)
  if ← exhausted.get then return unavailable "Selected term exceeded the bounded compiler inspection budget."
  let cs ← candidates.get
  if cs.isEmpty then return unavailable "No genuine term information at this exact source token."
  let mut rendered := #[]
  for c in cs do
    try rendered := rendered.push (← render r c)
    catch _ => return unavailable "Exact term context could not be rendered."
  let first := rendered[0]!
  unless rendered.all (· == first) && (rendered.size == 1 || !first.truncated) do
    return unavailable "Multiple elaborated interpretations of this source token."
  return {base with state := some first}

end Progred.LeanTermContext
