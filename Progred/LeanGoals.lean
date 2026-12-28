import Progred.LeanAuthoritative
import Progred.CheckReport
import Lean.Server.InfoUtils

/-! Read proof states from real Lean TacticInfo, never from a guessed tactic
    semantics or a second source parser. A successful direct compilation owns
    the exact source snapshot, environment and metavariable contexts. Only
    the selected active declaration participates; candidate tactic nodes must
    match actual stored pre-expansion Syntax including source information.
    Macro/retry ambiguities and unavailable/budget-exceeded info are not
    represented as invented goals. -/

open Lean Lean.Elab Progred
open Progred.LeanSyntax Progred.LeanCompile Progred.LeanAuthoritative
namespace Progred.LeanGoals

private def maxNodes : Nat := 20000
private def maxCandidates : Nat := 128

private abbrev TacticKey := Nat × Nat × Name

/-- Individual genuine parser tactic nodes. The by token and tactic
sequence wrappers are not themselves separately executed tactics. -/
private def discrete (kind : Name) : Bool :=
  let name := kind.toString
  name.startsWith "Lean.Parser.Tactic." &&
    !name.startsWith "Lean.Parser.Tactic.tacticSeq"

private def key? (stx : Syntax) : Option TacticKey := do
  guard (discrete stx.getKind)
  let range ← stx.getRange? (canonicalOnly := true)
  guard (range.start < range.stop)
  return (range.start.byteIdx,range.stop.byteIdx,stx.getKind)

private partial def originalTactics
    (found : Std.HashMap TacticKey (List Syntax)) (stx : Syntax) :
    Std.HashMap TacticKey (List Syntax) :=
  let next := match key? stx with
    | some key => found.insert key (stx :: found.getD key [])
    | none => found
  stx.getArgs.foldl originalTactics next

private structure Candidate where
  anchor : CellId
  start : Nat
  stop : Nat
  ctx : ContextInfo
  info : TacticInfo

private structure Collection where
  visited : Nat := 0
  exhausted : Bool := false
  kept : Std.HashMap CellId Candidate := {}
  ambiguous : Std.HashSet CellId := {}
  omitted : Nat := 0

private structure SourceRegion where
  commandIndex : Nat
  finish : Nat
  starts : Std.HashMap Nat CellId

/-- Exact selected compiler command ID and active source starts in its
actual ordered notebook entry. No name lookup or text matching chooses
an occurrence, and a retained deletion tombstone can't be selected. -/
private def selectedRegion (doc : Document) (m : DecodedModule) (owner : CellId) :
    Except String SourceRegion := do
  let plan ← sourcePlan doc
  let some index := plan.activeEntries.tail.findIdx? (· == owner) |
    throw "Proof inspection requires an active command identity"
  unless plan.activeEntries.tail.length == m.commands.size do
    throw "Proof command order differs from checked syntax"
  let record ← defnOf doc owner
  let chunks ← collectChunks (← blockPieceValue record)
  let positions := m.decoded.anchors.foldl (fun s (p,c) => s.insert c p) ({} : Std.HashMap CellId Nat)
  let mut starts : Std.HashMap Nat CellId := {}
  let mut finish := 0
  for chunk in chunks do
    let some start := positions[chunk.anchor]? | throw "Proof source anchor has no position"
    let stop := start+chunk.raw.length
    unless stop ≤ m.decoded.source.utf8ByteSize &&
      (m.decoded.source.toUTF8.extract start stop).data.toList == chunk.raw do
      throw "Proof source region did not match checked bytes"
    if start < stop then
      unless !starts.contains start do throw "Ambiguous proof source anchor start"
      starts := starts.insert start chunk.anchor
    finish := max finish stop
  return ⟨index,finish,starts⟩

def validOwner (doc : Document) (owner : CellId) : Bool :=
  ((sourcePlan doc).toOption).any fun plan => plan.activeEntries.tail.contains owner

private def candidate? (m : DecodedModule) (region : SourceRegion)
    (original : Std.HashMap TacticKey (List Syntax)) (ctx : ContextInfo) (ti : TacticInfo) :
    Option Candidate := do
  guard (ctx.fileMap.source == m.decoded.source)
  let key@((start,stop,_)) ← key? ti.stx
  guard (stop ≤ region.finish)
  let anchor ← region.starts[start]?
  let [actual] := original.getD key [] | none
  guard (ti.stx.eqWithInfo actual)
  return ⟨anchor,start,stop,ctx,ti⟩

private def collect (m : DecodedModule) (region : SourceRegion)
    (original : Std.HashMap TacticKey (List Syntax)) (trees : Array InfoTree) : IO Collection := do
  let acc : IO.Ref Collection ← IO.mkRef {}
  for tree in trees do
    tree.visitM' (preNode := fun ctx info _ => do
      let a ← acc.get
      if a.visited ≥ maxNodes then
        acc.set {a with exhausted := true}
        return false
      let mut a := {a with visited := a.visited+1}
      if let .ofTacticInfo ti := info then
        if let some found := candidate? m region original ctx ti then
          if a.kept.contains found.anchor then
            -- Do not pick an arbitrary occurrence from backtracking or
            -- repeated macro executions of the same source tactic.
            a := {a with ambiguous := a.ambiguous.insert found.anchor}
          else if a.kept.size < maxCandidates then
            a := {a with kept := a.kept.insert found.anchor found}
          else a := {a with omitted := a.omitted+1}
      acc.set a
      return true)
  return ← acc.get

private def formatGoals (context : ContextInfo) (goals : List MVarId) : IO GoalState := do
  let printed ← context.runMetaM {} ((goals.take CheckReport.maxGoals).mapM fun g => do
    return toString (← Meta.ppGoal g))
  let short := printed.map (fun s => (s.take CheckReport.maxGoalText).toString)
  return ⟨goals.length,short,goals.length > short.length || short != printed⟩

private def pos (p : Lean.Position) : CheckPosition := ⟨p.line,p.column⟩

private def render (m : DecodedModule) (found : Candidate) : IO TacticState := do
  -- Lean's actual infoview likewise uses the precise stored metavariable
  -- context at each instant. Pretty printing in a later state would
  -- silently resolve or lose the earlier hypotheses and goals.
  let before ← formatGoals {found.ctx with mctx := found.info.mctxBefore} found.info.goalsBefore
  let after ← formatGoals {found.ctx with mctx := found.info.mctxAfter} found.info.goalsAfter
  let raw ← match String.fromUTF8? (m.decoded.source.toUTF8.extract found.start found.stop) with
    | some s => pure s
    | none => throw (IO.userError "Proof source span is not UTF-8")
  let short := (raw.take CheckReport.maxTacticText).toString
  let fmap := found.ctx.fileMap
  let range : CheckRange := ⟨m.file,pos (fmap.toPosition ⟨found.start⟩),
    some (pos (fmap.toPosition ⟨found.stop⟩))⟩
  let context := found.ctx.parentDecl?.map (·.toString)
  let bounded := context.filter (·.length ≤ CheckReport.maxText)
  return ⟨found.anchor,range,short,before,after,short != raw || bounded != context,bounded⟩

/-- One selected immutable graph command, already successfully elaborated
by the direct compiler. Produce bounded, inspectable actual tactic states
without retaining the environment in the editor or rerunning any tactic. -/
def inspect (doc : Document) (m : DecodedModule) (compiled : Compilation)
    (request : ProofRequest) : IO ProofInspection := do
  let base : ProofInspection := {request,tactics := []}
  unless !compiled.messages.hasErrors do
    return {base with problem := some "Proof inspection requires successful elaboration."}
  let .ok region := selectedRegion doc m request.owner |
    return {base with problem := some "Selected declaration had no exact active compiler occurrence."}
  let some command := m.commands[region.commandIndex]? |
    return {base with problem := some "Selected compiler command is unavailable."}
  let some trees := compiled.commandTrees[region.commandIndex]? |
    return {base with problem := some "Selected compiler information tree is unavailable."}
  let original := originalTactics {} command.stx
  let a ← collect m region original trees
  if a.exhausted then
    return ⟨request,[],a.kept.size+a.omitted,
      some "Selected proof exceeded the bounded info-tree inspection budget."⟩
  let sorted := (a.kept.toList.map Prod.snd).mergeSort (fun x y => x.start ≤ y.start)
  let unique := sorted.filter (fun found => !a.ambiguous.contains found.anchor)
  let selected := unique.take CheckReport.maxTactics
  let mut tactics := #[]
  let mut omitted := a.omitted + a.ambiguous.size + (unique.length-selected.length)
  for candidate in selected do
    try tactics := tactics.push (← render m candidate)
    catch _ => omitted := omitted+1
  return {base with tactics := tactics.toList, omitted}

end Progred.LeanGoals
