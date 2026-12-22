import Progred.Completion
import Progred.Graph
import Progred.GidText

/-! Experiment only. Ask the same Lean runtime as the editor about one
named hole. No candidate or surrounding program is evaluated. -/

open Lean Elab Term Command Meta Progred

namespace Completion

abbrev Candidate := String × Term

/-- Each candidate gets the same metavariable assignments and local context.
A failed trial must leave neither messages nor constraints behind. -/
private def fits (referencesOnly : Bool) (expected : Expr) (candidate : Term) : TermElabM Bool := do
  if referencesOnly && !candidate.raw.isIdent then return false
  let saved ← Term.saveState
  try
    withoutErrToSorry do
      if referencesOnly then
        let some e ← resolveId? candidate.raw | return false
        return ← isDefEq (← inferType e) expected
      let e ← elabTermEnsuringType candidate (some expected)
      synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      return !e.hasMVar && !e.hasSorry && !(← MonadLog.hasErrors)
  catch _ => return false
  finally saved.restore (restoreInfo := true)

structure Trial where
  label : String
  source : Term
  candidates : List Candidate
  direct : List String
  full : List String
  unknown : Bool := false
  surroundingError : Bool := false

private def probe (trial : Trial) : TermElabM String := do
  let start ← IO.monoNanosNow
  let _ ← elabTerm trial.source none
  synthesizeSyntheticMVarsNoPostponing
  let checked ← IO.monoNanosNow
  let errors ← MonadLog.hasErrors
  -- This entire command runs in its own state, separate from evaluation.
  -- Check the recovery case without attributing an existing error to every trial.
  Core.resetMessageLog
  unless errors == trial.surroundingError do throwError "unexpected diagnostic status"
  let some focus := (← getMCtx).findUserName? `focus | throwError "missing completion hole"
  focus.withContext do
    let expected ← instantiateMVars (← focus.getType)
    let display ← ppExpr expected
    let unknown := expected.hasMVar || expected.hasSorry
    unless unknown == trial.unknown do throwError "unexpected type {display}"
    if unknown then return s!"{display}   keep current order"
    let beginTrials ← IO.monoNanosNow
    let direct ← trial.candidates.filterM fun (_, candidate) => fits true expected candidate
    let middle ← IO.monoNanosNow
    let accepted ← trial.candidates.filterM fun (_, candidate) => fits false expected candidate
    let stop ← IO.monoNanosNow
    let names := accepted.map Prod.fst
    unless direct.map Prod.fst == trial.direct do throwError "unexpected direct matches {direct.map Prod.fst}"
    unless names == trial.full do throwError "expected {trial.full}, got {names} for {display}"
    return s!"{display} ({trial.candidates.length})   context {(checked - start) / 1000} µs, " ++
      s!"direct {direct.map Prod.fst} {(middle - beginTrials) / 1000} µs, " ++
      s!"full {names} {(stop - middle) / 1000} µs"

private def references : List Candidate :=
  Builtin.functions.filterMap fun f =>
    match Skinny.convert {} Builtin.library (.cell f.id) with
    | .ok (#[], term, _) => some (f.name, ⟨term⟩)
    | _ => none

private def hole : Term := Unhygienic.run `(?$(mkIdent `focus))

/-- Take a real converted expression, then remove the predicate reference
from the syntax tree. Both definitions remain available to try. This
bypasses the normal rejection of incomplete calls only in this experiment. -/
private def exampleTrial : IO (Array Syntax × Term × List Candidate) := do
  let .ok doc ← GidText.parse (include_str "../examples/odd-squares.gid")
    | throw (IO.userError "Cannot read odd squares")
  let [expression] := Skinny.expressions doc | throw (IO.userError "Expected one evaluation")
  let .ok (commands, term, _) := Skinny.convert doc Builtin.library expression
    | throw (IO.userError "Cannot translate odd squares")
  let named (name : String) : IO Ident := do
    let some (id, _) := doc.cells.toList.find? (fun (_, v) =>
      ((v.field? Kinds.name).bind Value.text?) == some name)
      | throw (IO.userError s!"Missing {name}")
    return Skinny.ident "d_" id
  let odd ← named "odd"
  let square ← named "square"
  let source := term.rewriteBottomUp fun stx =>
    if stx.isIdent && stx.getId == odd.getId then hole.raw else stx
  return (commands, ⟨source⟩, [("square", ⟨square.raw⟩), ("odd", ⟨odd.raw⟩)])

private def cases (source : Term) (defs : List Candidate) : Unhygienic (List Trial) := do
  let h := hole
  let p := mkIdent `p
  let localP : Candidate := ("local p", ⟨p.raw⟩)
  let bad : Candidate := ("bad", ← `(fun n => n + "oops"))
  let options := [bad, localP] ++ defs ++ references.take 6
  let filter ← `(List.filter $h [1, 2])
  let ordinary (label : String) (term : Term) (choices : List Candidate) : Trial :=
    { label, source := term, candidates := choices, direct := ["odd"], full := ["odd"] }
  let localPred ← `(fun ($p : Nat → Bool) => List.filter $h [1, 2])
  let boolList ← `(List.filter $h [true, false])
  let sibling ← `((List.filter $h [1, 2], Nat.succ true))
  return [
    ordinary "Example definitions" source defs,
    ordinary "Example with builtins" source (defs ++ references),
    ordinary "List to the right" filter options,
    ordinary "Reversed trials" filter options.reverse,
    { label := "Local predicate", source := localPred, candidates := options,
      direct := ["local p", "odd"], full := ["local p", "odd"] },
    ordinary "Two holes" (← `(List.filter $h [1, ?_])) options,
    { label := "Boolean list", source := boolList, candidates := defs ++ references,
      direct := [], full := ["not"] },
    { label := "Coercion", source := ← `(fun ($p : Nat) => Int.neg $h), candidates := [localP],
      direct := [], full := ["local p"] },
    { label := "Unknown elements", source := ← `(List.filter $h ?_), candidates := options,
      direct := [], full := [], unknown := true },
    { ordinary "Error in sibling" sibling options with surroundingError := true }]

unsafe def run : IO Unit := do
  unless references.length == Builtin.functions.length do
    throw (IO.userError "Could not translate every built-in reference")
  let rt ← Run.Runtime.load
  let (commands, source, defs) ← exampleTrial
  let (.ok _, env) ← Run.run rt.env (commands.forM elabCommand)
    | throw (IO.userError "Could not elaborate the example definitions")
  for trial in Unhygienic.run (cases source defs) do
    let (result, _) ← Run.run env <| liftTermElabM <| probe trial
    match result with
    | .ok answer => IO.println s!"{trial.label}   {answer}"
    | .error ps => throw (IO.userError s!"{trial.label} {ps.map (·.message)}")


/-- Time the shipping completion path, including translation and checking
the hole. Check the suggestions, independently of machine speed. -/
unsafe def scale : IO Unit := do
  let rt ← Run.Runtime.load
  let .ok doc ← GidText.parse (include_str "../examples/odd-squares.gid")
    | throw (IO.userError "Missing odd squares")
  let m : Model := {doc}
  let some (square, _, body) := m.namedCells.find? (fun (_, name, _) => name == "square")
    | throw (IO.userError "Missing square")
  let some site := (Graph.reachable m).find? (fun u =>
      !u.key && (m.at? u.path.dropLast).bind Value.kind? == some Kinds.call &&
      m.at? u.path == some (.cell square)) | throw (IO.userError "Missing map argument")
  let some blank := doc.delete site.path | throw (IO.userError "Could not delete square")
  for (chain, count) in [(false, 0), (false, 5), (false, 100), (false, 500), (true, 60)] do
    let mut cells := blank.cells
    let mut last := square
    for i in [:count] do
      let name := Value.text s!"alternative{i}"
      let some d := body.set [.key Kinds.name] name | throw (IO.userError "Missing name")
      let next := if chain then
          Value.ofKind Kinds.valueWrapper [(Kinds.name, name), (Kinds.value, .cell last)]
        else d
      last ← CellId.new
      cells := cells.insert last next
    let cache ← IO.mkRef ({} : Progred.Completion.Index)
    let time (doc : Document) (matches_ : Nat) := do
      let start ← IO.monoNanosNow
      let answer ← Progred.Completion.ask rt cache {doc} site.path
      let elapsed := ((← IO.monoNanosNow) - start) / 1000
      let some types := answer | throw (IO.userError "Missing completion answer")
      let hits := types.references.toList.filter (·.2.preferred)
      unless types.heading == "Expected   Nat → Nat" && hits.length == matches_ do
        throw (IO.userError s!"Expected {matches_} matches, found {hits.length}")
      return elapsed
    let sample := {blank with cells}
    let cold ← time sample (count + 1)
    let warm ← time sample (count + 1)
    let replacement := Value.ofKind Kinds.valueWrapper
      [(Kinds.name, Value.text "square"), (Kinds.value, Value.text "changed")]
    let edited ← time {blank with cells := cells.insert square replacement} (if chain then 0 else count)
    let label := if chain then "chain" else "independent"
    IO.println s!"{count} {label}, {count + 1} matches. Cold {cold} µs, warm {warm} µs, edit {edited} µs"

end Completion

unsafe def main (args : List String) : IO Unit := do
  match args with
  | [] => Completion.run
  | ["--scale"] => Completion.scale
  | _ => throw (IO.userError "Usage: completion_probe [--scale]")
