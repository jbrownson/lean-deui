import Progred.Editing
import Progred.Skinny

/-!
Type information for the open picker. Ask Lean about the enclosing
expression with the selected value replaced by a hole. This request
neither evaluates user code nor changes what ordinary evaluation sees.
-/

namespace Progred.Completion

open Lean Elab Command Term Meta

/-- Keep the outer expression so that arguments on either side and
surrounding calls can constrain the hole. A named definition starts
its own scope, just as in Skinny. -/
private def enclosing (m : Model) (path : Path) : Option (Value × Path) := Id.run do
  let mut current := m.doc.root
  let mut context := none
  let mut remaining := path
  let lib := m.library
  for step in path do
    let some v := current | break
    let kind := v.kind?
    if context.isNone && [Kinds.evaluation, Kinds.lambda, Kinds.call, Kinds.let_].any
        (fun k => kind == some k) then
      context := some (v, remaining)
    remaining := remaining.drop 1
    if let (.cell c, .follow) := (v, step) then
      current := m.doc.lookup? lib c
      let k := current.bind Value.kind?
      if k == some Kinds.lambda || k == some Kinds.valueWrapper then context := none
    else current := v.pathStep? step
  return context

/-- A failed trial, including any metavariable assignments or diagnostics,
cannot affect subsequent candidates. -/
private def reference (expected : Expr) (name : Ident) : TermElabM (Option ReferenceType) := do
  let saved ← Term.saveState
  try
    let some e ← resolveId? name.raw | return none
    let type ← instantiateMVars (← inferType e)
    if type.hasMVar || type.hasSorry then return none
    let direct ← isDefEq type expected
    return some ⟨(← ppExpr type).pretty, direct⟩
  catch _ => return none
  finally saved.restore (restoreInfo := true)

private def inspect (m : Model) (path : Path) (t : Term) (known : List CellId)
    (publish : PickerTypes → IO Unit) :
    TermElabM (Option PickerTypes) := do
  let _ ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  -- A sibling's error need not prevent Lean from typing the hole.
  Core.resetMessageLog
  let some focus := (← getMCtx).findUserName? `focus | return none
  focus.withContext do
    let expected ← instantiateMVars (← focus.getType)
    if expected.hasMVar || expected.hasSorry then return none
    let display := (← ppExpr expected).pretty
    let locals := m.bindingsAt path
    let mut references := []
    for (id, _) in locals do
      if let some info ← reference expected (Skinny.ident "p_" id) then
        references := (id, info) :: references
    let lib := m.library
    let mut defined := known
    let mut env ← getEnv
    let function := (← whnf expected).isForall
    let mut extra := []
    for (c, _, d) in m.namedCells do
      if locals.any (·.1 == c) then continue
      if known.contains c then
        if let some info ← reference expected (Skinny.ident "d_" c) then
          references := (c, info) :: references
      else if d.kind? == some Kinds.valueWrapper ||
          (d.kind? == some Kinds.lambda && (function || (Skinny.cellsOf (d.field? Kinds.params)).isEmpty)) then
        extra := (c, d) :: extra
    -- The expected type and in-scope references may be useful by themselves.
    if !extra.isEmpty then publish ⟨display, references⟩
    -- A definition may have lost its last use when the user cut the
    -- reference here. An unrelated broken definition must not hide others.
    for (c, d) in extra do
      if ← IO.checkCanceled then break
      unless defined.contains c do
        let make := Skinny.define m.doc lib c d
        let .ok (_, added) := Unhygienic.run (make.run { defined }).run | continue
        let (.ok _, next) ← Run.run env (added.commands.forM elabCommand) | continue
        env := next
        defined := added.defined
      if let some info ← withEnv env (reference expected (Skinny.ident "d_" c)) then
        references := (c, info) :: references
    return some ⟨display, references⟩

private def request (rt : Run.Runtime) (m : Model) (path : Path) (expression : Value)
    (relative : Path) (publish : PickerTypes → IO Unit) : IO (Option PickerTypes) := do
  let make := Skinny.term m.doc m.library [] (some []) expression
  let .ok (t, s) := Unhygienic.run (make.run { focus := some relative }).run | return none
  let (.ok _, env) ← Run.run rt.env (s.commands.forM elabCommand) | return none
  let (result, _) ← Run.run env <| liftTermElabM <| inspect m path t s.defined publish
  return result.toOption.join

/-- The player waits for the whole answer. In the window, give Lean the
same 32 ms budget as a projection. At the deadline use whatever is ready,
without ever changing the order after the picker has appeared. -/
def ask (rt : Run.Runtime) (m : Model) (path : Path) (interactive := false) :
    IO (Option PickerTypes) := do
  if path.getLast? == some (.key Kinds.isa) || path.getLast? == some (.key Kinds.function) ||
      Model.bindingSite path then return none
  let some (expression, relative) := enclosing m path | return none
  let run := request rt m path expression relative
  unless interactive do return ← run fun _ => pure ()
  let first ← IO.mkRef none
  let task ← IO.asTask (run fun a => first.set (some a))
  let untilMs := (← IO.monoMsNow) + 32
  while !(← IO.hasFinished task) && (← IO.monoMsNow) < untilMs do IO.sleep 1
  if ← IO.hasFinished task then return task.get.toOption.join
  IO.cancel task
  return ← first.get

end Progred.Completion
