import Progred.Editing
import Progred.Skinny
import Progred.Evaluation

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

/-- Only closed Lean types leave a definition's elaboration context. Keep
the expression for Lean to compare and its printed form for the picker. -/
structure Signature where
  type : Expr
  display : String

private def signature (name : Syntax) : TermElabM (Option Signature) := do
  let some e ← resolveId? name | return none
  let type ← instantiateMVars (← inferType e)
  if type.hasMVar || type.hasSorry || type.hasLevelParam || type.hasLooseBVars then return none
  return some ⟨type, (← ppExpr type).pretty⟩

/-- A declaration with all its prerequisites. Commands for a definition
do not depend on where in the document a reference was encountered. -/
structure Declaration where
  cell : CellId
  parent : Option CellId
  request : Evaluation.Request

private def declarations (m : Model) : List Declaration := Id.run do
  let lib := m.library
  let mut out := []
  for (c, _, d) in m.namedCells do
    unless d.kind? == some Kinds.valueWrapper || d.kind? == some Kinds.lambda do continue
    let make := Skinny.define m.doc lib c d
    let .ok (_, s) := Unhygienic.run (make.run { numberNodes := false }).run | continue
    let q : Evaluation.Request := ⟨s.commands, (Skinny.ident "d_" c).raw⟩
    out := (⟨c, s.defined[1]?, q⟩ : Declaration) :: out
  return out.mergeSort fun a b => a.request.commands.size ≤ b.request.commands.size

structure Snapshot where
  env : Environment
  signature : Option Signature

/-- Each cell has a slot of Evaluation.answers_ok, retaining its last
request. The ID locates a slot. Only the exact syntax including every
transitive dependency establishes a hit. Errors obey the same rule. -/
abbrev Snapshots := Std.TreeMap CellId (Evaluation.Answers (Option Snapshot))

/-- Precisely the inputs of the declaration index. Changing a notebook
entry, including cutting the last use of a function, leaves these alone. -/
structure Source where
  cells : Std.ExtTreeMap CellId Value
  libraries : Shared Library

instance : DecidableEq Source := fun a b =>
  let same := withPtrEqDecEq a.cells b.cells fun _ => decEq a.cells b.cells
  match same, decEq a.libraries b.libraries with
  | isTrue h, isTrue k => isTrue (by cases a; cases b; simp_all)
  | isFalse h, _ => isFalse fun e => h (congrArg Source.cells e)
  | _, isFalse h => isFalse fun e => h (congrArg Source.libraries e)

variable {α : Type}

/-- Worker requests can skip even translation on an unchanged set of
definitions. A missed worker request or a whole new document is harmless. -/
def reuse {m : Type → Type} [Monad m] (build : Source → m α)
    (previous : Option (Source × α)) (source : Source) : m α := do
  if let some (old, index) := previous then
    if old = source then return index
  build source

private def replacements (α : Type) : Deui.EditStructure := ⟨α, α, fun a _ => a⟩

def indexed (build : Source → α) : Deui.Cached (replacements Source) (replacements α) where
  Cache := Source × α
  f s := let a := build s; (a, s, a)
  df old s := let a := reuse (m := Id) build (some old) s; (a, s, a)

/-- Retaining the index across root edits and picker changes gives the
same result as rebuilding it from the current cells and libraries. -/
theorem indexed_ok (build : Source → α) : (indexed build).ok := by
  intro old s
  change Source at old s
  by_cases h : old = s <;> simp [indexed, replacements, reuse, h] <;> rfl

structure Index where
  available : Option (Source × Snapshots) := none
  context : Evaluation.Answers (Option Environment) := []

abbrev Elaborate := Environment → Syntax → IO (Option Environment)

def elaborate (env : Environment) (command : Syntax) : IO (Option Environment) := do
  let (.ok _, next) ← Run.run env (elabCommand command) | return none
  return some next

/-- The shorter request can supply a persistent environment exactly
when its commands agree with the prefix. A miss runs that prefix first. -/
def resume {m : Type → Type} [Monad m] (step : α → Syntax → m α) (base : α)
    (known : Evaluation.Answers α) (commands : Array Syntax) : m α := do
  let some command := commands.back? | return base
  let (prior, _) ← Evaluation.ask (fun q => q.commands.foldlM step base) known ⟨commands.pop, .missing⟩
  step prior command

/-- For any fixed compiler step, resuming a dependency chain from any
previous snapshots agrees with running every command from the prelude. -/
theorem resume_ok (step : α → Syntax → α) (base : α) (previous : List Evaluation.Request)
    (commands : Array Syntax) :
    resume (m := Id) step base (previous.map fun q => (q, q.commands.foldl step base)) commands =
      commands.foldl step base := by
  cases h : commands.back? with
  | none =>
    rw [Array.back?_eq_none_iff.mp h]
    rfl
  | some c =>
    obtain ⟨xs, rfl⟩ := Array.back?_eq_some_iff.mp h
    let q : Evaluation.Request := ⟨xs, .missing⟩
    let run := fun r : Evaluation.Request => r.commands.foldl step base
    have one := (Evaluation.answers_ok run previous (.add q))
    have hit : (Evaluation.ask (m := Id) run (previous.map fun r => (r, run r)) q).1 = run q := by
      cases e : Evaluation.ask (m := Id) run (previous.map fun r => (r, run r)) q
      simpa [Evaluation.answers, Evaluation.edits, e] using congrArg Prod.fst one
    simp [resume]
    exact congrArg (step · c) hit

private def environments (known : Snapshots) (id : Option CellId) :
    Evaluation.Answers (Option Environment) :=
  match id with
  | none => []
  | some c => (known.getD c []).map fun (q, s) =>
    (⟨q.commands, .missing⟩, s.map (·.env))

private def advance (run : Elaborate) (env : Option Environment) (command : Syntax) :
    IO (Option Environment) := do
  let some env := env | return none
  run env command

/-- Translate from the same base for each definition. Shorter chains
come first so their environment is ready for the longer ones. -/
def definitions (rt : Run.Runtime) (m : Model) (previous : Index) (run : Elaborate := elaborate) :
    IO Index := do
  let source : Source := ⟨m.doc.cells, m.extraLib⟩
  let build (inputs : Source) : IO Snapshots := do
    let old := (previous.available.map Prod.snd).getD {}
    let mut next : Snapshots := {}
    for d in declarations { doc := { cells := inputs.cells }, extraLib := inputs.libraries } do
      let known := next
      let compile (q : Evaluation.Request) : IO (Option Snapshot) := do
        let some env ← resume (advance run) (some rt.env) (environments known d.parent) q.commands
          | return none
        let (result, _) ← Run.run env <| liftTermElabM <| signature q.term
        return some ⟨env, result.toOption.join⟩
      let (_, answers) ← Evaluation.ask compile (old.getD d.cell []) d.request
      next := next.insert d.cell (Evaluation.keep answers 1)
    return next
  let next ← reuse build previous.available source
  return { previous with available := some (source, next) }

/-- Prefer only references whose types Lean finds definitionally equal.
A miss is inconclusive, for example when Lean could insert a coercion.
A comparison cannot affect the following one. A type referring to a
document constant can only be compared where that constant is available. -/
private def compareType (expected : Expr) (s : Signature) : TermElabM ReferenceHint := do
  let env ← getEnv
  let direct ← if s.type.getUsedConstants.all env.contains then
      try withoutModifyingState (isDefEq s.type expected)
      catch _ => pure false
    else pure false
  return ⟨s.display, direct⟩

private def inspect (m : Model) (path : Path) (t : Term) (snapshots : Snapshots) :
    TermElabM (Option PickerHints) := do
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
    let mut references : Std.TreeMap CellId ReferenceHint := {}
    for (id, _) in locals do
      if let some s ← signature (Skinny.ident "p_" id).raw then
        references := references.insert id (← compareType expected s)
    for (id, answers) in snapshots do
      if locals.any (·.1 == id) then continue
      if let some (_, some ⟨_, some s⟩) := answers.head? then
        references := references.insert id (← compareType expected s)
    return some ⟨"Expected   " ++ display, references⟩

/-- A label argument takes a cell identity. The string passed across to
Lean encodes that identity and is never an expected type for the editor. -/
def context? (m : Model) (path : Path) : Option (Value × Path) := do
  if path.getLast? == some (.key Kinds.isa) || path.getLast? == some (.key Kinds.function) ||
      Model.bindingSite path || path.getLast?.any (fun
        | .key k => Builtin.labelParams.contains k
        | _ => false) then none
  else enclosing m path

/-- The enclosing term is elaborated in a persistent Lean environment.
Its declarations are separate from the candidates, so an ill-typed
candidate never prevents the rest of the list from being checked. -/
def ask (rt : Run.Runtime) (cache : IO.Ref Index) (m : Model) (path : Path) :
    IO (Option PickerHints) := do
  let some (expression, relative) := context? m path | return none
  let make := Skinny.term m.doc m.library [] (some []) expression
  let .ok (t, s) := Unhygienic.run (make.run { focus := some relative, numberNodes := false }).run | return none
  let previous ← cache.get
  let ready ← definitions rt m previous
  let some (_, snapshots) := ready.available | return none
  let load (q : Evaluation.Request) :=
    resume (advance elaborate) (some rt.env) (environments snapshots s.defined[1]?) q.commands
  let known := environments snapshots s.defined.head? ++ previous.context
  let (env, contexts) ← Evaluation.ask load known ⟨s.commands, .missing⟩
  let index := { ready with context := Evaluation.keep contexts 1 }
  cache.set index
  let some env := env | return none
  let (result, _) ← Run.run env <| liftTermElabM <| inspect m path t snapshots
  return result.toOption.join

end Progred.Completion
