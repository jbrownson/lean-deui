import Lean
import Progred.Prelude
import Progred.Display

/-!
Running Lean at run time, from syntax built as data: no text is parsed.
Definitions are elaborated into an environment loaded once, and a term is
evaluated to its value and type as text. A syntax node carries the id of
the editor node it came from in place of a place in a file, so an error
comes back with the id of the node it's about.
-/

namespace Progred.Run

open Lean Elab Command Term Meta

/-- An error, at the editor node whose syntax it's about (0 if none). -/
structure Problem where
  node : Nat
  message : String
  deriving Repr, Inhabited

/-- A syntax tree with every node's position set to `id`. -/
partial def tagged (id : Nat) (stx : Syntax) : Syntax :=
  let info := SourceInfo.synthetic ⟨id⟩ ⟨id⟩
  match stx with
  | .node _ k args => .node info k (args.map (tagged id))
  | .atom _ v => .atom info v
  | .ident _ r v p => .ident info r v p
  | .missing => .missing

/-- A syntax tree's nodes with no position yet, given `id`; nodes that
already have one keep it, so a part tagged earlier stays its own. -/
partial def tagOuter (id : Nat) (stx : Syntax) : Syntax :=
  let info := SourceInfo.synthetic ⟨id⟩ ⟨id⟩
  let fresh : SourceInfo → SourceInfo
    | .none => info
    | i => i
  match stx with
  | .node i k args => .node (fresh i) k (args.map (tagOuter id))
  | .atom i v => .atom (fresh i) v
  | .ident i r v p => .ident (fresh i) r v p
  | .missing => .missing

/-- Lean's core library with Skinny's prelude in the ordinary runtime.
A deliberately core-only experiment may omit the document prelude. -/
structure Runtime where
  env : Environment
  prelude : Bool

/-- Choose the dynamic notebook environment deliberately. The ordinary
editor needs Init and its domain prelude, not the whole Lean metaprogram
namespace. Trusted notebooks that used the earlier ambient compiler
import can opt into it without making every document pay startup cost. -/
def Runtime.imports (found fullLean : Bool) : Array Import :=
  #[{ module := `Init }] ++ (if fullLean then #[{ module := `Lean }] else #[]) ++
    (if found then #[{ module := `Progred.Prelude }] else #[])

/-- The module tree is relative to the actual native executable, not the
current directory. In particular, launching an executable from a source
workspace must not silently fetch a different Progred library from there. -/
def Runtime.moduleRoot : IO System.FilePath := do
  let app ← IO.appPath
  let some base := app.parent.bind (·.parent)
    | throw (IO.userError s!"Cannot locate Progred runtime modules beside {app}")
  return base / "lib" / "lean"

/-- Locate the exact installed Lean runtime. Keep the original error in a
diagnostic that explains the executable's required module layout. Lean's
actual module reader still checks artifact versions and dependencies. -/
def Runtime.sysroot : IO System.FilePath := do
  let root ← try findSysroot catch e =>
    throw (IO.userError s!"Cannot locate the Lean runtime (install the pinned Lean toolchain or set LEAN_SYSROOT to its absolute install root): {e}")
  let lib ← getLibDir root
  for module in ["Init.olean", "Lean.olean"] do
    let path := lib / module
    unless ← path.pathExists do
      throw (IO.userError s!"Incomplete Lean runtime: missing {path}. Use the matching installed Lean toolchain, not a lone executable.")
  return root

/-- Native editor and compiler workers use the same required sibling
module tree. Missing Prelude cannot be rescued by an unrelated LEAN_PATH
or mistaken for a successful, degraded application startup. Trusted
compiler work may still use extra project dependency roots in LEAN_PATH. -/
def Runtime.initRequiredSearchPath : IO (System.FilePath × System.FilePath) := do
  let modules ← Runtime.moduleRoot
  let prelude := modules / "Progred" / "Prelude.olean"
  unless ← prelude.pathExists do
    throw (IO.userError s!"Incomplete Progred installation: missing {prelude}. Build with make run from the checkout, or keep the matching lib/lean tree beside bin/progred.")
  let root ← Runtime.sysroot
  initSearchPath root [modules]
  return (modules,root)

/-- Load the ordinary notebook runtime. Never open a partially functional
editor when required deployed modules are missing or fail to import.
The module reader validates the entire transitive Prelude closure. -/
unsafe def Runtime.load : IO Runtime := do
  let (modules, root) ← Runtime.initRequiredSearchPath
  enableInitializersExecution
  let full := (← IO.getEnv "PROGRED_FULL_LEAN") == some "1"
  try
    return ⟨← importModules (Runtime.imports true full) {} (loadExts := true), true⟩
  catch e =>
    throw (IO.userError s!"Cannot load the Progred runtime modules from {modules} with Lean at {root}: {e}")

/-- Explicit core-only Lean experiment. This does not load the Progred
prelude and cannot evaluate document-defined projections. Ordinary editor,
browser bridge and native workers never use this entry. -/
unsafe def Runtime.loadCore : IO Runtime := do
  let root ← Runtime.sysroot
  enableInitializersExecution
  initSearchPath root
  let full := (← IO.getEnv "PROGRED_FULL_LEAN") == some "1"
  return ⟨← importModules (Runtime.imports false full) {} (loadExts := true), false⟩

/-- One long line stands in for a source file, so a position's column is the
node id it was tagged with. -/
def context : Command.Context :=
  { fileName := "<progred>", fileMap := FileMap.ofString ("".pushn ' ' 1000000), snap? := none, cancelTk? := none }

/-- Leave soft breaks to the measured layout. Literal newlines in the
message remain hard breaks. -/
private def diagnostic (data : MessageData) : BaseIO String := do
  return (← data.format).fill.pretty UInt32.size

def problems (msgs : List Message) : IO (List Problem) :=
  msgs.filterMapM fun m => do
    if m.severity matches .error then
      return some ⟨m.pos.column, ← diagnostic m.data⟩
    else return none

/-- Runs a command action in an environment: its result, or the problems it
logged or threw, and the environment after. -/
def run (env : Environment) (x : CommandElabM α) : IO (Except (List Problem) α × Environment) := do
  let st : Command.State := Command.mkState env {} {}
  match (← (x context |>.run st).toBaseIO) with
  | .ok (a, st) =>
    let ps ← problems st.messages.toList
    return (if ps.isEmpty then .ok a else .error ps, st.env)
  | .error e =>
    let pos := (e.getRef.getPos?.map (·.byteIdx)).getD 0
    return (.error [⟨pos, ← diagnostic e.toMessageData⟩], env)

/-- A value and its type, as text, plus the raw `Progred.Value` when the
expression evaluates to one (so live layouts and 2D drawings render inline). -/
structure Shown where
  value : String
  type : String
  layout : Option Value := none
  deriving Inhabited

/-- Elaborates the commands in order, then evaluates the term: its value,
as an editable decimal for a Float or by its `Repr` or `ToString`, and its type. A function has no value to show,
only its type. When the term evaluates to a `Progred.Value`, its runtime value
is returned in `layout` so live 2D drawings and layouts render directly. -/
unsafe def Runtime.eval (rt : Runtime) (commands : Array Syntax) (term : Syntax) :
    IO (Except (List Problem) Shown) := do
  let mut env := rt.env
  for c in commands do
    let (r, env') ← run env (elabCommand c)
    match r with
    | .ok () => env := env'
    | .error ps => return .error ps
  let (r, _) ← run env <| liftTermElabM <| withoutErrToSorry do
    let t : TSyntax `term := ⟨term⟩
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    -- What couldn't be worked out is logged, not thrown: that's the error.
    if (← MonadLog.hasErrors) then return default
    if e.hasExprMVar then
      throwErrorAt term "this doesn't have a definite type: its parts don't fit together"
    let type ← instantiateMVars (← inferType e)
    let typeText := toString (← ppExpr type)
    if (← whnf type).isForall then
      return (⟨"", typeText, none⟩ : Shown)
    if rt.prelude && (← isDefEq type (mkConst ``Progred.Value)) then
      let val ← evalExpr Value (mkConst ``Progred.Value) e
      return (⟨"", typeText, some val⟩ : Shown)
    if ← isDefEq type (mkConst ``Float) then
      let val ← evalExpr Float (mkConst ``Float) e
      return (⟨Display.number val, typeText, none⟩ : Shown)
    -- By Repr if there is one, else by ToString.
    let shown ←
      try
        let s ← elabTerm (← `(toString (repr $t))) (some (mkConst ``String))
        synthesizeSyntheticMVarsNoPostponing
        instantiateMVars s
      catch _ =>
        let s ← elabTerm (← `(toString $t)) (some (mkConst ``String))
        synthesizeSyntheticMVarsNoPostponing
        instantiateMVars s
    return ⟨← evalExpr String (mkConst ``String) shown, typeText, none⟩
  return r

/-- Elaborates the commands in order, then the term, a function from a
value to a value, and gives it as one of this program's functions. -/
unsafe def Runtime.function (rt : Runtime) (commands : Array Syntax) (term : Syntax) :
    IO (Except (List Problem) (Value → Value)) := do
  if !rt.prelude then
    return .error [⟨0, "Skinny's prelude wasn't found beside the program, so projections that are functions can't run"⟩]
  let mut env := rt.env
  for c in commands do
    let (r, env') ← run env (elabCommand c)
    match r with
    | .ok () => env := env'
    | .error ps => return .error ps
  let (r, _) ← run env <| liftTermElabM <| withoutErrToSorry do
    let value := Lean.mkConst ``Progred.Value
    let type ← mkArrow value value
    let t : TSyntax `term := ⟨term⟩
    let e ← elabTerm t (some type)
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if (← MonadLog.hasErrors) then return (fun v => v : Value → Value)
    if e.hasExprMVar then throwErrorAt term "this isn't a definite function from a value to a layout"
    evalExpr (Value → Value) type e
  return r

/-- Evaluate a closed document expression to a specified Lean runtime type.
Used by external consumers of a value, rather than scraping its display text. -/
unsafe def Runtime.typed (rt : Runtime) (α : Type) (type : Expr)
    (commands : Array Syntax) (term : Syntax) : IO (Except (List Problem) α) := do
  if !rt.prelude then return .error [⟨0, "Skinny's prelude was not found"⟩]
  let mut env := rt.env
  for c in commands do
    let (r, env') ← run env (elabCommand c)
    match r with
    | .ok () => env := env'
    | .error ps => return .error ps
  let (r, _) ← run env <| liftTermElabM <| withoutErrToSorry do
    let t : TSyntax `term := ⟨term⟩
    let e ← elabTerm t (some type)
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasExprMVar then throwErrorAt term "Expression has no definite type"
    if (← MonadLog.hasErrors) then throwErrorAt term "Expression did not elaborate"
    evalExpr α type e
  return r

end Progred.Run
