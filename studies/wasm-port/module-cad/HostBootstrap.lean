module
public import Lean.Environment
public section
open Lean
namespace ProgredHost
private initialize cached : IO.Ref (Option Environment) ← IO.mkRef none
private unsafe def editorEnv : IO Environment := do
  if let some e ← cached.get then return e
  enableInitializersExecution
  let e ← importModules #[{ module := `Progred.WasmSession }] {} 0
    (level := .private) (loadExts := true) (leakEnv := true)
  cached.set (some e)
  return e
private unsafe def invokeString (decl : Name) (arg : String) : IO Unit := do
  let env ← editorEnv
  match env.evalConst (String → IO Unit) {} decl (checkMeta := false) with
  | .error e => throw (IO.userError e)
  | .ok f => f arg
unsafe def start (doc : String) : IO Unit := do
  let env ← editorEnv
  match env.evalConst (Environment → String → IO Unit) {} `Progred.WasmSession.startFromEnvironment (checkMeta := false) with
  | .error e => throw (IO.userError e)
  | .ok f => f env doc
unsafe def step (packet : String) : IO Unit := invokeString `Progred.WasmSession.step packet
end ProgredHost
