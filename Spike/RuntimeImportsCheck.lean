import Progred.Run

open Progred Lean

unsafe def main : IO Unit := do
  let rt ← Run.Runtime.load
  let expect := (← IO.getEnv "PROGRED_FULL_LEAN") == some "1"
  unless rt.prelude do throw (IO.userError "Runtime prelude missing")
  unless rt.env.contains ``Progred.CAD.sphere do
    throw (IO.userError "Domain prelude missing")
  unless rt.env.contains ``Lean.Meta.isDefEq == expect do
    throw (IO.userError "Unexpected ambient Lean metaprogramming module")
  IO.println (if expect then "Full trusted Lean runtime opt-in checked."
    else "Narrow default Lean runtime and CAD prelude checked.")
