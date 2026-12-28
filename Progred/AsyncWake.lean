import Lean

/-! Optional host notification of a reply that can now be polled. This
never applies an answer, changes a generation or replaces polling. The
native host may wake its event wait; other hosts need no callback. -/
namespace Progred.AsyncWake

inductive Notice where
  | first (generation : Nat)
  | progress (generation sequence : Nat)
  | finished (generation : Nat)
  | picker
  | source (generation : Nat)
  deriving Repr, DecidableEq, Inhabited

abbrev Callback := Option (Notice → IO Unit)

/-- Notification is an optimization, never a requirement for correctness.
Failure to wake leaves the existing bounded host polling in place. -/
def signal (wake : Callback) (notice : Notice) : IO Unit := do
  if let some notify := wake then
    try notify notice catch _ => pure ()

/-- A task's completion notification is a continuation of the original
task, so when it wakes the host the original task is genuinely finished
(not about to return). No extra thread is blocked waiting for the task.
Dropping the continuation reference does not cancel an eager IO task. -/
def after {α : Type} (wake : Callback) (notice : Notice) (task : Task α) : IO Unit := do
  if wake.isSome then discard <| IO.mapTask (fun _ => signal wake notice) task (sync := true)

end Progred.AsyncWake
