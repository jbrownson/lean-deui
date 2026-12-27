import Progred.Outside
import Progred.CamExport

/-! The actual fidget document's authored display scheduling contract. No
global scheduler change: all four are explicitly deferred, and analytic
is first in the same document/layout order. -/
namespace Progred.ProgressiveScheduleCheck
open Progred

def names : List String :=
  ["analytic field view","machined cube preview","knurl passes preview","CAM preview"]

private def jobCell : Outside.Job → Option CellId
  | .layer _ request =>
    match request.expression.field? Kinds.function with
    | some (.cell c) => some c
    | _ => none
  | _ => none

def check (m : Model) : IO (List String) := do
  let ids ← names.mapM fun name => do
    let some (id,_) := CamExport.namedCell m.doc name
      | throw (IO.userError s!"Missing display expression: {name}")
    pure (some id)
  let (immediate,deferred) := (Outside.jobs m).partition (!·.deferred)
  unless immediate.isEmpty && deferred.length == names.length &&
      deferred.map jobCell == ids do
    throw (IO.userError "Unexpected fidget display order: analytic must be first, all four deferred")
  return names

end Progred.ProgressiveScheduleCheck
