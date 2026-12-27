import Lean
open Lean

/-- Compare actual native compiler module data in separate file roots.
This checks logical declarations, not binary serialization or codegen
metadata. Compacted regions survive this short-lived process. -/
def compareModule (old new : System.FilePath) : IO Unit := do
  let (a,_) ← readModuleData old
  let (b,_) ← readModuleData new
  let mut bm : Std.HashMap Name ConstantInfo := {}
  for c in b.constants do bm := bm.insert c.name c
  let mut missing : Array String := #[]
  let mut types : Array String := #[]
  let mut values : Array String := #[]
  for c in a.constants do
    if let some d := bm[c.name]? then
      if c.type != d.type || c.levelParams != d.levelParams then
        types := types.push c.name.toString
      if c.value? true != d.value? true then
        values := values.push c.name.toString
    else missing := missing.push c.name.toString
  let names : Std.HashSet Name := a.constNames.foldl (fun s n => s.insert n) {}
  let extra := b.constNames.filter (fun n => !names.contains n)
  IO.println s!"{old.fileName.getD "?"}: stock={a.constants.size} direct={b.constants.size} missing={missing.size} extra={extra.size} differentTypes={types.size} differentValues={values.size}"
  for (k,ns) in [("missing",missing),("extra",extra.map (·.toString)),("different type",types),("different value",values)] do
    for n in ns do IO.println s!"  {k}: {n}"
  unless missing.isEmpty && extra.isEmpty && types.isEmpty && values.isEmpty do
    throw (IO.userError "Logical declaration parity differs")

def main (args : List String) : IO Unit := do
  match args with
  | [old,new] => compareModule old new
  | _ => throw (IO.userError "Compare.lean OLD.olean NEW.olean")
