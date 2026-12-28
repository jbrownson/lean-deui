import Progred.LeanAuthoritative
import Progred.Builtin
import Progred.Writes

/-! Complete compiler Syntax can be sizable. Preserve all source anchors
    and command identities, but make each sealed metadata subtree a
    first-class ordinary GID cell instead of an enormous inline record.
    The generic editor only constructs derived layout trees for followed
    definitions. Thus even a folded section need not allocate an invisible
    layout tree. Raw browsing and explicit Follow retain the complete value;
    no hidden blob, special projection rule or duplicate source is involved. -/

open Lean Progred
open Progred.LeanSyntax Progred.LeanAuthoritative
namespace Progred.LeanCompilerStore

private def occupied (doc : Document) : Std.HashSet CellId :=
  let fold := fun (acc : Std.HashSet CellId) (v : Value) =>
    (GidText.mentions v).foldl (fun s c => s.insert c) acc
  doc.cells.toList.foldl (fun acc (c,v) => fold (acc.insert c) v)
    ((doc.root.map (fold {})).getD {})

private def fresh (used : IO.Ref (Std.HashSet CellId)) : IO CellId := do
  let id ← CellId.new
  unless !(← used.get).contains id &&
      !(Builtin.library.any (fun (c,_) => c == id)) do
    throw (IO.userError "Fresh compiler metadata identity collided")
  used.modify (·.insert id)
  return id

/-- Moving a subtree to a fresh definition and putting its reference
    at the original occurrence is exactly reversible at that occurrence.
    The generic write law includes every original field and list position,
    not merely the printed source or an equivalent compiler term. -/
theorem restoreOccurrence (record ast compact : Value) (path : TreePath) (id : CellId)
    (read : record.at? path = some ast)
    (write : record.set path (.cell id) = some compact) :
    compact.written path (some ast) = record := by
  have back := Value.written_back path record (some (.cell id))
  simpa [Value.written, Value.put, write, read] using back

structure Detached where
  graph : Document
  compilerCells : List CellId

/-- Move the complete existing sealed syntax value, unchanged, behind a
    fresh ordinary graph reference at precisely the original occurrence.
    Neither the source spelling leaves nor their paths are modified.
    Do not traverse the full metadata to construct a second copy. -/
def detach (doc : Document) : IO Detached := do
  check (LeanData.compilerGraphVersion? doc == some "Lean4.34/EditorSyntax1")
    "Detachment expects a V1 authoritative source graph"
  let plan ← getOK (sourcePlan doc)
  let used ← IO.mkRef (occupied doc)
  let mut stored : Array CellId := #[]
  let mut cells := doc.cells
  for id in plan.originalEntries do
    let record ← getOK (defnOf doc id)
    let (path,ast) ← getOK (astSlot record)
    let verified ← getOK (blockAst record)
    check (verified == ast && record.at? path == some ast)
      "Compiler AST occurrence differs from sealed syntax or stored path"
    let astId ← fresh used
    let some compact := record.set path (.cell astId) |
      throw (IO.userError "Could not preserve compiler AST occurrence")
    cells := cells.insert id compact |>.insert astId ast
    stored := stored.push astId
  let root ← getOK (rootOf doc)
  let some root := root.setStep (.key versionKey) (.text "Lean4.34/EditorSyntax2") |
    throw (IO.userError "Missing compiler graph version")
  return ⟨{root := some root,cells},stored.toList⟩

end Progred.LeanCompilerStore
