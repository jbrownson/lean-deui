import Progred.Outside
import Progred.LeanInsertion

/-! Native-only bridge from the typed draft to the already checked direct
Syntax insertion API. No compiler import enters the shared editor or
browser closure. The explicitly submitted draft is consumed by the
outside-world reply, then one ordinary Model.write records the checked
graph transaction. -/
open Progred

namespace Progred.NativeAuthoring

private def sameDocument (a b : Document) : Bool :=
  a.root == b.root && a.cells.toList == b.cells.toList

/-- The checked builder preserves existing cells; update exactly the
changed and new cells and module root as one edit, or reject it whole.
Keep existing view folds and add defaults for newly introduced slots. -/
def applyTail (m : Model) (result : LeanInsertion.TailInsertion) : Except String Model := do
  let some root := result.document.root | throw "Checked append returned no module root"
  unless m.doc.cells.toList.all (fun (id, _) => (result.document.definition? id).isSome) do
    throw "Checked append unexpectedly removed a stored cell"
  let changed : List Model.Write := result.document.cells.toList.filterMap fun (id, value) =>
    if m.doc.definition? id == some value then none else some (.define id value)
  let some made := m.write (changed ++ [.set [] root]) false
    | throw "Checked append could not be applied atomically"
  unless sameDocument made.doc result.document do
    throw "Checked graph transaction differs from the validated candidate"
  let path : Path := [.key Kinds.entries, .element result.position]
  unless made.at? path == some (.cell result.command) do
    throw "Checked declaration occurrence is missing"
  let before := LeanData.initialFolds m.doc
  let additions := (LeanData.initialFolds made.doc).filter fun (p, _) =>
    !(before.any (fun (q, _) => q == p))
  let keep := fun (old : List (Path × Bool)) =>
    old ++ additions.filter (fun (p, _) => !(old.any (fun (q, _) => q == p)))
  let made := made.change (.folds { left := keep made.folds.left, right := keep made.folds.right })
  return { (made.rest path) with prompt := none, appendAsked := none, drag := none, typingRun := false, reveal := true }

/-- A failed check leaves the actual document, history and editable form
unchanged; user may correct their bounded typed input or cancel. -/
private def failed (m : Model) (draft : AppendNatDraft) (message : String) : Model :=
  { m with appendAsked := none, prompt := some (.appendNat { draft with problem := some message }), drag := none }

/-- Only a submitted, still-current draft can invoke the trusted compiler.
The native event loop owns this immutable snapshot until the reply;
no other local edit can race this synchronous bounded pilot. -/
unsafe def respond (m : Model) : IO Model := do
  let m := m.taken
  let some request := m.appendAsked | return m
  let some (.appendNat draft) := m.prompt | return { m with appendAsked := none }
  unless m.canAppendNat do
    return failed m draft "Return to the native authoritative module before appending"
  match draft.request with
  | .error e => return failed m draft e
  | .ok current =>
    if current != request then return failed m draft "The append draft changed; submit it again"
  try
    let result ← LeanInsertion.appendNatDeclaration m.doc request
    match applyTail m result with
    | .ok made => return made
    | .error e => return failed m draft e
  catch e => return failed m draft (toString e)

/-- Native GUI and native physical acceptance install this same wrapper.
The generic outside effects still own file/clipboard/layout/evaluation;
the browser never installs the trusted compiler capability. -/
unsafe def withAppend (give : Outside.Effects) : Outside.Effects := ⟨give.copy, fun m => do
  if m.nativeAppend && m.appendAsked.isNone then return ← give.respond m
  let changed ← respond { m with nativeAppend := true }
  let ordinary ← give.respond changed.taken
  return changed.emitted ++ ordinary⟩

end Progred.NativeAuthoring
