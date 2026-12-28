import Progred.StaticLibrary
import Progred.ProjectionStarter

/-! Pure regression fixtures for the selected-definition export boundary.
The native replay separately exercises real File actions and disk I/O. -/
namespace Progred.StaticLibraryCheck

open Progred

private def kindId := cell! "b17b58190a514b12a07539fe4d006001"
private def fieldId := cell! "b17b58190a514b12a07539fe4d006002"
private def unrelatedId := cell! "b17b58190a514b12a07539fe4d006003"
private def aliasId := cell! "b17b58190a514b12a07539fe4d006004"
private def peerId := cell! "b17b58190a514b12a07539fe4d006005"
private def foreignId := cell! "b17b58190a514b12a07539fe4d006006"

private def kindValue :=
  Value.ofKind Kinds.def_ [(Kinds.name,.text "Stop"),
    (Kinds.fields,Value.listOf [.cell fieldId]),
    (Kinds.projection,ProjectionStarter.layout (fun _ => "Place") [fieldId])]

-- A working notebook has an actual instance and unrelated executable
-- work, neither of which belongs in a minimal exported kind's file.
private def book : Document := {
  root := some (Value.ofKind Kinds.notebook [(Kinds.entries,Value.listOf [
    Value.ofKind kindId [(fieldId,.text "Overlook")], .cell aliasId, .cell unrelatedId])])
  cells := ({} : Std.ExtTreeMap CellId Value)
    |>.insert kindId kindValue |>.insert fieldId (Builtin.named "place")
    |>.insert unrelatedId (Value.ofKind Kinds.lambda [])
    |>.insert aliasId (.cell peerId) |>.insert peerId (.cell aliasId)
}
private def working : Model := {doc := book, nativeLibraries := true, nativeExport := true}

private def actualExport : Bool :=
  match StaticLibrary.exportPayload working kindId with
  | .error _ => false
  | .ok text =>
    match GidText.load [] text with
    | .error _ => false
    | .ok d =>
      d.root.isNone && d.cells.size == 2 && d.definition? kindId == some kindValue &&
      d.definition? fieldId == book.definition? fieldId &&
      d.definition? unrelatedId == none && d.definition? aliasId == none &&
      (LibraryAttach.validate d).isOk

#guard actualExport

-- Cycles are ordinary graph dependencies, not infinite recursion.
#guard match StaticLibrary.exportDocument working aliasId with
  | .ok d => d.root.isNone && d.cells.size == 2 &&
      d.definition? aliasId == some (.cell peerId) &&
      d.definition? peerId == some (.cell aliasId) &&
      d.definition? kindId == none
  | .error _ => false

private def aliasPath : Path :=
  let pos := ((Display.notebookEntries? book.root).bind (·.nth? 1)).map Prod.fst
  match pos with | some p => [.key Kinds.entries,.element p] | none => []

-- Selecting the reference to an alias, or its whole stored definition,
-- retains that alias's own identity, not the different cell in its value.
#guard StaticLibrary.target? {doc := book,nativeLibraries := true, nativeExport := true,selection := some {path := aliasPath}} == some aliasId
#guard StaticLibrary.target? {doc := book,nativeLibraries := true, nativeExport := true,selection := some {path := aliasPath ++ [.follow]}} == some aliasId

private def instancePath : Path :=
  let pos := ((Display.notebookEntries? book.root).bind (·.nth? 0)).map Prod.fst
  match pos with | some p => [.key Kinds.entries,.element p] | none => []

-- An inline instance isn't a selected definition. Explicitly navigate
-- to its real kind first; the now-focused local definition is a target.
#guard (StaticLibrary.target? {doc := book,nativeLibraries := true, nativeExport := true,selection := some {path := instancePath}}).isNone
private def kindFocus : Display.Focus :=
  ⟨instancePath ++ [.key Kinds.isa,.follow],⟨.cell kindId,[]⟩⟩
#guard StaticLibrary.target? {doc := book,nativeLibraries := true, nativeExport := true,focus := some kindFocus} == some kindId

-- Unrelated code does not prevent the static export, but a selected
-- executable or a closure depending on an imported cell does.
#guard !(StaticLibrary.exportDocument working unrelatedId).isOk
private def externalBook : Document :=
  {root := some (.cell kindId), cells := ({} : Std.ExtTreeMap CellId Value).insert kindId
    (Value.ofKind Kinds.def_ [(Kinds.fields,Value.listOf [.cell foreignId])])}
private def externalModel : Model :=
  {doc := externalBook, nativeLibraries := true, nativeExport := true, extraLib := ⟨[(foreignId,Builtin.named "External")]⟩}
#guard !(StaticLibrary.exportPayload externalModel kindId).isOk

-- Refusing an explicit readonly reference cannot silently retarget the
-- focused local definition containing that reference.
private def externalFocusPath : Path := [.follow]
private def externalRefPath : Path :=
  let pos := ((externalBook.definition? kindId).bind (·.field? Kinds.fields)).bind fun
    | .list items => (items.nth? 0).map Prod.fst
    | _ => none
  match pos with | some p => externalFocusPath ++ [.key Kinds.fields,.element p] | none => []
#guard (StaticLibrary.target? {
  doc := externalBook, nativeLibraries := true, nativeExport := true,
  extraLib := ⟨[(foreignId,Builtin.named "External")]⟩,
  focus := some ⟨externalFocusPath,⟨.cell kindId,[]⟩⟩,
  selection := some {path := externalRefPath}
}).isNone

private def shadowedDependency : Model :=
  {doc := book, nativeLibraries := true, nativeExport := true, extraLib := ⟨[(fieldId,Builtin.named "Shadow")]⟩}
#guard !(StaticLibrary.exportDocument shadowedDependency kindId).isOk
#guard !(StaticLibrary.exportDocument {doc := book} kindId).isOk

private def marked : Document := {book with
  root := some (Value.ofKind Kinds.notebook [(LeanData.compilerGraphVersionField,.text "unknown version")])}
#guard !(StaticLibrary.exportDocument {doc := marked,nativeLibraries := true, nativeExport := true} kindId).isOk

private def malformedPath : Document := {book with
  root := some (Value.ofKind Kinds.notebook [(Kinds.staticLibraries,.text "bad path metadata")])}
#guard !(StaticLibrary.exportPayload {doc := malformedPath,nativeLibraries := true, nativeExport := true} kindId).isOk

end Progred.StaticLibraryCheck
