import Progred.Skinny
import Progred.GidText

/-! Read the same graph used by the editor, evaluate a named function, and
write an offline, review-only indexed setup program. This does not connect
to a controller or issue machine instructions. -/

namespace Progred.CamExport

open Progred Lean

def namedCell (doc : Document) (name : String) : Option (CellId × Value) :=
  doc.cells.toList.find? fun (_, v) => (v.field? Kinds.name).bind Value.text? == some name

def namedCall (doc : Document) (name : String) (args : List Value) : Except String Value := do
  let some (id, defn) := namedCell doc name | throw s!"No document function named {name}"
  let params := Skinny.cellsOf (defn.field? Kinds.params)
  if params.length != args.length then throw s!"{name} expects {params.length} arguments"
  return Value.ofKind Kinds.call ((Kinds.function, .cell id) :: params.zip args)

unsafe def eval (rt : Run.Runtime) (doc : Document) (name : String) (args : List Value)
    (α : Type) (type : Expr) : IO α := do
  let v ← match namedCall doc name args with
    | .ok v => pure v | .error e => throw (IO.userError e)
  match Skinny.convert doc Builtin.library v with
  | .error e => throw (IO.userError e.message)
  | .ok (commands,term,_) =>
    match ← rt.typed α type commands term with
    | .ok v => return v
    | .error ps => throw (IO.userError (String.intercalate "\n" (ps.map (·.message))))

def readDoc (path : System.FilePath) : IO Document := do
  match ← GidText.parse (← IO.FS.readFile path) with
  | .ok doc => return doc
  | .error e => throw (IO.userError e)

end Progred.CamExport

