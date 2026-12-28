import Progred.Skinny
import Progred.GidText

/-! Read the same graph used by the editor, evaluate the selected function
by its cell identity, and write an offline, review-only indexed setup
program. This does not connect to a controller or issue machine commands. -/

namespace Progred.CamExport

open Progred Lean

def namedCells (doc : Document) (name : String) : List (CellId × Value) :=
  doc.cells.toList.filter fun (_, v) => (v.field? Kinds.name).bind Value.text? == some name

/-- A convenient display-name lookup is only valid when unambiguous.
Cell identity, never display-name order, selects the function. -/
def uniqueNamedCell (doc : Document) (name : String) : Except String (CellId × Value) :=
  match namedCells doc name with
  | [v] => .ok v
  | [] => .error s!"No document cell named {name}; specify a cell ID."
  | vs => .error s!"Ambiguous name {name}; select a cell ID: {String.intercalate ", " (vs.map fun (id,_) => id.hex)}"

def namedCell (doc : Document) (name : String) : Option (CellId × Value) :=
  (uniqueNamedCell doc name).toOption

def callAt (doc : Document) (id : CellId) (args : List Value) (lib : Library := Builtin.library) : Except String Value := do
  let some defn := doc.lookup? lib id | throw s!"No definition for cell {id.hex}"
  let params := Skinny.cellsOf (defn.field? Kinds.params)
  if params.length != args.length then throw s!"Cell {id.hex} expects {params.length} arguments"
  return Value.ofKind Kinds.call ((Kinds.function, .cell id) :: params.zip args)

def namedCall (doc : Document) (name : String) (args : List Value) : Except String Value := do
  let (id, _) ← uniqueNamedCell doc name
  callAt doc id args

unsafe def evalAt (rt : Run.Runtime) (doc : Document) (id : CellId) (args : List Value)
    (α : Type) (type : Expr) (lib : Library := Builtin.library) : IO α := do
  let v ← match callAt doc id args lib with
    | .ok v => pure v | .error e => throw (IO.userError e)
  match Skinny.convert doc lib v with
  | .error e => throw (IO.userError e.message)
  | .ok (commands,term,_) =>
    match ← rt.typed α type commands term with
    | .ok v => return v
    | .error ps => throw (IO.userError (String.intercalate "\n" (ps.map (·.message))))

unsafe def eval (rt : Run.Runtime) (doc : Document) (name : String) (args : List Value)
    (α : Type) (type : Expr) : IO α := do
  let (id,_) ← match uniqueNamedCell doc name with
    | .ok v => pure v | .error e => throw (IO.userError e)
  evalAt rt doc id args α type

def readDoc (path : System.FilePath) : IO Document := do
  match ← GidText.parse (← IO.FS.readFile path) with
  | .ok doc => return doc
  | .error e => throw (IO.userError e)

/-- The document-declared file libraries, relative to the document's
directory, precede the built-ins just as in the editor. Unlike a display
trying to show whatever it can, an export fails if a declared library
cannot be read, rather than silently using a lower-priority definition. -/
def readLibrary (file : System.FilePath) (doc : Document) : IO Library := do
  -- Static attachments carry a distinct validation policy. Do not route
  -- them through this legacy trusted reader until its strict loader is shared.
  if (doc.root.bind (·.field? Kinds.staticLibraries)).isSome then
    throw (IO.userError "Static library attachments are supported by the editor; CAM export cannot validate that metadata yet.")
  let mut library : Library := []
  let parent := file.parent.getD "."
  for name in doc.libraryPaths do
    let path : System.FilePath := name
    let resolved := if path.isAbsolute then path else parent / path
    let d ← readDoc resolved
    library := Library.merge (Library.ofDocument d) library
  return Library.merge library Builtin.library

end Progred.CamExport
