import Progred.GidText
import Progred.Builtin
open Progred
def main (args : List String) : IO Unit := do
  let [oldPath, newPath] := args | throw (IO.userError "expected original and compact paths")
  let oldText ← IO.FS.readFile oldPath
  let newText ← IO.FS.readFile newPath
  let .ok old ← GidText.parse oldText | throw (IO.userError "original parse failed")
  let .ok new ← GidText.parse newText | throw (IO.userError "compact parse failed")
  unless old.root == new.root && old.cells.toList == new.cells.toList do
    throw (IO.userError "compact changed the actual graph")
  unless GidText.write new Builtin.library == oldText && GidText.writeCompact new Builtin.library == newText do
    throw (IO.userError "compact changed canonical serialization")
  IO.println s!"verified {new.cells.toList.length} graph cells"
