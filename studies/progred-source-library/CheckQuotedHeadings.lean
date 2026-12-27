import Progred.LeanData
import Progred.GidText
open Progred
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "file")
  let .ok doc ← GidText.parse (← IO.FS.readFile file) | throw (IO.userError "parse")
  let .ok pieces := LeanData.documentPieces doc | throw (IO.userError "pieces")
  let headings := pieces.filterMap fun (id,_) => (doc.definition? id >>= (·.field? Kinds.name) >>= Value.text?)
  unless headings.contains "def «my value»" && headings.contains "theorem «my theorem»" do
    throw (IO.userError s!"Parser-derived quoted headings absent: {headings}")
  IO.println s!"Actual parser headings: {headings}"
