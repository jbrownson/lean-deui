import Progred.LeanAuthoritative
open Progred Progred.LeanSyntax Progred.LeanCompile Progred.LeanAuthoritative
def main (args : List String) : IO Unit := do
  let [input,output,replacement] := args | throw (IO.userError "Expected GID output replacement")
  let doc ← loadGid input
  let m ← getOK (decodeEditor doc)
  check (m.moduleName == `Progred.LeanBuildMain) "Wrong root"
  let [(_,_,p)] := (← getOK (editablePaths doc)).filter (fun (_,_,p) => doc.at? p == some (.text "UInt32")) |
    throw (IO.userError "Expected unique root return-type identifier")
  let some edited := doc.set p (.text replacement) | throw (IO.userError "Missing editable type")
  let n ← getOK (decodeEditor edited)
  check (n.decoded.source == m.decoded.source.replace "IO UInt32" ("IO "++replacement) &&
    n.decoded.anchors.map Prod.snd == m.decoded.anchors.map Prod.snd)
    "Unexpected source/anchor changes"
  validateNumericTokens n
  IO.FS.writeFile output (GidText.writeCompactIds edited)
