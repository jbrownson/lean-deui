import Progred.LeanAuthoritative
open Lean Progred
open Progred.LeanSyntax Progred.LeanCompile Progred.LeanAuthoritative

def main (args : List String) : IO Unit := do
  let [input, out] := args | throw (IO.userError "Expected graph and evidence dir")
  let doc ← loadGid input
  let m ← getOK (decodeEditor doc)
  check (m.moduleName == `Progred.LeanBuildMain) "Wrong stage1 module"
  let paths ← getOK (editablePaths doc)
  let [(_,_,p)] := paths.filter fun (_,_,p) => doc.at? p == some (.text "0") |
    throw (IO.userError "Missing actual Stage1 return-code source field")
  for (name,text) in [("zero","0x0"),("one","1")] do
    let some edited := doc.set p (.text text) | throw (IO.userError "Missing writable source field")
    let n ← getOK (decodeEditor edited)
    validateNumericTokens n
    check (n.decoded.source == m.decoded.source.replace "return 0" ("return "++text) &&
      n.decoded.anchors.map Prod.snd == m.decoded.anchors.map Prod.snd)
      "Actual root source edit changed unrelated content or stable identities"
    IO.FS.writeFile (System.FilePath.mk out / s!"LeanBuildMain.{name}.lean.gid")
      (GidText.writeCompactIds edited)
  let root ← getOK (rootOf doc)
  let head ← getOK (cellOf (← getOK (fieldOf root headerKey)))
  let recd ← getOK (defnOf doc head)
  let (_,v) ← getOK (astSlot recd)
  let ast ← getOK (cellOf v)
  let bad := {doc with cells := doc.cells.insert ast (.blob [0])}
  check ((decodeEditor bad).isOk == false) "Tampered detached compiler AST accepted"
  IO.FS.writeFile (System.FilePath.mk out / "LeanBuildMain.tamper.lean.gid")
    (GidText.writeCompactIds bad)
  IO.println "Real 0→0x0 and 0→1 graph variants preserve source anchors; sealed detached AST tamper rejected."
