import Progred.LeanAuthoritative
open Lean Progred
open Progred.LeanSyntax Progred.LeanCompile Progred.LeanAuthoritative

/-- Parse both actual byte transports, compare every stored value/identity,
and verify complete decoded Lean Syntax including the raw source info. -/
def measured (path : System.FilePath) : IO (Document × DecodedModule) := do
  let t0 ← IO.monoNanosNow
  let doc ← loadGid path
  let t1 ← IO.monoNanosNow
  let m ← getOK (decodeEditor doc)
  let t2 ← IO.monoNanosNow
  IO.println s!"{path.fileName.getD "?"}: parse={ (t1-t0)/1000000 }ms direct-decode={ (t2-t1)/1000000 }ms"
  return (doc,m)

def main (args : List String) : IO Unit := do
  let [original,compact] := args | throw (IO.userError "CompactProbe ORIGINAL.gid COMPACT.gid")
  let (a,m) ← measured original
  let (b,n) ← measured compact
  check (equal a.root b.root && a.cells.toList == b.cells.toList)
    "Whitespace-only transport changed actual graph cells, identities or positions"
  check (m.moduleName == n.moduleName && m.decoded.anchors == n.decoded.anchors &&
    m.decoded.source == n.decoded.source && m.authoredIdentifiers == n.authoredIdentifiers)
    "Whitespace-only transport changed source/anchors/authoring metadata"
  assertCommands m.header m.commands n
  check ((GidText.write b Builtin.library) == (← IO.FS.readFile original))
    "Canonical pretty GID serialization differs"
  IO.println s!"Verified exact graph, {m.commands.size} complete commands and {m.decoded.anchors.length} source anchors; canonical pretty GID byte parity."
