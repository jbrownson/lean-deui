import Progred.LeanAuthoritative.Capture
import Progred.LeanCompilerStore

open Lean Progred
open Progred.LeanSyntax Progred.LeanCompile Progred.LeanAuthoritative Progred.LeanCompilerStore

private def same (a b : Document) : Bool :=
  equal a.root b.root && a.cells.toList == b.cells.toList

/-- Comparing the exact original inline graph, not only exported characters,
    guards every original identity and position, and every source occurrence. -/
private def restore (packed : Detached) : Except String Document := do
  let doc := packed.graph
  let plan ← sourcePlan doc
  let mut cells := doc.cells
  let mut seen : List CellId := []
  for id in plan.originalEntries do
    let record ← defnOf doc id
    let (path,metadata) ← astSlot record
    let astId ← cellOf metadata
    unless packed.compilerCells.contains astId && !seen.contains astId do
      throw "Wrong detached compiler AST identity"
    let value ← defnOf doc astId
    let some restored := record.set path value | throw "Could not restore compiler AST"
    let _ ← blockAst restored
    cells := cells.insert id restored
    seen := astId :: seen
  unless seen.length == packed.compilerCells.length do throw "Unreferenced detached AST"
  for id in packed.compilerCells do cells := cells.erase id
  let root ← rootOf doc
  let some root := root.setStep (.key versionKey) (.text "Lean4.34/EditorSyntax1") |
    throw "Missing compiler version"
  return {root := some root,cells}

unsafe def main (args : List String) : IO Unit := do
  let [src,out] := args | throw (IO.userError "Usage: compiler_store_check SOURCE OUT")
  let out := System.FilePath.mk out
  IO.FS.createDirAll out
  enableInitializersExecution
  initSearchPath (← findSysroot) [".lake/build/lib/lean"]
  let bytes ← IO.FS.readBinFile src
  let some source := String.fromUTF8? bytes | throw (IO.userError "Bad UTF-8 source")
  let moduleName ← moduleNameOfFileName ⟨src⟩ (some (← IO.currentDir))
  let start ← IO.monoMsNow
  let capture ← captureSource src source moduleName true
  check capture.problem.isNone ("Source capture failed: " ++ capture.problem.getD "")
  let raw ← makeDocument src moduleName source capture.header capture.commands
  let original ← getOK (toEditor raw capture.refs (some src))
  let decoded ← getOK (decodeEditor original)
  assertCommands capture.header capture.commands decoded
  checkByteExport decoded bytes
  IO.println s!"Original capture + editable + direct syntax: {(← IO.monoMsNow)-start}ms, {original.cells.size} cells"
  let originalText := GidText.writeCompactIds original
  IO.FS.writeFile (out / "original.lean.gid") originalText
  IO.println s!"Original exact full-ID payload {originalText.utf8ByteSize} bytes"
  let start ← IO.monoMsNow
  let packed ← detach original
  let packMs := (← IO.monoMsNow)-start
  let restored ← getOK (restore packed)
  check (same restored original) "Detachment inverse changed original graph identities or values"
  let checkDecoded ← getOK (decodeEditor packed.graph)
  assertCommands capture.header capture.commands checkDecoded
  checkByteExport checkDecoded bytes
  check ((← getOK (LeanData.exportBytes packed.graph)) == bytes.data.toList)
    "Detached graph altered actual source projection bytes"
  let start ← IO.monoMsNow
  let encodedRef ← IO.mkRef (GidText.writeCompactIds packed.graph)
  let encoded ← encodedRef.get
  let writeMs := (← IO.monoMsNow)-start
  let start ← IO.monoMsNow
  let reread ← getOK (← GidText.parse encoded)
  let readMs := (← IO.monoMsNow)-start
  check (same reread packed.graph) "Detached file changed identities through text"
  let rereadDecoded ← getOK (decodeEditor reread)
  assertCommands capture.header capture.commands rereadDecoded
  checkByteExport rereadDecoded bytes
  let restored ← getOK (restore { packed with graph := reread })
  check (same restored original) "Detached file changed exact original graph"
  -- A direct edit of the first-class metadata is caught by the exact same
  -- structural guard, not by excluding the cell from graph operations.
  let some id := packed.compilerCells.head? | throw (IO.userError "No metadata definition")
  let changed : Document := {reread with cells := reread.cells.insert id (.blob [0])}
  check (decodeEditor changed).isOk.not "Tampered detached AST passed compiler validation"
  let cycle : Document := {reread with cells := reread.cells.insert id (.cell id)}
  check (decodeEditor cycle).isOk.not "Cyclic detached AST passed compiler validation"
  IO.FS.writeFile (out / "detached.lean.gid") encoded
  IO.println s!"Detached: pack {packMs}ms write {writeMs}ms read {readMs}ms; {packed.graph.cells.size} cells; {packed.compilerCells.length} AST cells; {encoded.utf8ByteSize} bytes; exact restore/direct Syntax and bytes/tamper/cycle passed"
  IO.FS.writeFile (out / "verified.txt") "true\n"
