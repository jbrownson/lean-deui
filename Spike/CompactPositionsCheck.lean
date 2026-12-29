import Progred.GidText.CompactPositions
import Progred.LeanAuthoritative
import Progred.LeanCompile

open Lean Progred Progred.GidText Progred.LeanSyntax Progred.LeanCompile Progred.LeanAuthoritative

private def sameDoc (a b : Document) : Bool :=
  equal a.root b.root && a.cells.toList == b.cells.toList

-- A real, intentionally noncanonical position sequence; the next
-- position follows the original second element and is not generated
-- by respreading the existing list. Cover arbitrary blobs and text too.
private def fixture : IO Unit := do
  let base := Position.spread 2
  let p := Position.between base.getLast? none
  let vals := [Value.text ("quotes: \" \\ \n \t " ++ String.singleton '\x00' ++ " «λ»"), .blob [0,255], .cell ⟨0,17⟩]
  let keys := base ++ [p]
  check (keys != Position.spread 3) "Expected a noncanonical list"
  let positioned := Value.list (Ordered.ofList (keys.zip vals))
  let canonical := Value.listOf vals
  let doc : Document := {root := some (Value.listOf [canonical,positioned, .blob [], .list .nil])}
  let encoded ← getOK (CompactPositions.writeChecked doc)
  check (!encoded.toList.contains '\x00') "Unexpected raw NUL in optional encoding"
  let mixed := GidText.load [] "{ \"root\": [0x55: \"a\", \"b\"] }"
  check (!mixed.isOk) "Mixed implicit and explicit positions accepted"
  let back ← getOK (GidText.load [] encoded)
  check (sameDoc doc back) "Noncanonical/fresh positions changed"
  let old ← getOK (GidText.load [] (writeCompactSelective doc))
  check (sameDoc doc old) "Old explicit representation changed"

unsafe def main (args : List String) : IO Unit := do
  if args == ["--fixture"] then
    fixture
    return
  if args.head? == some "--generic" then
    check (!args.tail.isEmpty) "Missing ordinary GID fixture"
    for input in args.tail do
      let d ← getOK (← GidText.parse (← IO.FS.readFile input))
      let written ← getOK (CompactPositions.writeChecked d)
      check (!written.toList.contains '\x00') "Raw NUL"
      check (sameDoc d (← getOK (GidText.load [] written))) "Ordinary document changed"
    return
  let [mode,input,output] := args | throw (IO.userError "Usage: compact_positions_check MODE INPUT OUTPUT")
  let start ← IO.monoMsNow
  let raw ← IO.FS.readFile input
  let doc ← getOK (GidText.load [] raw)
  let readMs := (← IO.monoMsNow)-start
  let start ← IO.monoMsNow
  let written ← IO.mkRef (if mode == "candidate" then CompactPositions.writeImplicitPositions doc
      else writeCompactSelective doc)
  let text ← written.get
  let writeMs := (← IO.monoMsNow)-start
  let start ← IO.monoMsNow
  let restored ← getOK (GidText.load [] text)
  let parseMs := (← IO.monoMsNow)-start
  check (sameDoc doc restored) "Different roots, cells or occurrence positions"
  check (!text.toList.contains '\x00') "NUL in encoded GID"
  -- This is an independent decoding/complete compiler-Syntax/source gate,
  -- not just a text comparison or a kernel theorem on a different graph.
  let before ← getOK (decodeEditor doc)
  let after ← getOK (decodeEditor restored)
  assertCommands before.header before.commands after
  check (before.moduleName == after.moduleName && before.file == after.file &&
    before.decoded.anchors == after.decoded.anchors &&
    before.authoredIdentifiers == after.authoredIdentifiers &&
    before.authoredNumerals == after.authoredNumerals &&
    before.decoded.source == after.decoded.source) "Exact compiler metadata changed"
  check ((← getOK (LeanData.exportBytes doc)) == (← getOK (LeanData.exportBytes restored)))
    "Exact projected source changed"
  check (mode == "candidate" || mode == "baseline") "Unknown mode"
  IO.FS.writeFile output text
  IO.println s!"METRICS bytes={text.utf8ByteSize} originalReadMs={readMs} writeMs={writeMs} rereadMs={parseMs} cells={doc.cells.size} retainedPositions={CompactPositions.retainedPositions restored}"
