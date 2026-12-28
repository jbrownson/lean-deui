import Progred.GidText
open Progred

private def check (passed : Bool) (failure : String) : IO Unit := do
  unless passed do throw (IO.userError failure)

private def parseChecked (text : String) : IO Document := do
  match ← GidText.parse text with
  | .ok doc => pure doc
  | .error e => throw (IO.userError e)

private def same (a b : Document) : Bool :=
  equal a.root b.root && a.cells.toList == b.cells.toList

/-- Check actual graph equality, including cell and list position identities,
under both layouts. Canonical pretty text must be reproducible from compact. -/
private def roundTrip (label : String) (doc : Document) : IO Unit := do
  let pretty := GidText.write doc []
  let compact := GidText.writeCompact doc []
  let reread ← parseChecked pretty
  let rereadCompact ← parseChecked compact
  let ids := GidText.writeCompactIds doc
  let rereadIds ← parseChecked ids
  check (same doc reread && same doc rereadCompact && same doc rereadIds &&
    !ids.toList.contains '\x00') s!"{label}: graph round trip DIFFERENT"
  check (GidText.write rereadCompact [] == pretty && GidText.write rereadIds [] == pretty) s!"{label}: canonical pretty spelling changed"
  check (compact.utf8ByteSize ≤ pretty.utf8ByteSize && !compact.toList.contains '\x00')
    s!"{label}: compact layout expanded the file or retained a raw NUL"
  IO.println s!"{label}: {doc.cells.size} cells, {pretty.utf8ByteSize} bytes, round trip same; compact {compact.utf8ByteSize} bytes"

/-- Real newlines, leading/trailing spaces inside text, quote/backslash,
tab, NUL, Unicode, blobs, references and nested/empty collections all
remain data. Only formatting lines lose indentation. -/
private def escapeFixture : IO Document := do
  let id ← CellId.new
  let value := Value.text "  first line\n    next line\t\"quoted\"\\slash\x00終\r\n  "
  let root := Value.listOf [value,.cell id,.blob [0,1,255],Value.listOf [(.record .nil),Value.listOf [],value]]
  return {root := some root, cells := ({} : Std.ExtTreeMap CellId Value).insert id value}

def main (args : List String) : IO Unit := do
  roundTrip "empty document" {}
  roundTrip "escaped text/blob/reference fixture" (← escapeFixture)
  for path in args do
    let doc ← parseChecked (← IO.FS.readFile path)
    roundTrip path doc
