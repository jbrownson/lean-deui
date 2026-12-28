import Progred.GidText.Selective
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
  let selected := GidText.writeCompactSelective doc
  let rereadSelected ← parseChecked selected
  check (same doc rereadSelected && !selected.toList.contains '\x00' &&
    GidText.writeCompactSelective rereadSelected == selected)
    s!"{label}: selective deterministic round trip changed graph"
  let outside := [("r00001", (⟨0,0⟩ : CellId))]
  let .ok shadowed := GidText.load outside selected | throw (IO.userError "Bound alias missing")
  check (same doc shadowed) s!"{label}: outside alias overrode local identity"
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

private def repeatedFixture : IO Document := do
  -- Includes undefined references, repeated record labels, tied frequencies
  -- and deliberately conflicting would-be outside binder names.
  let a : CellId := ⟨7,1⟩
  let b : CellId := ⟨7,2⟩
  let root := Value.listOf [.cell b,.cell a,.cell b,.cell a,.cell b,.cell a]
  let doc : Document := {root := some root}
  check ((GidText.aliases doc 12).map (·.1) == [a,b]) "Frequency tie is not stable ID order"
  check ((GidText.aliases doc 12).map (·.2) == ["r00001","r00002"]) "Unexpected local aliases"
  return doc

private def collisionFixture : IO Document := do
  let a : CellId := ⟨1,1⟩
  let b : CellId := ⟨2,1⟩ -- same last ten hex digits; both must remain full IDs
  let c : CellId := ⟨3,0x100001⟩ -- same last five, but distinct last ten
  let doc : Document := {root := some (Value.listOf [.cell a,.cell b,.cell c,.cell a,.cell b,.cell c,.cell a,.cell b,.cell c])}
  check (GidText.aliases doc 12 == [(c,"r0000100001")]) "Collision handling not stable or exact"
  return doc

def main (args : List String) : IO Unit := do
  roundTrip "empty document" {}
  roundTrip "equal frequency and undefined reference fixture" (← repeatedFixture)
  roundTrip "local alias suffix collision fixture" (← collisionFixture)
  roundTrip "escaped text/blob/reference fixture" (← escapeFixture)
  for path in args do
    let doc ← parseChecked (← IO.FS.readFile path)
    roundTrip path doc
