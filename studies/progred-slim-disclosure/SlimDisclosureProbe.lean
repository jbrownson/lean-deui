import Progred.Outside
import Progred.LeanData
import Spike.Walk
import Spike.Shown
import Deui.WebWire

/-! Native evidence for the Slim theorem projection study. This executable
is copied only into the disposable pinned checkout. It starts the same
model, runtime, projections and initial source folds as the real editor. -/
open Progred Deui

private def require (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def dumpScene (w : Boxed.Window) (out : System.FilePath)
    (width : UInt32) (expected : Nat) : IO Unit := do
  let resized := w.step (.resize width 1400)
  let lines := resized.page.pieces.flatMap fun piece => plainOf piece.fitted.placed
  let visibleProofLabels := (lines.filter (fun line =>
    line.trimAscii.toString.endsWith "Proof body")).length
  require (visibleProofLabels == expected)
    s!"Expected {expected} rendered proof captions at {width}, got {visibleProofLabels}"
  IO.FS.writeFile (out / s!"page-{width}.txt") ("\n".intercalate lines ++ "\n")
  IO.FS.writeFile (out / s!"scene-{width}x1400.json")
    (WebWire.resetPacket resized.scene Editor.paper).compress
  IO.println s!"Native layout {width}x1400: {visibleProofLabels} proof captions, {lines.length} lines"

private def lines (w : Boxed.Window) : List String :=
  w.page.pieces.flatMap fun piece => plainOf piece.fitted.placed

private def matchingProofs (w : Boxed.Window) : Nat :=
  ((lines w).filter fun line => line.trimAscii.toString == ":= by simp [mapPaths]").length

/-- Choose a real disclosure target on the proof owner's actual placed
page, not a hard-coded screen coordinate. -/
private def disclosurePoint (w : Boxed.Window) (owner : Path) : Option Point := Id.run do
  for (origin, piece) in w.page.placed do
    for (mark, at_, room) in piece.fitted.placed.rooms do
      if let .target .disclosure := mark then
        let y := -(room.ascent : Offset) + (room.height.half : Offset)
        let insidePoint := at_ + ⟨(room.width.half : Offset), y⟩
        if let some hit := Boxed.hitAt piece insidePoint then
          if hit.disclosure && hit.target.path == owner then return some (origin + insidePoint)
  return none

private def clickDisclosure (w : Boxed.Window) (owner : Path) : IO Boxed.Window := do
  let some p := disclosurePoint w owner | throw (IO.userError "Real proof disclosure glyph not found")
  let made := Boxed.pressed w.look w.m w.page p 1 0
  return (w.edited made.emitted).settled.sent

private def firstTheoremOwner (doc : Document) : Option Path := do
  let some (.list entries) := doc.root.bind (·.field? Kinds.entries) | none
  entries.toList.findSome? fun (pos, entry) => do
    let .cell id := entry | none
    let record ← doc.definition? id
    let tree ← LeanData.blockPiece? record
    guard ((LeanData.theoremParts? tree).isSome)
    return [.key Kinds.entries, .element pos, .follow]

private def foldChecks (start : Boxed.Window) (out : System.FilePath) : IO Boxed.Window := do
  let some owner := firstTheoremOwner start.m.doc | throw (IO.userError "No actual theorem path")
  let original := GidText.write start.m.doc start.m.library
  let check (w : Boxed.Window) (closed : Bool) : IO Unit := do
    require (Display.containerClosed w.m.seen.folds owner == closed) "Unexpected actual proof fold state"
    require (matchingProofs w == (if closed then 1 else 2)) "Actual proof body did not hide/reappear"
    require (w.m.undo.length == start.m.undo.length && w.m.redo.length == start.m.redo.length &&
      !w.m.dirty && GidText.write w.m.doc w.m.library == original) "A reading fold edited the graph or consumed undo"
    let occs := w.page.pieces.flatMap (·.fitted.occs)
    for field in [Kinds.name, LeanData.references, LeanData.syntaxTree] do
      require (occs.any (fun o => o.path == owner ++ [.key field])) "A real source edit/reference stop disappeared"
  let openLines := (lines start).map (·.trimAscii.toString)
  require (openLines.contains "(f : Point → Point) (rows : Rows)" &&
    openLines.contains ": (mapPaths f rows).length = rows.length")
    "Actual Toolpaths binder and conclusion reading regions were not rendered"
  check start false
  let clicked ← clickDisclosure start owner
  require (clicked.m.selection.any (·.path == owner)) "Disclosure did not select actual owner"
  check clicked true
  IO.FS.writeFile (out / "proof-collapsed-scene.json") (WebWire.resetPacket clicked.scene Editor.paper).compress
  IO.FS.writeFile (out / "proof-collapsed-page.txt") ("\n".intercalate (lines clicked) ++ "\n")
  -- Clicking a visible metadata field must not reopen generated proof text.
  let some nameOcc := (clicked.page.pieces.flatMap (·.fitted.occs)).find?
    (fun o => o.path == owner ++ [.key Kinds.name]) |
    throw (IO.userError "Name occurrence absent while folded")
  let browsing := (clicked.edited (clicked.m.select nameOcc).emitted).settled.sent
  check browsing true
  let reopened ← clickDisclosure browsing owner
  check reopened false
  let keyClosed := (reopened.step (.key Model.keyUp true App.Mods.control)).sent
  check keyClosed true
  let noUndo := (keyClosed.step (.key 122 true App.Mods.control)).sent
  check noUndo true
  let keyOpen := (noUndo.step (.key Model.keyDown true App.Mods.control)).sent
  check keyOpen false
  IO.println "Actual proof disclosure: pointer close/open, metadata selection, Ctrl-Up/Down, no undo or byte changes verified"
  return keyOpen

unsafe def main (args : List String) : IO Unit := do
  let [gidPath, sourcePath, output] := args |
    throw (IO.userError "Usage: slim_disclosure_probe SOURCE.gid SOURCE.lean EVIDENCE_DIR")
  let out : System.FilePath := output
  IO.FS.createDirAll out
  let original ← IO.FS.readBinFile sourcePath
  let .ok doc ← GidText.parse (← IO.FS.readFile gidPath) |
    throw (IO.userError "Could not read imported GID")
  let .ok pieces := LeanData.documentPieces doc |
    throw (IO.userError "Source graph does not contain valid declaration blocks")
  let mut found := 0
  for (_, piece) in pieces do
    if let some split := LeanData.theoremParts? piece then
      require (LeanData.piecesBytes split.1 ++ LeanData.piecesBytes split.2 == piece.bytes)
        "Theorem partition changed bytes"
      found := found + 1
  require (found == 4) s!"Expected the four actual Toolpaths theorem partitions, got {found}"
  let .ok before := LeanData.exportBytes doc |
    throw (IO.userError "Could not export source before layout")
  require (before == original.data.toList) "Imported GID is not exact source"
  IO.println s!"Actual source: {pieces.length} blocks; {found} theorem partitions verified"

  let rt ← Run.Runtime.load
  let memo ← IO.mkRef []
  let projections ← IO.mkRef ({} : Outside.Projections)
  let clipboard ← Outside.Clipboard.inMemory
  let files ← Outside.Files.inMemory
  let give := Outside.edits rt (← IO.mkRef {}) memo projections files .none clipboard
  let m : Model := { doc, preset := .slim, folds := {left := LeanData.initialFolds doc}, file := some gidPath }
  let initial : Boxed.Window := { m := m.taken, d := ⟨1, 1⟩, width := .ofDevice 1000, height := .ofDevice 720 }
  let w := (← Outside.given give initial).1.sent
  require (!w.m.dirty) "Reading changed the document"
  dumpScene w out 1000 found
  dumpScene w out 500 found
  let w ← foldChecks (w.step (.resize 1000 1400)).sent out
  Walk.navigation w [360, 640, 1100]
  IO.println "Native folded source: bidirectional Tab / arrows / highlight checks passed"

  let serialized := GidText.write w.m.doc w.m.library
  IO.FS.writeFile (out / "after-reader.gid") serialized
  let .ok back ← GidText.parse serialized |
    throw (IO.userError "Reader GID did not roundtrip")
  let .ok after := LeanData.exportBytes back |
    throw (IO.userError "Could not export after reader")
  require (before == after) "Reader layout or serialization changed source bytes"
  IO.FS.writeBinFile (out / "after-reader.lean") ⟨after.toArray⟩
  IO.println s!"Exact graph export after native reader: {after.length} bytes"
