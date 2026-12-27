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
    line.trimAscii.toString == "Proof body")).length
  require (visibleProofLabels == expected)
    s!"Expected {expected} rendered proof captions at {width}, got {visibleProofLabels}"
  IO.FS.writeFile (out / s!"page-{width}.txt") ("\n".intercalate lines ++ "\n")
  IO.FS.writeFile (out / s!"scene-{width}x1400.json")
    (WebWire.resetPacket resized.scene Editor.paper).compress
  IO.println s!"Native layout {width}x1400: {visibleProofLabels} proof captions, {lines.length} lines"

unsafe def main (args : List String) : IO Unit := do
  let [gidPath, sourcePath, output] := args |
    throw (IO.userError "Usage: slim_theorem_probe SOURCE.gid SOURCE.lean EVIDENCE_DIR")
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
  let m : Model := {doc, preset := .slim,
    folds := {left := LeanData.initialFolds doc}, file := some gidPath}
  let initial : Boxed.Window := {m := m.taken, d := ⟨1, 1⟩,
    width := .ofDevice 1000, height := .ofDevice 720}
  let w := (← Outside.given give initial).1.sent
  require (!w.m.dirty) "Reading changed the document"
  dumpScene w out 1000 found
  dumpScene w out 500 found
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
