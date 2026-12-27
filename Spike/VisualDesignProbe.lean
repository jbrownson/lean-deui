import Progred.Outside
import Spike.Script
import Deui.WebWire

/- A headless screenshot probe of the actual Window/Outside editor, not
a reimplementation of its graph, projections, or layout. -/
open Progred Deui

private def demand (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

private unsafe def play (give : Outside.Effects) (w : Boxed.Window) (keys : String) : IO Boxed.Window := do
  let mut old := w
  for e in script keys do
    let next := (← Outside.given give (← give.input old e)).1
    demand (run sceneEdits next.frame old.scene == next.scene) "Incremental screen differs from current scene"
    demand (next.m.selection.isNone || next.reading.drawn next.m) "Selection is not drawn"
    old := next.sent
  return old

private def snap (out : System.FilePath) (name : String) (w : Boxed.Window) : IO Unit := do
  let path := out / s!"{name}-{w.width.count}x{w.height.count}.json"
  IO.FS.writeFile path (WebWire.resetPacket w.scene Editor.paper).compress
  IO.println s!"Captured {path}"

private unsafe def focus (give : Outside.Effects) (w : Boxed.Window) (name : String) : IO Boxed.Window := do
  let picked ← play give w ("<c-j> " ++ name)
  let next ← play give picked "<enter>"
  demand next.m.focus.isSome s!"Outline did not focus {name}"
  return next

private def sizeField (w : Boxed.Window) : Option (Path × Point) := do
  let (path, point) ← w.presented.placed.findSome? fun (base,piece) =>
    piece.fitted.placed.rooms.findSome? fun
      | (.text path,origin,room) =>
        if w.m.at? path == some (Value.f64 30) then
          some (path,w.origin + base + origin + ⟨room.width.half,0⟩)
        else none
      | _ => none
  return (path,point)

private unsafe def showValueEdit (give : Outside.Effects) (out : System.FilePath)
    (w : Boxed.Window) : IO Unit := do
  let some (path,point) := sizeField w | throw (IO.userError "Size field is not drawn")
  let focused ← play give w s!"@{point.x.count},{point.y.count}"
  demand (focused.m.selection.any (·.path == path) &&
    (sizeField focused).any (fun (p,pt) => p == path && point == pt))
    "Size field focus changed its actual placement"
  snap out "cad-focused-value" focused
  let selected ← play give focused "<c-a>"
  snap out "cad-keyboard-selection" selected
  let edited ← play give selected "36 <enter>"
  let some expected := w.m.doc.set path (.f64 36) | throw (IO.userError "Size field not editable")
  demand (edited.m.doc.root == expected.root && edited.m.doc.cells.toList == expected.cells.toList)
    "Editing the drawn size field changed something besides that graph value"
  snap out "cad-edited-value" edited
  let restored ← play give edited "<c-z>"
  demand (restored.m.doc.root == w.m.doc.root && restored.m.doc.cells.toList == w.m.doc.cells.toList)
    "CAD edit Undo did not restore exact GID"

private def checkTypography : IO Unit := do
  let docTag := "Lean.Parser.Command.moduleDoc"
  let leaf (s : String) := LeanData.Piece.leaf "token" s.toUTF8.data.toList
  let original := "/-! A careful comment.\nSecond line. -/"
  let doc := LeanData.Piece.node docTag [leaf "/-!", leaf " ", leaf "A careful comment.\nSecond line. -/"]
  let rendered := doc.readingRuns
  demand (rendered.map (·.spelling) == ["A careful comment.\nSecond line."] &&
    rendered.all (fun run => run.tag == "comment" && run.origin.isNone)) "Doc prose was not normalized only for reading"
  demand (doc.bytes == original.toUTF8.data.toList &&
    String.intercalate "" (doc.addressedRuns.map (·.spelling)) == original) "Doc prose changed exact source bytes"
  let malformed := LeanData.Piece.node docTag [leaf "/-!", leaf " unclosed"]
  demand (String.intercalate "" (malformed.readingRuns.map (·.spelling)) == "/-! unclosed") "Malformed doc lost spelling"
  for font in [Font.sans, Font.mono, Font.strong] do
    let sample := "Readable → title"
    let size := 26
    let carets := font.carets size sample
    demand (carets.size == sample.length + 1 && carets.back? == some (font.width size sample)) "Measured and caret width differ"
  demand (Font.sans.width 26 "Modern heading" != Font.strong.width 26 "Modern heading") "Semibold is not the actual bundled face"
  IO.println "Actual typography and source-preserving comment checks passed"

unsafe def main (args : List String) : IO Unit := do
  let [output] := args | throw (IO.userError "Usage: visual_design_probe OUTPUT_DIR")
  checkTypography
  let out : System.FilePath := output
  IO.FS.createDirAll out
  let rt ← Run.Runtime.load
  for (fixture,width,height) in [("editor-source",1440,900),("editor-source",1000,900),
      ("fidget-cube",1440,1000),("fidget-cube",900,1000),("fidget-cube",1000,720),
      ("evidence",1440,900),("evidence",760,900),("nonogram",1000,850),
      ("odd-squares",1000,850),("blank",1000,720),("blank",180,120)] do
    let doc ← if fixture == "blank" then pure ({} : Document) else do
      let read ← GidText.parse (← IO.FS.readFile ("examples/" ++ fixture ++ ".gid"))
      match read with
      | .ok d => pure d
      | .error e => throw (IO.userError e)
    let files ← Outside.Files.inMemory
    let give := Outside.edits rt (← IO.mkRef {}) (← IO.mkRef []) (← IO.mkRef {}) files .none (← Outside.Clipboard.inMemory)
    let file := if fixture == "blank" || fixture == "editor-source" then none else some ("examples/" ++ fixture ++ ".gid")
    let m : Model := {doc, file, folds := {left := LeanData.initialFolds doc}}
    let initial : Boxed.Window := {m := m.taken, d := ⟨1,1⟩, width := .ofDevice width, height := .ofDevice height}
    let w := (← Outside.given give initial).1.sent
    snap out fixture w
    if fixture == "fidget-cube" && width == 1000 then
      showValueEdit give out w
    if fixture == "editor-source" then
      let focused ← focus give w "mapPaths_append"
      snap out "theorem" focused
      let selected ← play give focused "<tab>"
      snap out "theorem-selection" selected
      let menu ← play give focused "<f10> <right> <right>"
      snap out "theorem-menu" menu
    if fixture == "odd-squares" then
      let selected ← play give w "<tab>"
      snap out "math-selection" selected
      let menu ← play give w "<f10>"
      snap out "math-menu" menu
    if fixture == "evidence" && width == 760 then
      let panned ← play give w (String.intercalate " " (List.replicate 70 "<wheel-right>"))
      demand (panned.across.count > 0 && panned.across.count == (w.page.width - w.setting.room).count)
        "Wide graph-authored projection cannot be panned to its right edge"
      snap out "evidence-right-edge" panned
    if fixture == "blank" then
      let picker ← play give w "<tab>"
      snap out "blank-picker" picker
