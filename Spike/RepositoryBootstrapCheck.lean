import Progred.LeanAuthoritative
import Progred.Outside
import Progred.Completion
import Spike.Script
import Spike.Shown
import Deui.WebWire

/-! Dogfood an actual sole-authority implementation file through the
ordinary editor. The test writes an edited copy, never the repository
authority. The accompanying Lake test temporarily installs that copy,
observes changed downstream behavior, then restores the original. -/

open Lean Progred Deui
open Progred.LeanSyntax Progred.LeanCompile Progred.LeanAuthoritative

namespace Progred.RepositoryBootstrapCheck

def sameDoc (a b : Document) : Bool :=
  equal a.root b.root && a.cells.toList == b.cells.toList

def visibleText (w : Boxed.Window) : String :=
  String.intercalate "\n" (w.presented.pieces.flatMap fun p => plainOf p.fitted.placed)

unsafe def play (give : Outside.Effects) (start : Boxed.Window) (keys : String) :
    IO Boxed.Window := do
  let mut w := start
  for e in script keys do
    let (next, left) ← Outside.given give (← give.input w e)
    check (!left) s!"Selection stranded by {keys}"
    check (Deui.run sceneEdits next.frame w.scene == next.scene)
      "Incremental scene differs"
    w := next.sent
    check w.m.log.isEmpty "Unaccounted model changes"
  return w

def spellingPoint (w : Boxed.Window) (path : Path) : IO Point := do
  for (base,piece) in w.presented.placed do
    for (mark,origin,room) in piece.fitted.placed.rooms do
      if let .text p := mark then
        if p == path then
          let screen := w.origin + base + origin + (⟨room.width.half,0⟩ : Point)
          if screen.x.count >= 0 && screen.y.count >= 0 &&
              screen.x.count < w.width.count && screen.y.count < w.height.count then
            return screen
  throw (IO.userError "Missing visible real source spelling")

def snapshot (out : System.FilePath) (label : String) (w : Boxed.Window) : IO Unit := do
  IO.FS.writeFile (out / (label ++ ".txt")) (visibleText w)
  IO.FS.writeFile (out / (label ++ "-scene.json")) (WebWire.scene w.scene).compress

unsafe def edit (out : System.FilePath) : IO Unit := do
  let filename := "Progred/Scrub.lean.gid"
  let doc ← loadGid filename
  let initial ← getOK (decodeEditor doc)
  check (initial.moduleName == `Progred.Scrub) "Wrong production module"
  let paths ← getOK (editablePaths doc)
  let hits := paths.filter fun (_,_,p) => doc.find? Builtin.library p == some (.text "9")
  let [(_,commandPath,tokenPath)] := hits | throw (IO.userError "Missing unique scrub threshold")
  let some place := doc.location? tokenPath.dropLast
    | throw (IO.userError "Missing source leaf location")
  let focus : Display.Focus := ⟨tokenPath.dropLast, place⟩
  let rt ← Run.Runtime.load
  let clipboard ← Outside.Clipboard.inMemory
  let files ← Outside.Files.inMemory (some (← IO.FS.readFile filename))
  let give := Outside.edits rt (← IO.mkRef {}) (← IO.mkRef []) (← IO.mkRef {}) files .none clipboard
  let commandView (d : Document) : IO Boxed.Window := do
    let some place := d.location? commandPath | throw (IO.userError "Missing actual command")
    let f : Display.Focus := ⟨commandPath, place⟩
    let m : Model := {doc := d, preset := .all, focus := some f, folds := ⟨LeanData.initialFolds d, []⟩, file := some filename}
    let (w,left) ← Outside.given give
      {m := m.taken,d := ⟨1,1⟩,width := .ofDevice 1200,height := .ofDevice 800}
    check (!left) "Actual command was not navigable"
    return w.sent
  snapshot out "command-before" (← commandView doc)
  let m : Model := {doc, preset := .all, focus := some focus, file := some filename}
  let (w,left) ← Outside.given give {m := m.taken,d := ⟨1,1⟩,width := .ofDevice 1200,height := .ofDevice 800}
  check (!left) "Production source spelling was not navigable"
  let w := w.sent
  let point ← spellingPoint w tokenPath
  let current ← play give w s!"@{point.x.count},{point.y.count}"
  snapshot out "threshold-before" current
  let edited ← play give current "<c-a> 16 <enter>"
  let some expected := doc.set tokenPath (.text "16") | throw (IO.userError "Missing writable source atom")
  check (sameDoc edited.m.doc expected && edited.m.undo.length == 1 && edited.m.dirty)
    "Edit did not write exactly one existing graph field"
  let decoded ← getOK (decodeEditor edited.m.doc)
  check (decoded.decoded.source == initial.decoded.source.replace "< 9 then" "< 16 then" &&
    decoded.decoded.anchors.map (·.2) == initial.decoded.anchors.map (·.2))
    "Source edit changed unrelated bytes or stable anchor identities"
  snapshot out "threshold-after" edited
  snapshot out "command-after" (← commandView edited.m.doc)
  let back ← play give edited "<c-z>"
  check (sameDoc back.m.doc doc) "Undo did not restore the actual repository graph"
  let again ← play give back "<c-s-z>"
  let saved ← play give again "<c-s>"
  check (!saved.m.dirty && sameDoc saved.m.doc expected) "Graph save failed"
  let destination := out / "Scrub.edited.lean.gid"
  IO.FS.writeFile destination (← getOK (← files.read filename))
  check (sameDoc (← loadGid destination) expected) "Graph save changed stable identity"
  IO.println "Actual repository source: native pointer edit 9 → 16, exact stable graph, undo/redo/save verified."

end Progred.RepositoryBootstrapCheck

unsafe def main (args : List String) : IO Unit := do
  let [out] := args | throw (IO.userError "Expected evidence directory")
  IO.FS.createDirAll out
  Progred.RepositoryBootstrapCheck.edit out
