import Progred.NativeCheck
import Progred.LeanAuthoritative
import Progred.Spec
import Spike.Script
import Spike.Shown
import Deui.WebWire

open Progred Deui
open Progred.LeanSyntax Progred.LeanCompile Progred.LeanAuthoritative
namespace Progred.NativeCheckUICheck

private def require (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def sameDoc (a b : Document) : Bool :=
  a.root == b.root && a.cells.toList == b.cells.toList

private def sameDocs (a b : List Document) : Bool :=
  a.length == b.length && (a.zip b).all (fun (x,y) => sameDoc x y)

private def sameTrail (a b : List Visit) : Bool :=
  a.length == b.length && (a.zip b).all (fun (x,y) => x.focus == y.focus && x.selection == y.selection)

private def unchanged (a b : Boxed.Window) : IO Unit :=
  require (sameDoc a.m.doc b.m.doc && sameDocs a.m.past b.m.past && sameDocs a.m.future b.m.future &&
    a.m.undo.length == b.m.undo.length && a.m.redo.length == b.m.redo.length && a.m.dirty == b.m.dirty)
    "Check changed unsaved graph, undo/redo, or dirty status"

private def sameView (a b : Boxed.Window) : IO Unit := do
  unchanged a b
  require (a.m.focus == b.m.focus && a.m.selection == b.m.selection &&
    a.m.folds == b.m.folds && sameTrail a.m.trail b.m.trail) "Check changed actual reading location or navigation history"

private def checkWindow (w : Boxed.Window) : IO Unit := do
  require w.m.log.isEmpty "Unaccounted model changes"
  require (w.m.selection.isNone || w.reading.drawn w.m) "Selection not drawn"
  let fresh := Boxed.pieces w.setting w.m.doc w.m.seen w.m.selection
  require (w.page.pieces.length == fresh.length &&
    (w.page.pieces.zip fresh).all (fun (a,b) => a.fitted.extent == b.fitted.extent &&
      a.fitted.occs == b.fitted.occs && a.lines == b.lines && a.selection == b.selection &&
      a.at_ == b.at_ && a.room == b.room && plainOf a.fitted.placed == plainOf b.fitted.placed))
    "Incremental editor differs from fresh projection"

private unsafe def play (give : Outside.Effects) (start : Boxed.Window) (keys : String) : IO Boxed.Window := do
  let mut w := start
  for e in script keys do
    let (next, left) ← Outside.given give (← give.input w e)
    require (!left) s!"Selection stranded after {keys}"
    require (Deui.run sceneEdits next.frame w.scene == next.scene) "Incremental scene differs"
    w := next.sent
    checkWindow w
  return w

private unsafe def click (give : Outside.Effects) (w : Boxed.Window) (target : Boxed.Target) : IO Boxed.Window := do
  let some (at_, room) := w.laid.roomOf target | throw (IO.userError "Missing marked UI target")
  let x := (at_.x + room.width.half).count
  let y := at_.y.count
  require (x ≥ 0 && y ≥ 0 && x < w.width.count && y < w.height.count) "UI target outside window"
  let moved ← play give w s!"~{x},{y}"
  require (moved.laid.targetAt ⟨.ofDevice x, .ofDevice y⟩ == some target) "Pointer hit different UI target"
  play give moved s!"@{x},{y}"

private def browser (w : Boxed.Window) : IO Browser := do
  let some (.browse b) := w.m.prompt | throw (IO.userError "Expected actual check browser")
  pure b

private def reportAt (w : Boxed.Window) : IO CheckReport := do
  let b ← browser w
  let .checkResults report := b.view | throw (IO.userError "Expected check result page")
  pure report

private def snap (out : System.FilePath) (name : String) (w : Boxed.Window) : IO Unit :=
  IO.FS.writeFile (out / (name ++ "-scene.json")) (WebWire.resetPacket w.scene Editor.paper).compress

/-- Put an actual editable source leaf in view using the same generic
focus location that the authoritative editor uses for numeric edits. -/
private unsafe def editToken (give : Outside.Effects) (w : Boxed.Window) (path : Path) (text : String) : IO Boxed.Window := do
  let holder := path.dropLast
  let some place := w.m.doc.location? holder | throw (IO.userError "Missing editable source location")
  let f : Display.Focus := ⟨holder,place⟩
  let model := ((w.m.taken.change (.select none)).change (.focus (some f)))
  let (focused,left) ← Outside.given give (w.edited model.emitted).settled
  require (!left) "Source token focus stranded selection"
  let focused := focused.sent
  for (base,piece) in focused.presented.placed do
    for (mark,origin,room) in piece.fitted.placed.rooms do
      if let .text p := mark then
        if p == path then
          let point := focused.origin + base + origin + (⟨room.width.half,0⟩ : Point)
          if point.x.count ≥ 0 && point.y.count ≥ 0 && point.x.count < focused.width.count &&
               point.y.count < focused.height.count then
            let selected ← play give focused s!"@{point.x.count},{point.y.count}"
            require (selected.m.selection.any (·.path == path)) "Pointer did not select actual spelling"
            let edited ← play give selected ("<c-a> " ++ text ++ " <enter>")
            require (edited.m.at? path == some (.text text) && edited.m.dirty) "Source token did not edit"
            return edited
  throw (IO.userError "Missing visible editable source token")

private unsafe def openCheck (give : Outside.Effects) (w : Boxed.Window) : IO Boxed.Window := do
  let some edit := Menu.all[1]? | throw (IO.userError "Expected actual Edit menu")
  let some index := edit.commands.findIdx? (· == .checkLean) | throw (IO.userError "Missing actual Check command")
  let opened ← click give w (.menu 1)
  let draft ← click give opened (.menu (Menu.entryTag + index))
  require ((← browser draft).view == .checkLean && !draft.m.checkAsked) "Menu did not open trusted consent"
  sameView w draft
  pure draft

private unsafe def submit (give : Outside.Effects) (w : Boxed.Window) : IO Boxed.Window := do
  let t ← IO.monoMsNow
  let report ← click give w (.prompt Model.browserRow)
  IO.println s!"Actual direct check + UI reply: {(← IO.monoMsNow) - t}ms"
  require (!report.m.checkAsked) "Native check request not consumed"
  sameView w report
  pure report

unsafe def main (args : List String) : IO Unit := do
  let [input, out] := args | throw (IO.userError "Usage: native_check_ui_check AUTHORITATIVE.lean.gid EVIDENCE")
  let out : System.FilePath := out
  IO.FS.createDirAll out
  let doc ← loadGid input
  let paths ← getOK (editablePaths doc)
  let some (_,_,spare) := paths.find? (fun (_,_,p) => doc.find? Builtin.library p == some (.text "42")) |
    throw (IO.userError "No actual spare numeral")
  let commands ← getOK (rootEntries doc)
  let some baseId := commands.find? (fun id => (doc.shown Builtin.library id).contains "baseValue") |
    throw (IO.userError "Missing actual base declaration cell")
  let some theoremId := commands.find? (fun id => (doc.shown Builtin.library id).contains "baseLaw") |
    throw (IO.userError "Missing actual theorem cell")
  let some (_,_,base) := paths.find? (fun (_,cmd,p) =>
    (doc.location? cmd).any (·.start == .cell baseId) &&
      doc.find? Builtin.library p == some (.text "7")) |
    throw (IO.userError "No actual base numeral")
  let original := GidText.writeCompact doc Builtin.library
  let rt ← Run.Runtime.load
  let files ← Outside.Files.inMemory (some original)
  let clipboard ← Outside.Clipboard.inMemory
  let ordinary := Outside.edits rt (← IO.mkRef {}) (← IO.mkRef []) (← IO.mkRef {}) files .none clipboard
  let give := NativeCheck.withCheck ordinary
  let folds := LeanData.initialFolds doc
  let m : Model := {doc, preset := .slim, folds := ⟨folds, []⟩, file := some "NativeCheckUI.lean.gid"}
  let initial : Boxed.Window := {m := m.taken, d := ⟨1,1⟩, width := .ofDevice 1200, height := .ofDevice 900}
  let start := (← Outside.given give initial).1.sent
  require (start.m.can .checkLean && !m.can .checkLean &&
    (Model.perform initial.reading m .checkLean).prompt.isNone) "Native capability gate failed"
  let forged ← NativeCheck.respond {m with checkAsked := true, prompt := some (.browse {view := .checkLean})}
  require (!forged.checkAsked && forged.prompt == some (.browse {view := .checkLean}) &&
    sameDoc forged.doc doc) "Disabled native check accepted a forced request"
  require (!({nativeCheck := true} : Model).can .checkLean) "Ordinary graph offered direct check"
  let originalDraft ← openCheck give start
  snap out "check-consent" originalDraft
  let cancelled ← play give originalDraft "<esc>"
  sameView start cancelled
  require cancelled.m.prompt.isNone "Escape did not cancel without compiling"

  -- First valid change leaves the saved graph untouched. Edit twice,
  -- then undo once to also verify a nonempty redo stack survives check.
  let valid ← editToken give cancelled spare "43"
  let editedAgain ← editToken give valid spare "44"
  let valid ← play give editedAgain "<c-z>"
  require (valid.m.at? spare == some (.text "43") && valid.m.dirty &&
    !valid.m.undo.isEmpty && !valid.m.redo.isEmpty) "Expected a real dirty valid graph with redo"
  let draft ← openCheck give valid
  let accepted ← submit give draft
  let acceptedReport ← reportAt accepted
  require (acceptedReport.checked && acceptedReport.errors == 0 && acceptedReport.warnings > 0 &&
    acceptedReport.diagnostics.any (fun d => d.severity == .warning && d.message.contains "sorry"))
    "Valid unsaved Lean graph did not elaborate or sorry warning was hidden"
  require ((Graph.checkTitle acceptedReport).contains "warnings") "Warning status misrepresented as proof-clean"
  snap out "check-valid-warning" accepted
  -- Only the regression export here, not a File Save by the editor:
  -- the ARM64 gate checks these exact unsaved graphs with its linked Main
  -- child entry and compares the structured diagnostic response.
  IO.FS.writeFile (out / "valid-unsaved.gid") (GidText.writeCompact valid.m.doc Builtin.library)
  IO.FS.writeFile (out / "valid-report.json") (CheckReport.toWire acceptedReport).compress
  let valid ← play give accepted "<esc>"
  let invalid ← editToken give valid base "8"
  require (invalid.m.at? base == some (.text "8") && invalid.m.dirty) "Expected real unsaved invalid edit"
  let draft ← play give invalid "<c-s-k>"
  require ((← browser draft).view == .checkLean && !draft.m.checkAsked) "Shortcut did not ask consent"
  let rejected ← submit give draft
  let report ← reportAt rejected
  require (!report.checked && report.errors > 0) "Check used saved source instead of the actual invalid edited graph"
  let some index := report.diagnostics.findIdx? (fun d => d.severity == .error && d.command == some theoremId) |
    throw (IO.userError "Actual compiler did not map proof failure to stable theorem cell")
  let some diagnostic := report.diagnostics[index]? | throw (IO.userError "Missing actual proof failure")
  require (diagnostic.range.isSome && !diagnostic.message.isEmpty) "Mapped compiler diagnostic lacks actual range/message"
  snap out "check-rejected" rejected
  IO.FS.writeFile (out / "invalid-unsaved.gid") (GidText.writeCompact invalid.m.doc Builtin.library)
  IO.FS.writeFile (out / "invalid-report.json") (CheckReport.toWire report).compress
  let detail ← click give rejected (.prompt (Model.browserRow + index))
  let b ← browser detail
  require (b.view == .checkDiagnostic report index) "Diagnostic row did not open actual message detail"
  let rows := detail.m.browseRows b
  let some copyIndex := rows.findIdx? (fun r => r.name == "Copy diagnostic") |
    throw (IO.userError "Diagnostic lacks copy affordance")
  let copied ← click give detail (.prompt (Model.browserRow + copyIndex))
  let .plain copiedMessage ← clipboard.get | throw (IO.userError "Diagnostic copy was not text")
  require (copiedMessage == diagnostic.message) "Copy did not provide exact compiler diagnostic"
  sameView invalid copied
  snap out "check-diagnostic" copied
  let b ← browser copied
  let some jumpIndex := (copied.m.browseRows b).findIdx? (fun row => row.name == "Go to declaration") |
    throw (IO.userError "Mapped diagnostic has no actual navigation")
  let some expected := Graph.sourceDeclaration? copied.m theoremId | throw (IO.userError "Mapped theorem disappeared")
  let jumped ← click give copied (.prompt (Model.browserRow + jumpIndex))
  unchanged invalid jumped
  require (jumped.m.prompt.isNone && jumped.m.focus == some expected && jumped.m.selection.isNone &&
    jumped.m.trail.length == invalid.m.trail.length + 1) "Diagnostic did not focus its actual canonical declaration"
  snap out "check-target" jumped
  let back ← play give jumped "<c-[>"
  unchanged invalid back
  require (back.m.focus == invalid.m.focus && back.m.selection.map (·.path) == invalid.m.selection.map (·.path) &&
    sameTrail back.m.trail invalid.m.trail) "Back did not restore actual source-edit location"
  let recovered ← play give back "<c-z>"
  require (recovered.m.at? spare == some (.text "43") && recovered.m.at? base == some (.text "7") &&
    recovered.m.dirty && !recovered.m.redo.isEmpty) "Undo did not restore the valid dirty graph"
  let draft ← play give recovered "<c-s-k>"
  let recoveredReport ← submit give draft
  require ((← reportAt recoveredReport).checked) "Restored unsaved graph did not elaborate"
  let .ok saved ← files.read "NativeCheckUI.lean.gid" | throw (IO.userError "Saved graph unavailable")
  require (saved == original) "Check wrote the saved file"
  let finished ← play give recoveredReport "<esc>"
  sameView recovered finished
  require finished.m.prompt.isNone "Transient check report survived dismissal"
  IO.FS.writeFile (out / "verified.txt") "true\n"
  IO.println "Actual native trusted check: cancel, dirty valid with warnings, dirty proof failure, exact compiler diagnostic copy, canonical declaration/Back, Undo and recheck, no saved-file writes or history changes passed"

end Progred.NativeCheckUICheck

unsafe def main (args : List String) : IO Unit := do
  if let ["--trusted-check-worker", input, output] := args then Progred.NativeCheck.worker input output
  else Progred.NativeCheckUICheck.main args
