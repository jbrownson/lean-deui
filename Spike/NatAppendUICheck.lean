import Progred.NativeAuthoring
import Progred.LeanAuthoritative
import Progred.LeanCompile
import Lean.Meta.Eval
import Lean.Util.CollectAxioms
import Spike.Script
import Spike.Shown
import Deui.WebWire

open Lean Progred Deui
open Progred.LeanSyntax Progred.LeanCompile Progred.LeanAuthoritative Lean.Elab Lean.Meta
namespace Progred.NatAppendUICheck

private def sameDoc (a b : Document) : Bool :=
  equal a.root b.root && a.cells.toList == b.cells.toList

private def source (doc : Document) : IO String := do
  let decoded ← getOK (decodeEditor doc)
  return decoded.decoded.source

private def checkWindow (w : Boxed.Window) : IO Unit := do
  let fresh := Boxed.pieces w.setting w.m.doc w.m.seen w.m.selection
  check (w.page.pieces.length == fresh.length &&
    (w.page.pieces.zip fresh).all fun (a,b) =>
      a.fitted.extent == b.fitted.extent && a.fitted.occs == b.fitted.occs &&
      a.lines == b.lines && a.selection == b.selection && a.at_ == b.at_ &&
      a.room == b.room && plainOf a.fitted.placed == plainOf b.fitted.placed)
    "Incremental source projection differs from fresh layout"
  check w.m.log.isEmpty "Unaccounted model changes"
  check (w.m.selection.isNone || w.reading.drawn w.m) "Selection not drawn"

unsafe def play (give : Outside.Effects) (start : Boxed.Window) (keys : String) : IO Boxed.Window := do
  let mut w := start
  for e in script keys do
    let (next, left) ← Outside.given give (← give.input w e)
    check (!left) s!"Selection stranded after {keys}"
    check (Deui.run sceneEdits next.frame w.scene == next.scene) "Incremental scene differs from the actual scene"
    w := next.sent
    checkWindow w
  return w

/-- Hit an actual placed card or menu control at its marked room,
never use hand-authored pixel coordinates. -/
unsafe def click (give : Outside.Effects) (w : Boxed.Window) (target : Boxed.Target) : IO Boxed.Window := do
  let some (at_, room) := w.laid.roomOf target | throw (IO.userError "Missing actual marked UI target")
  let x := (at_.x + room.width.half).count
  let y := at_.y.count
  check (x ≥ 0 && y ≥ 0 && x < w.width.count && y < w.height.count) "UI target outside window"
  let moved ← play give w s!"~{x},{y}"
  check (moved.laid.targetAt ⟨.ofDevice x, .ofDevice y⟩ == some target) "Actual pointer did not hit intended target"
  play give moved s!"@{x},{y}"

unsafe def openDraft (give : Outside.Effects) (w : Boxed.Window) : IO Boxed.Window := do
  check (w.m.can .appendNat) "Native checked append unavailable on eligible authoritative module"
  let some menu := Menu.all[1]? | throw (IO.userError "Edit menu missing")
  let some index := menu.commands.findIdx? (· == .appendNat) | throw (IO.userError "Actual append command missing")
  let openMenu ← click give w (.menu 1)
  let draft ← click give openMenu (.menu (Menu.entryTag + index))
  check (draft.m.prompt matches some (.appendNat _)) "Actual menu click did not open the typed draft"
  return draft

private def untouched (a b : Boxed.Window) : IO Unit := do
  check (sameDoc a.m.doc b.m.doc && a.m.undo.length == b.m.undo.length &&
    a.m.redo.length == b.m.redo.length && a.m.dirty == b.m.dirty)
    "Draft/cancel/error changed source graph or history"

private def problem (w : Boxed.Window) : String :=
  match w.m.prompt with
  | some (.appendNat d) => d.problem.getD ""
  | _ => ""

private def snapshot (out : System.FilePath) (name : String) (w : Boxed.Window) : IO Unit := do
  IO.FS.writeFile (out / s!"{name}-scene.json") (WebWire.resetPacket w.scene Editor.paper).compress
  IO.FS.writeFile (out / s!"{name}-text.txt")
    (String.intercalate "\n" (w.presented.pieces.flatMap fun p => plainOf p.fitted.placed))

private def constantOf (env : Environment) (name : Name) : IO ConstantInfo := do
  let some c := env.find? name | throw (IO.userError s!"Missing checked declaration {name}")
  return c

private def axiomsOf (env : Environment) (name : Name) : IO (Array Name) := do
  let ictx := Parser.mkInputContext "" "<append-axiom-query>"
  let (result,_) ← commandAction (cmdContext ictx 0) (Command.mkState env {} opts)
    (collectAxioms name)
  return result

unsafe def evaluateNat (env : Environment) (name : Name) : IO Nat := do
  let ictx := Parser.mkInputContext "" "<nat-append-ui-semantic-query>"
  let (value,_) ← commandAction (cmdContext ictx 0) (Command.mkState env {} opts) <|
    Command.liftTermElabM do
      let e ← Term.elabTerm (mkIdent name) (some (mkConst ``Nat))
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      Meta.evalExpr Nat (mkConst ``Nat) e
  return value

unsafe def run (src gidPath out : System.FilePath) : IO Unit := do
  let doc ← loadGid gidPath
  let before ← getOK (decodeEditor doc)
  checkByteExport before (← IO.FS.readBinFile src)
  let original ← compileDecoded before
  check (!original.messages.hasErrors && (← evaluateNat original.env `keptValue) == 7)
    "Original supported native module failed"
  IO.FS.createDirAll out
  let rt ← Run.Runtime.load
  let clipboard ← Outside.Clipboard.inMemory
  let files ← Outside.Files.inMemory (some (GidText.write doc Builtin.library))
  let give := NativeAuthoring.withAppend (Outside.edits rt (← IO.mkRef {}) (← IO.mkRef []) (← IO.mkRef {}) files .none clipboard)
  let model : Model := {doc, preset := .slim, folds := ⟨LeanData.initialFolds doc, []⟩, file := some "TailAppendUI.lean.gid"}
  let (initial, left) ← Outside.given give {m := model.taken,d := ⟨1,1⟩,width := .ofDevice 1200,height := .ofDevice 800}
  check (!left) "Initial source view stranded selection"
  let initial := initial.sent
  checkWindow initial
  check (!({ doc := {}, nativeAppend := true } : Model).canAppendNat) "Ordinary graph should not offer native append"
  let disabled : Model := {doc, preset := .slim}
  check (!(disabled.can .appendNat) && (Model.perform initial.reading disabled .appendNat).prompt.isNone)
    "A model without native capability must not offer or force the trusted action"

  -- Cancellation and ordinary Return do not submit trusted authoring.
  let draft ← openDraft give initial
  let draft ← play give draft "discarded <enter>"
  check (draft.m.appendAsked.isNone && (draft.m.prompt matches some (.appendNat _))) "Ordinary Return submitted the trusted action"
  let cancelled ← click give draft (.prompt Prompt.cancelTag)
  untouched initial cancelled
  check cancelled.m.prompt.isNone "Cancel did not close draft"

  -- Invalid input is held in the transient card; actual name collision
  -- subsequently reaches the real direct compiler and fails atomically.
  let draft ← openDraft give cancelled
  let draft ← play give draft "keptValue <tab> <c-a> nope"
  let invalid ← click give draft (.prompt Prompt.acceptTag)
  untouched initial invalid
  check ((problem invalid).contains "Nat") "Invalid number did not return typed-input diagnostic"
  let corrected ← play give invalid "<c-a> 21"
  let collided ← click give corrected (.prompt Prompt.acceptTag)
  untouched initial collided
  check ((problem collided).contains "already exists") "Existing declaration collision was not rejected by native builder"
  snapshot out "collision-card" collided

  -- Correct the same draft using actual field selector + text input.
  let draft ← click give collided (.prompt Prompt.appendNameTag)
  let draft ← play give draft "<c-a> uiValue"
  snapshot out "literal-card" draft
  let first ← click give draft (.prompt Prompt.acceptTag)
  check (first.m.prompt.isNone && first.m.appendAsked.isNone && first.m.undo.length == 1 && first.m.dirty)
    "Checked literal did not commit as exactly one native history step"
  check ((← source first.m.doc) == before.decoded.source ++ "def «uiValue» : Nat := 21\n") "Literal source differs"
  let some firstId := first.m.selectedCell | throw (IO.userError "New literal occurrence was not selected")
  let ids ← getOK (rootEntries first.m.doc)
  check (ids.dropLast.getLast? == some firstId) "Selected occurrence is not the appended declaration"
  snapshot out "literal-appended" first

  -- Explicit body choice is a typed Nat.succ of an existing simple name.
  -- The native compiler validates target type/existence, not a source-line parser.
  let draft ← openDraft give first
  let draft ← play give draft "uiNext"
  let draft ← click give draft (.prompt Prompt.appendSuccessorTag)
  let draft ← play give draft "missingName"
  let badRef ← click give draft (.prompt Prompt.acceptTag)
  untouched first badRef
  check (!(problem badRef).isEmpty) "Unknown semantic reference unexpectedly accepted"
  let draft ← play give badRef "<c-a> uiValue"
  snapshot out "successor-card" draft
  -- Actual modifier + Return is the explicit keyboard confirmation.
  let second ← play give draft "<c-enter>"
  check (second.m.prompt.isNone && second.m.appendAsked.isNone && second.m.undo.length == 2 && second.m.dirty)
    "Checked successor did not commit as exactly one additional history step"
  let expected := before.decoded.source ++ "def «uiValue» : Nat := 21\n" ++ "def «uiNext» : Nat := Nat.succ «uiValue»\n"
  check ((← source second.m.doc) == expected) "Successor source differs"
  let some secondId := second.m.selectedCell | throw (IO.userError "New successor occurrence was not selected")
  let ids ← getOK (rootEntries second.m.doc)
  check (secondId != firstId && ids.dropLast.getLast? == some secondId) "Appended identities not distinct/actual"
  snapshot out "successor-appended" second

  let undone1 ← play give second "<c-z>"
  check (sameDoc undone1.m.doc first.m.doc && undone1.m.undo.length == 1 && undone1.m.redo.length == 1) "Undo successor was not atomic"
  let undone2 ← play give undone1 "<c-z>"
  check (sameDoc undone2.m.doc doc && !undone2.m.dirty && undone2.m.undo.isEmpty) "Undo literal did not restore exact original graph"
  let redone1 ← play give undone2 "<c-s-z>"
  check (sameDoc redone1.m.doc first.m.doc) "Redo literal differs"
  let redone2 ← play give redone1 "<c-s-z>"
  check (sameDoc redone2.m.doc second.m.doc && redone2.m.undo.length == 2) "Redo successor differs"

  -- Real existing File Save / Open operations through outside in-memory
  -- file effects, and a saved GID handed to actual direct frontend.
  let saved ← play give redone2 "<c-s>"
  check (!saved.m.dirty && saved.m.saveAsked.isNone) "File Save did not complete"
  let .ok serialized ← files.read "TailAppendUI.lean.gid" | throw (IO.userError "Missing saved authoritative file")
  let .ok savedDoc ← GidText.parse serialized | throw (IO.userError "Could not parse saved editor GID")
  check (sameDoc savedDoc second.m.doc) "Saved graph differs from actual editor graph"
  let openPrompt ← play give saved "<c-o>"
  let reopened ← play give openPrompt "<c-a> TailAppendUI.lean.gid <enter>"
  check (sameDoc reopened.m.doc savedDoc && !reopened.m.dirty && reopened.m.undo.isEmpty && reopened.m.redo.isEmpty)
    "Actual File Open did not restore saved graph or reset history"
  let after ← getOK (decodeEditor reopened.m.doc)
  check (after.decoded.source == expected) "Reopened source differs"
  let direct ← compileDecoded after
  check (!direct.messages.hasErrors && (← evaluateNat direct.env `uiValue) == 21 &&
    (← evaluateNat direct.env `uiNext) == 22) "Direct compiler did not elaborate actual UI-authored declarations"
  let (header,commands) ← captureTrusted after.file after.decoded.source after.moduleName
  assertCommands header commands after
  for name in [`keptValue,`keptLaw] do
    let a ← constantOf original.env name
    let b ← constantOf direct.env name
    check (a.type == b.type && a.value? true == b.value? true &&
      !(← axiomsOf direct.env name).contains `sorryAx) "Prior definition/proof differs"
  IO.FS.writeFile (out / "TailAppendUI.lean.gid") serialized
  IO.FS.writeFile (out / "TailAppendUI-export.lean") after.decoded.source
  IO.FS.writeFile (out / "verified.txt") "true\n"
  IO.println "Physical typed-menu append: cancel, invalid number, collision, unknown Nat reference, literal, successor, undo/redo, File Save/Open and direct authoritative compilation passed"

end Progred.NatAppendUICheck

unsafe def main (args : List String) : IO Unit := do
  enableInitializersExecution
  initSearchPath (← findSysroot) [".lake/build/lib/lean"]
  let [src, gid, out] := args | throw (IO.userError "Usage: nat_append_ui_check SOURCE.lean SOURCE.lean.gid EVIDENCE")
  Progred.NatAppendUICheck.run src gid out
