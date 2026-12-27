import Progred.Outside
import Deui.Events
import Deui.WebWire

/-! Experimental nonblocking Wasm host. The window, layout, edits and evaluation
remain genuine Lean; the browser retains only scene packets. -/
open Lean Progred Deui
namespace Progred.WasmSession

structure Session where
  window : Boxed.Window
  effects : Outside.Effects
  async : Outside.AsyncEval

initialize session : IO.Ref (Option Session) ← IO.mkRef none

private def words (j : Json) : Array UInt32 :=
  match j.getObjVal? "words" with
  | .ok (.arr a) => a.map fun v => ((v.getNat?).toOption.getD 0).toUInt32
  | _ => #[]

private def frame (w : Boxed.Window) (busy : Bool) (packet : Json) : Json := Json.mkObj
  [("packet", packet), ("width", toJson w.width.count), ("height", toJson w.height.count),
   ("densityPixels", toJson w.d.pixels), ("densityPer", toJson w.d.per),
   ("dirty", toJson w.m.dirty), ("quit", toJson w.m.quitAsked),
   ("slim", toJson (w.m.preset == .slim)), ("busy", toJson busy),
   ("inputAt", match w.inputAt with
      | some p => .arr #[toJson p.x.count, toJson p.y.count] | none => .null)]

private def emit (j : Json) : IO Unit := IO.println ("@@PROGRED@@" ++ j.compress)

unsafe def startIn (rt : Run.Runtime) (source : String) (preset : Preset := .slim) : IO Unit := do
  let doc ← match ← GidText.parse source with
    | .ok d => pure d
    | .error e => throw (IO.userError e)
  let a ← Outside.AsyncEval.new
  let files ← Outside.Files.inMemory
  let _ ← files.write "document.gid" (GidText.write doc Builtin.library)
  let effects := Outside.editsAsync rt (← IO.mkRef []) (← IO.mkRef {}) a files .none
    (← Outside.Clipboard.inMemory)
  let model : Model := { doc, preset, file := some "document.gid" }
  let w : Boxed.Window := { m := model.taken, d := ⟨1, 1⟩, width := .ofDevice 1000, height := .ofDevice 720 }
  let w := (← Outside.given effects w).1
  session.set (some ⟨w.sent, effects, a⟩)
  emit (frame w (← a.busy) (WebWire.resetPacket w.scene Editor.paper))

/-- Production-like narrow Prelude runtime with host-configured LEAN_PATH. -/
unsafe def start (source : String) (preset : Preset := .slim) : IO Unit := do
  enableInitializersExecution
  let rt : Run.Runtime := ⟨← importModules #[{ module := `Init }, { module := `Progred.Prelude }]
    {} (loadExts := true) (level := .private), true⟩
  startIn rt source preset

unsafe def startSlim (source : String) : IO Unit := start source .slim
/-- Raw compiler feasibility only: avoid a third environment import. -/
unsafe def startFromEnvironment (env : Environment) (source : String) : IO Unit :=
  startIn ⟨env, true⟩ source .slim

unsafe def step (packet : String) : IO Unit := do
  let some s ← session.get | throw (IO.userError "no session yet")
  let j ← match Json.parse packet with
    | .ok j => pure j
    | .error e => throw (IO.userError e)
  let op := ((j.getObjVal? "op").bind Json.getStr?).toOption.getD "events"
  if op == "export" then
    emit (Json.mkObj [("document", toJson (GidText.write s.window.m.doc s.window.m.library)),
      ("dirty", toJson s.window.m.dirty)])
  else
    let w ← Outside.batch s.effects s.window (App.batches (Screen.readEvents (words j)).toList)
    let w := (← Outside.given s.effects w).1
    let patch := if op == "resetScene" then WebWire.resetPacket w.scene Editor.paper
      else WebWire.framePacket w.frame Editor.paper
    session.set (some { s with window := w.sent })
    emit (frame w (← s.async.busy) patch)
end Progred.WasmSession
