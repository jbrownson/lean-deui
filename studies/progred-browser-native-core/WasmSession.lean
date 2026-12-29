import Progred.Outside
import Deui.Events
import Deui.WebWire

/-! Browser host only. The actual editor owns graph, layout, authored kind
operations and history. No native trusted compiler, file dialog, on-disk
library, local path, or native editor capability is installed here. The
static worker alone selects an exact verified fixture; this does not add
an arbitrary document upload, source execution or native service API. -/
open Lean Progred Deui
namespace Progred.WasmSession

structure Session where
  window : Boxed.Window
  effects : Outside.Effects
  async : Outside.AsyncEval
  clipboard : IO.Ref (Nat × Clip)

initialize session : IO.Ref (Option Session) ← IO.mkRef none

private def emit (j : Json) : IO Unit := IO.println ("@@PROGRED@@" ++ j.compress)

/-- A reply only for an actual accepted copy/cut, never a clipboard read
operation. Keep large exact values local; only bounded text goes outward. -/
private def copyReply (clip : Clip) : Json :=
  let (kind,text) := match clip with
    | .plain text => ("plain", text)
    | .gid text => ("gid", text)
  Json.mkObj [("kind", toJson kind), ("bytes", toJson text.utf8ByteSize),
    ("text", if text.utf8ByteSize ≤ 1048576 then toJson text else .null)]

private def frame (w : Boxed.Window) (busy : Bool) (packet : Json)
    (copied : Option Clip := none) : Json := Json.mkObj
  [("packet", packet), ("width", toJson w.width.count), ("height", toJson w.height.count),
   ("densityPixels", toJson w.d.pixels), ("densityPer", toJson w.d.per),
   ("dirty", toJson w.m.dirty), ("quit", toJson w.m.quitAsked),
   -- Historical transport metadata is not a projection selector.
   ("slim", toJson w.m.preset.projected), ("busy", toJson busy),
   ("scrubbing", toJson w.m.scrub.isSome),
   ("copy", copied.map copyReply |>.getD .null),
   ("inputAt", match w.inputAt with
      | some p => .arr #[toJson p.x.count, toJson p.y.count] | none => .null)]

private def words (j : Json) : Except String (Array UInt32) := do
  let .ok val := j.getObjVal? "words" | return #[]
  let .arr a := val | throw "Event words must be an array"
  unless a.size ≤ 65536 do throw "Too many event words"
  a.mapM fun v => do
    let n ← v.getNat?
    unless n ≤ 4294967295 do throw "Event word exceeds UInt32"
    return n.toUInt32

private def require (r : Except String α) : IO α :=
  match r with | .ok x => pure x | .error e => throw (IO.userError e)

/-- Explicit shared-core capability boundary. No trusted wrapper imports. -/
private def model (doc : Document) : Model :=
  { doc, preset := .all, file := some "document.gid",
    folds := { left := LeanData.initialFolds doc },
    nativeAppend := false, nativeEquationSwap := false, nativeCheck := false,
    nativeSource := false, nativeLibraries := false, nativeExport := false }

unsafe def startIn (rt : Run.Runtime) (source : String) : IO Unit := do
  unless (← session.get).isNone do throw (IO.userError "Open a new browser worker for a new document")
  unless source.utf8ByteSize ≤ 2097152 do throw (IO.userError "Fixture exceeds browser input limit")
  let doc ← require (← GidText.parse source)
  let async ← Outside.AsyncEval.new
  let files ← Outside.Files.inMemory
  discard <| require (← files.write "document.gid" (GidText.write doc Builtin.library))
  let clipboard ← IO.mkRef (0, Clip.plain "")
  let clip : Outside.Clipboard := {
    set := fun value => do
      clipboard.modify (fun held => (held.1 + 1, value))
      return true
    get := do return (← clipboard.get).2 }
  let effects := Outside.editsAsync rt (← IO.mkRef []) (← IO.mkRef {}) async files .none clip
  let w : Boxed.Window := { m := (model doc).taken, d := ⟨1, 1⟩, width := .ofDevice 1000, height := .ofDevice 720 }
  let w := (← Outside.given effects w).1
  session.set (some ⟨w.sent, effects, async, clipboard⟩)
  emit (frame w (← async.busy) (WebWire.resetPacket w.scene Editor.paper))

/-- Browser bootstrap uses the host-configured private Lean32 environment,
not native sysroot/SDL or file/import trust. The dynamic module archive must
contain the exact current donor Prelude closure. -/
unsafe def start (source : String) : IO Unit := do
  enableInitializersExecution
  let rt : Run.Runtime := ⟨← importModules #[{ module := `Init }, { module := `Progred.Prelude }]
    {} (loadExts := true) (level := .private), true⟩
  startIn rt source

unsafe def step (packet : String) : IO Unit := do
  let some s ← session.get | throw (IO.userError "No editor document")
  unless packet.utf8ByteSize ≤ 2097152 do throw (IO.userError "Browser step exceeds input limit")
  let j ← require (Json.parse packet)
  let op := ((j.getObjVal? "op").bind Json.getStr?).toOption.getD "events"
  if op == "export" then
    emit (Json.mkObj [("document", toJson (GidText.write s.window.m.doc s.window.m.library)),
      ("dirty", toJson s.window.m.dirty)])
  else if ["events", "resetScene", "pasteText"].contains op then
    let ws ← require (words j)
    let clipBefore ← s.clipboard.get
    if op == "pasteText" then
      let text ← require ((j.getObjVal? "text").bind Json.getStr?)
      unless text.utf8ByteSize ≤ 1048576 do throw (IO.userError "Browser paste exceeds input limit")
      unless ← s.effects.copy (Clip.plain text) do
        throw (IO.userError "Could not stage browser clipboard text")
    let w ← Outside.batch s.effects s.window (App.batches (Screen.readEvents ws).toList)
    let w := (← Outside.given s.effects w).1
    let patch := if op == "resetScene" then WebWire.resetPacket w.scene Editor.paper
      else WebWire.framePacket w.frame Editor.paper
    session.set (some { s with window := w.sent })
    let clipAfter ← s.clipboard.get
    let copied := if op == "events" && clipAfter.1 != clipBefore.1 then some clipAfter.2 else none
    emit (frame w (← s.async.busy) patch copied)
  else throw (IO.userError "Unknown browser editor operation")
end Progred.WasmSession
