import Progred.Outside
import Deui.Events
import Deui.WebWire

/-! An experimental Canvas transport. The native process hosts the same
Boxed.Window, Outside.Effects, Skinny runtime and incremental scene as the
desktop editor. JSON is only the screen transport. No host file paths from
the browser are read or written: its file table is session-local memory. -/
open Lean Progred Deui

namespace Progred.WebMain

private def respond (j : Json) : IO Unit := do
  let stdout ← IO.getStdout
  stdout.putStrLn ("@@PROGRED@@" ++ j.compress)
  stdout.flush

private def words (j : Json) : Array UInt32 :=
  match j.getObjVal? "words" with
  | .ok (.arr a) => a.map fun v => ((v.getNat?).toOption.getD 0).toUInt32
  | _ => #[]

private def op (j : Json) : String :=
  ((j.getObjVal? "op").bind Json.getStr?).toOption.getD "events"

private def sizeMeta (w : Boxed.Window) : List (String × Json) :=
  [("width", toJson w.width.count), ("height", toJson w.height.count),
   ("dirty", toJson w.m.dirty), ("quit", toJson w.m.quitAsked),
   ("slim", toJson (w.m.preset == .slim)),
   ("scrubbing", toJson w.m.scrub.isSome),
   ("inputAt", match w.inputAt with
     | some p => .arr #[toJson p.x.count, toJson p.y.count] | none => .null)]

private def frame (w : Boxed.Window) (busy : Bool) (packet : Json)
    (extra : List (String × Json) := []) : Json :=
  Json.mkObj ([("packet", packet), ("busy", toJson busy)] ++ sizeMeta w ++ extra)

private def wants (j : Json) (key : String) : Bool :=
  ((j.getObjVal? key).bind Json.getBool?).toOption.getD false

private def loadDoc (path : String) : IO Document := do
  match ← GidText.parse (← IO.FS.readFile path) with
  | .ok d => return d
  | .error e => throw (IO.userError e)

unsafe def runBridge (path : String) (preset : Preset := .slim) : IO Unit := do
  let doc ← loadDoc path
  let rt ← Run.Runtime.load
  let async ← Outside.AsyncEval.new
  let files ← Outside.Files.inMemory
  let file := Model.nameOf path
  let _ ← files.write file (GidText.write doc Builtin.library)
  let give := Outside.editsAsync rt (← IO.mkRef []) (← IO.mkRef {}) async files .none
    (← Outside.Clipboard.inMemory)
  let model : Model := { doc, folds := {left := LeanData.initialFolds doc}, preset, file := some file }
  let mut w : Boxed.Window := { m := model.taken, d := ⟨1, 1⟩, width := .ofDevice 1000, height := .ofDevice 720 }
  w := (← Outside.given give w).1
  respond (frame w (← async.busy) (WebWire.resetPacket w.scene Editor.paper))
  w := w.sent
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    match Json.parse line with
    | .error error => respond (Json.mkObj [("error", toJson error)])
    | .ok j =>
      let requested := op j
      if requested == "export" then
        respond (Json.mkObj [("document", toJson (GidText.write w.m.doc w.m.library)),
          ("dirty", toJson w.m.dirty), ("filename", toJson ((w.m.file.map Model.nameOf).getD "untitled.gid"))])
      else
        -- Host events use exactly Deui.Screen's existing packet words.
        w ← Outside.batch give w (App.batches (Screen.readEvents (words j)).toList)
        w := (← Outside.given give w).1
        let packet := if requested == "resetScene" then
            WebWire.resetPacket w.scene Editor.paper
          else WebWire.framePacket w.frame Editor.paper
        -- Only parity tests request independently reconstructed full scene.
        let extra := if wants j "snapshot" then [("snapshot", WebWire.scene w.scene)] else []
        respond (frame w (← async.busy) packet extra)
        w := w.sent
        if w.m.quitAsked then break

end Progred.WebMain

unsafe def main (args : List String) : IO Unit :=
  Progred.WebMain.runBridge ((args.find? (!·.startsWith "--")).getD "examples/fidget-cube.gid")
    (if args.contains "--all" then .all else .slim)
