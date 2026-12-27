import Progred.Outside
import Progred.CamExport
import Spike.ProgressiveScheduleCheck

/-! Drive the same headless native Window/Outside event loop as SDL, not
a direct numerical probe. Native Fidget is not installed on the CI host;
an injected-success test separately protects its full-frame-only behavior. -/
open Lean Progred Deui
namespace Progred.ProgressiveInputCheck

def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

structure Hit where
  text : String
  x : Float
  y : Float
  size : Float

def coord (n : Int) : Float :=
  if n < 0 then -n.natAbs.toFloat else n.natAbs.toFloat

partial def texts (origin : Deui.Point) : Scene → List Hit
  | .group p xs | .clip p xs _ _ => xs.flatMap (texts (origin+p))
  | .shape (.text p _ size _ text) =>
    let p := origin+p
    [⟨text,coord p.x.count,coord p.y.count,size.count.toFloat⟩]
  | _ => []

partial def rasters : Scene → List Raster
  | .group _ xs | .clip _ xs _ _ => xs.flatMap rasters
  | .shape (.raster _ _ _ image) => [image]
  | _ => []

def inScene (w : Boxed.Window) (needle : String) : Bool :=
  (texts ⟨0,0⟩ w.scene).any (fun h => h.text.contains needle)

def progressInfo (w : Boxed.Window) : Option (Nat × Nat × Nat) :=
  w.m.layouts.val.findSome? fun
    | .layer _ _ (.progress g n total _) => some (g,n,total)
    | _ => none

structure Context where
  async : Outside.AsyncEval
  effects : Outside.Effects
  cache : IO.Ref Outside.Projections

unsafe def tick (ctx : Context) (w : Boxed.Window) (events : List App.Event := []) :
    IO Boxed.Window := do
  let w ← Outside.batch ctx.effects w (App.batches events)
  return (← Outside.given ctx.effects w).1.sent

unsafe def settle (ctx : Context) (initial : Boxed.Window) (obsolete : Option Nat := none) :
    IO Boxed.Window := do
  let mut w := initial
  for _ in [:12000] do
    if let some (gen,_,_) := progressInfo w then
      if let some old := obsolete then check (gen > old) "stale partial in native frame"
    if !(← ctx.async.busy) then
      check ((progressInfo w).isNone) "settled with partial layer"
      return w
    IO.sleep 10
    w ← tick ctx w
  throw (IO.userError "Native evaluation timeout")

unsafe def firstPartial (ctx : Context) (initial : Boxed.Window) :
    IO (Boxed.Window × Nat × Nat) := do
  let mut w := initial
  for _ in [:12000] do
    if let some (gen,n,total) := progressInfo w then
      check (([144,576,2304] : List Nat).contains n && total == 9216 &&
        inScene w "Progressive") "Actual partial not rendered and labeled"
      check (← ctx.async.busy) "Partial incorrectly reported complete"
      return (w,gen,n)
    if !(← ctx.async.busy) then throw (IO.userError "No native partial frame")
    IO.sleep 10
    w ← tick ctx w
  throw (IO.userError "Native first partial timeout")

unsafe def editSize (ctx : Context) (w : Boxed.Window) (old next : String) : IO Boxed.Window := do
  let hits := texts ⟨0,0⟩ w.scene
  let some label := hits.find? (fun h => h.text == "size · mm")
    | throw (IO.userError "Size control is not drawn")
  let some number := hits.find? (fun h => h.text == old && h.x ≥ label.x &&
      (h.y-label.y).abs < 2)
    | throw (IO.userError s!"Size value {old} is not drawn")
  let x := number.x+3
  let y := number.y-number.size/2
  let w ← tick ctx w [.press x y 0 true,.press x y 0 false]
  tick ctx w [.key 97 true 2,.key 97 false 2,.text next,.key 13 true 0,.key 13 false 0]

unsafe def undo (ctx : Context) (w : Boxed.Window) : IO Boxed.Window :=
  tick ctx w [.key 122 true 2,.key 122 false 2]

def exported (w : Boxed.Window) : String := GidText.write w.m.doc w.m.library

unsafe def exactReference (rt : Run.Runtime) (doc : Document) : IO (ByteArray × String) := do
  let r ← CamExport.eval rt doc "analytic field view" [] Prelude.AnalyticFieldRequest
    (mkConst ``Prelude.AnalyticFieldRequest)
  let some bytes := Prelude.implicitRGBA r.field.run r.size r.material (min r.resolution 96)
    | throw (IO.userError "Invalid reference image")
  let p ← CamExport.eval rt doc "machining program" [Value.u64 0]
    CAD.ProgramResult (mkConst ``CAD.ProgramResult)
  match p with
  | .ok review => return (bytes,review.gcode)
  | .error e => throw (IO.userError e)

def matchesRaster (w : Boxed.Window) (bytes : ByteArray) : Bool :=
  (rasters w.scene).any (fun r => r.columns == 96 && r.rows == 96 && r.rgba.data == bytes.data)

def nativeFirstChoice : IO Unit := do
  let mut bytes := ByteArray.empty
  for _ in [:8*8*4] do bytes := bytes.push 42
  let request := Prelude.analyticFieldPreview (Symbolic.reify (fun x _ _ => x)) 8 "Brass" 8
  let notices ← IO.mkRef 0
  let ctx : NativeField.Progress := ⟨1,pure true,fun _ _ _ => notices.modify (·+1)⟩
  let actual ← NativeField.fulfillProgressiveWith (fun _ _ _ _ => pure bytes) request ctx
  let some image := Prelude.compactRaster 0 0 360 360 8 8 bytes
    | throw (IO.userError "Injected native bytes invalid")
  check (decide (actual = some [image]) && (← notices.get) == 0) "Native result wasted a Lean draft"

unsafe def run (doc : Document) : IO Unit := do
  nativeFirstChoice
  let rt ← Run.Runtime.load
  let async ← Outside.AsyncEval.new
  let files ← Outside.Files.inMemory
  let cache ← IO.mkRef ({} : Outside.Projections)
  let effects := Outside.editsAsync rt (← IO.mkRef []) cache async files .none (← Outside.Clipboard.inMemory)
  let m : Model := {doc,preset := .slim,file := some "document.gid"}
  let order ← ProgressiveScheduleCheck.check m
  IO.println s!"Deferred display order: {String.intercalate ", " order}"
  let w : Boxed.Window := {m := m.taken,d := ⟨1,1⟩,width := .ofDevice 1440,height := .ofDevice 1800}
  let ctx : Context := ⟨async,effects,cache⟩
  let a ← settle ctx (← tick ctx w)
  check (inScene a "Pure Lean fallback") "Test requires real Lean fallback"
  let original := exported a
  let (pixels,code) ← exactReference rt a.m.doc
  check (matchesRaster a pixels) "Initial native exact raster"
  let t ← IO.monoMsNow
  let b ← editSize ctx a "30" "36"
  let ack := (← IO.monoMsNow)-t
  let (b,g,n) ← firstPartial ctx b
  let first := (← IO.monoMsNow)-t
  let b ← settle ctx b
  let full := (← IO.monoMsNow)-t
  let (bPixels,_) ← exactReference rt b.m.doc
  check (matchesRaster b bPixels && bPixels.data != pixels.data &&
    exported b != original && !(inScene b "Progressive")) "Completed native B parity"
  let a ← settle ctx (← undo ctx b)
  check (exported a == original && matchesRaster a pixels) "Native undo parity"
  let c ← editSize ctx a "30" "34"
  let (c,obsolete,_) ← firstPartial ctx c
  check (obsolete > g) "Generation did not advance"
  let u ← IO.monoMsNow
  let a ← undo ctx c
  let undoAck := (← IO.monoMsNow)-u
  if let some (gen,_,_) := progressInfo a then check (gen > obsolete) "Old frame survived undo"
  let a ← settle ctx a (some obsolete)
  let (aPixels,aCode) ← exactReference rt a.m.doc
  check (exported a == original && matchesRaster a aPixels && aPixels.data == pixels.data &&
    aCode == code && !(inScene a "Progressive")) "Rapid undo exact document/raster/G-code parity"
  check (ack < 5000 && undoAck < 5000) "Native input was blocked"
  IO.println s!"Native actual input: ack={ack}ms firstPartial={first}ms ({n} rays) settled={full}ms rapidUndoAck={undoAck}ms; exact raster, GID, G-code and generation passed."

end Progred.ProgressiveInputCheck

unsafe def main (args : List String) : IO Unit := do
  let doc ← CamExport.readDoc (args.head?.getD "examples/fidget-cube.gid")
  Progred.ProgressiveInputCheck.run doc
