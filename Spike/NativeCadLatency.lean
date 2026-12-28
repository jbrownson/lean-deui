import Progred.Outside
import Progred.CamExport
import Deui.WebWire
import Spike.ProgressiveScheduleCheck

/-! Drive the same headless native Window/Outside event loop as SDL, not
a direct numerical probe. Native Fidget is not installed on the CI host;
an injected-success test separately protects its full-frame-only behavior. -/
open Lean Progred Deui
namespace Progred.NativeCadLatency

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
  let w := (← Outside.given ctx.effects w).1
  let frameParts := w.frame.length
  if !events.isEmpty then IO.println s!"frame events={events.length} edits={frameParts}"
  return w.sent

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
      check (([1024,4096,16384,65536] : List Nat).contains n && total == 512*512 &&
        inScene w "Refining") "Actual partial not rendered and labeled"
      check (← ctx.async.busy) "Partial incorrectly reported complete"
      return (w,gen,n)
    if !(← ctx.async.busy) then throw (IO.userError "No native partial frame")
    IO.sleep 10
    w ← tick ctx w
  throw (IO.userError "Native first partial timeout")

unsafe def editControl (ctx : Context) (w : Boxed.Window) (name old next : String) : IO Boxed.Window := do
  let hits := texts ⟨0,0⟩ w.scene
  let some label := hits.find? (fun h => h.text == name)
    | throw (IO.userError s!"{name} control is not drawn")
  let some number := hits.find? (fun h => (h.text == old || h.text == "\"" ++ old ++ "\"") && h.x ≥ label.x &&
      (h.y-label.y).abs < 2)
    | throw (IO.userError s!"{name} value {old} is not drawn")
  let x := number.x+3
  let y := number.y-number.size/2
  let w ← tick ctx w [.press x y 0 true,.press x y 0 false]
  tick ctx w [.key 97 true 2,.key 97 false 2,.text next,.key 13 true 0,.key 13 false 0]

unsafe def editSize (ctx : Context) (w : Boxed.Window) (old next : String) : IO Boxed.Window :=
  editControl ctx w "size · mm" old next

unsafe def undo (ctx : Context) (w : Boxed.Window) : IO Boxed.Window :=
  tick ctx w [.key 122 true 2,.key 122 false 2]

def exported (w : Boxed.Window) : String := GidText.write w.m.doc w.m.library

unsafe def exactReference (rt : Run.Runtime) (doc : Document) : IO (ByteArray × String) := do
  let r ← CamExport.eval rt doc "analytic field view" [] Prelude.AnalyticFieldRequest
    (mkConst ``Prelude.AnalyticFieldRequest)
  let some bytes := Prelude.implicitRGBA r.field.run r.size r.material (NativeField.fallbackResolution r)
    | throw (IO.userError "Invalid reference image")
  let p ← CamExport.eval rt doc "machining program" [Value.u64 0]
    CAD.ProgramResult (mkConst ``CAD.ProgramResult)
  match p with
  | .ok review => return (bytes,review.gcode)
  | .error e => throw (IO.userError e)

def matchesRaster (w : Boxed.Window) (bytes : ByteArray) : Bool :=
  (rasters w.scene).any (fun r => r.columns == 512 && r.rows == 512 && r.rgba.data == bytes.data)

private def say (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

private def summary (m : Outside.Projections) : String :=
  s!"analytic={m.analytic.hits}/{m.analytic.misses} stockBase={m.stock.hits}/{m.stock.misses} stockLight={m.stock.lightHits}/{m.stock.lightMisses} cam={m.machining.hits}/{m.machining.misses}"

unsafe def watch (ctx : Context) (initial : Boxed.Window) (old : List ProjectionAnswer)
    (start : Nat) (label : String) : IO Boxed.Window := do
  let mut w := initial
  let mut first : Option Nat := none
  let mut partialAt : Option Nat := none
  let mut maxTick : Nat := 0
  let mut count := 0
  for _ in [:12000] do
    let elapsed := ((← IO.monoNanosNow)-start)/1000000
    if first.isNone && decide (w.m.layouts.val ≠ old) then first := some elapsed
    if partialAt.isNone && (progressInfo w).isSome then partialAt := some elapsed
    if !(← ctx.async.busy) then
      check ((progressInfo w).isNone) "Settled with partial layout"
      check (w.m.layouts.val.length == 4 && w.m.layouts.val.all (fun a => match a with | .layer _ _ (.ready _) => true | _ => false)) "Expected all four ready layers"
      say s!"TIMING {label} firstPreviewMs={first.getD 0} firstPartialMs={partialAt.getD 0} settleMs={elapsed} maxTickMs={maxTick/1000000} polls={count} {summary (← ctx.cache.get)}"
      return w
    IO.sleep 16
    let t ← IO.monoNanosNow
    w ← tick ctx w
    maxTick := max maxTick ((← IO.monoNanosNow)-t)
    count := count+1
  throw (IO.userError "Native settle timeout")

unsafe def saveCheck (rt : Run.Runtime) (folder : System.FilePath) (label : String)
    (w : Boxed.Window) : IO Unit := do
  let face ← match CamExport.namedCell w.m.doc "indexed face (0–5)" with
    | some (_,v) => match v.field? Kinds.value with | some v => pure (v.u64?.getD 0) | none => pure 0
    | none => pure 0
  let p ← CamExport.eval rt w.m.doc "machining program" [Value.u64 face.toUInt64]
    CAD.ProgramResult (mkConst ``CAD.ProgramResult)
  let .ok review := p | throw (IO.userError "Actual typed review failed")
  IO.FS.writeFile (folder / (label ++ ".gcode")) review.gcode
  IO.FS.writeFile (folder / (label ++ ".gid")) (exported w)
  IO.FS.writeFile (folder / (label ++ ".scene.json")) (WebWire.scene w.scene).compress
  for (r,i) in (rasters w.scene).zipIdx do
    IO.FS.writeBinFile (folder / (label ++ s!"-r{i}.rgba")) r.rgba
  say s!"REVIEW {label} face={face} bytes={review.gcode.length} rasters={(rasters w.scene).length}"

unsafe def run (doc : Document) (folder : System.FilePath) : IO Unit := do
  IO.FS.createDirAll folder
  let rt ← Run.Runtime.load
  let async ← Outside.AsyncEval.new
  let files ← Outside.Files.inMemory
  let cache ← IO.mkRef ({} : Outside.Projections)
  let effects := Outside.editsAsync rt (← IO.mkRef []) cache async files .none (← Outside.Clipboard.inMemory)
  let m : Model := {doc,preset := .all,file := some "document.gid"}
  let order ← ProgressiveScheduleCheck.check m
  say s!"Deferred display order: {String.intercalate ", " order}"
  let initial : Boxed.Window := {m := m.taken,d := ⟨1,1⟩,width := .ofDevice 1440,height := .ofDevice 1800}
  let ctx : Context := ⟨async,effects,cache⟩
  let start ← IO.monoNanosNow
  let a ← tick ctx initial
  let a ← watch ctx a [] start "initial"
  let orig := exported a
  saveCheck rt folder "initial" a
  let mut a := a
  for (label,name,old,next) in [
    ("material", "material", "Aluminum 6061", "Brass C360"),
    ("density", "knurl density", "5", "8"),
    ("size", "size · mm", "30", "36"),
    ("face", "indexed face (0–5)", "0", "1")] do
    let start ← IO.monoNanosNow
    let b ← editControl ctx a name old next
    let ack := ((← IO.monoNanosNow)-start)/1000000
    check (exported b != orig) s!"Actual graph edit did not change {label}"
    check ((texts ⟨0,0⟩ b.scene).any (fun h => h.text == next || h.text == "\"" ++ next ++ "\"")) s!"Actual readable control not present: {label}"
    say s!"ACK {label} ms={ack}"
    let b ← watch ctx b a.m.layouts.val start label
    saveCheck rt folder label b
    let start ← IO.monoNanosNow
    let u ← undo ctx b
    let undoAck := ((← IO.monoNanosNow)-start)/1000000
    check (exported u == orig) s!"Actual undo GID mismatch: {label}"
    say s!"ACK {label}-undo ms={undoAck}"
    a ← watch ctx u b.m.layouts.val start (label ++ "-undo")
    saveCheck rt folder (label ++ "-undo") a
  let old := a.m.layouts.val
  let b ← editControl ctx a "indexed face (0–5)" "0" "2"
  check (← ctx.async.busy) "Expected pending actual changed face"
  IO.sleep 32
  let b ← tick ctx b
  let start ← IO.monoNanosNow
  let u ← undo ctx b
  check (exported u == orig) "Rapid face undo did not restore GID"
  let u ← watch ctx u b.m.layouts.val start "rapid-face-undo"
  check (decide (u.m.layouts.val = old)) "Obsolete face changed final actual layouts"
  saveCheck rt folder "rapid-face-undo" u

end Progred.NativeCadLatency

unsafe def main (args : List String) : IO Unit := do
  let input : String := args[0]?.getD "examples/fidget-cube.gid"
  let doc ← CamExport.readDoc (System.FilePath.mk input)
  Progred.NativeCadLatency.run doc (System.FilePath.mk (args[1]?.getD "latency-evidence"))

