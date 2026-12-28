import Progred.Outside
import Progred.CamExport
import Deui.WebWire

/-! This exercises the real editable document, exact prefix engine, native
tile acceleration, async window, and physical pointer input. No generated
fixture substitutes the authored fidget toolpaths. -/
namespace Progred.StockTimelineChecks
open Progred Lean Deui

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



def sameHeight : Option Float → Option Float → Bool
  | none,none => true
  | some a,some b => a.toBits == b.toBits
  | _,_ => false

def sameGrid (a b : Array (Option Float)) : Bool :=
  a.size == b.size && (a.toList.zip b.toList).all (fun (x,y) => sameHeight x y)

unsafe def requestFor (rt : Run.Runtime) (doc : Document) : IO Prelude.StockPreviewRequest := do
  match ← CamExport.eval rt doc "machined cube preview" [] Prelude.LayerOutput
      (mkConst ``Prelude.LayerOutput) with
  | .stock r => return r
  | _ => throw (IO.userError "Expected authored stock timeline")

def exactPixels (r : Prelude.StockPreviewRequest) (cut : Array (Option Float)) (res : Nat) :
    ByteArray :=
  let packed := StockRender.PackedStock.of (CAD.symmetricStockFromGrid r.size 64 cut)
  StockRender.rgba (StockRender.recolor (StockRender.lightGrid packed.field r.size res) r.material)

def nativePixels (r : Prelude.StockPreviewRequest) (cut : Array (Option Float)) (res : Nat) :
    IO ByteArray := do
  let packed := StockRender.PackedStock.of (CAD.symmetricStockFromGrid r.size 64 cut)
  let mut b := ByteArray.empty
  for i in [:((res+23)/24)] do
    let some tile ← StockTimeline.tile packed res (i*24) (min res (i*24+24)) r.material
      | throw (IO.userError "Native tile unavailable on this test host")
    b := b ++ tile
  return b

def report (name : String) (xs : Array Nat) : IO Unit := do
  let ys := xs.qsort (· ≤ ·)
  IO.println s!"BENCH {name} n={ys.size} p50_us={ys[ys.size/2]!/1000} p95_us={ys[ys.size*95/100]!/1000} max_us={ys.back!/1000}"

unsafe def engine (r : Prelude.StockPreviewRequest) : IO Unit := do
  let .ok rows := r.paths | throw (IO.userError "Invalid authored paths")
  let n := 64
  let sink ← IO.mkRef (#[] : Array (Option Float))
  let pixelSink ← IO.mkRef ByteArray.empty
  -- Force the immutable sampled base before either index timer. A pure
  -- binding alone may be moved by the compiler past the first clock read.
  let t ← IO.monoNanosNow
  let base := StockRender.baseFrozen r.field r.size n
  sink.set base
  IO.println s!"BASE sample_us={((← IO.monoNanosNow)-t)/1000}"
  let total := (CAD.pathSegments rows).length
  let t ← IO.monoNanosNow
  let some idx := StockTimeline.compile base r.size r.radius rows n
    | throw (IO.userError "Actual timeline index rejected")
  IO.println s!"INDEX rows={rows.length} segments={idx.count} events={idx.events} lean_compile_us={((← IO.monoNanosNow)-t)/1000}"
  let t ← IO.monoNanosNow
  let some workerIdx ← StockTimeline.compileCancellable base r.size r.radius rows n
    | throw (IO.userError "Cancellable timeline compile rejected")
  IO.println s!"INDEX worker_compile_us={((← IO.monoNanosNow)-t)/1000}"
  check (idx.rows.size == workerIdx.rows.size && idx.events == workerIdx.events) "Cancellable index event count"
  for (a,b) in idx.rows.toList.zip workerIdx.rows.toList do
    check (a.key == b.key && a.count == b.count &&
      a.deltas.size == b.deltas.size &&
      (a.deltas.toList.zip b.deltas.toList).all (fun (x,y) =>
        x.time == y.time && x.cell == y.cell && x.height.toBits == y.height.toBits))
      "Cancellable ordered row summary differs from Lean reference"
  check (idx.count == total) "Timeline lost disconnected/stationary segments"
  check (sameGrid (idx.prefix total) (CAD.stockPreview r.field.run r.size r.radius rows n))
    "Whole actual sampled stock differs from original CAD reference"
  let mut indexTimes := #[]
  let mut directTimes := #[]
  for i in [:64] do
    let completed := if i == 0 then 0 else if i == 1 then total else (i*293+179)%(total+1)
    let t ← IO.monoNanosNow
    let grid := workerIdx.prefix completed
    sink.set grid
    let exact := grid.size
    indexTimes := indexTimes.push ((← IO.monoNanosNow)-t)
    check (exact == n*n) "Wrong sampled lattice size"
    let t ← IO.monoNanosNow
    let expected := StockTimeline.direct base r.size r.radius rows n completed
    sink.set expected
    let exact := expected.size
    directTimes := directTimes.push ((← IO.monoNanosNow)-t)
    check (exact == n*n && sameGrid grid expected && sameGrid grid (idx.prefix completed)) s!"Prefix {completed} exact bits differ"
  report "prefix index" indexTimes
  report "direct prefix" directTimes
  let revised := rows.reverse.take (rows.length-1) ++ [[⟨0,0,r.size/3⟩]]
  let some altered := StockTimeline.compile base r.size r.radius revised n idx.rows
    | throw (IO.userError "Edited row-summary compile failed")
  check (altered.retainedRows == rows.length-1) "Unchanged reordered rows not retained"
  check (sameGrid (altered.prefix altered.count)
    (StockTimeline.direct base r.size r.radius revised n altered.count)) "Row reuse exactness failed"
  let nativeEnabled := (← IO.getEnv "PROGRED_DISABLE_STOCK_TILE") != some "1"
  if nativeEnabled then
    let mut nativeTimes := #[]
    let mut leanTimes := #[]
    for i in [:12] do
      let completed := if i == 0 then 0 else if i == 1 then total else (i*313)%(total+1)
      let grid := idx.prefix completed
      let r := if i%2 == 0 then r else {r with material := "Brass C360"}
      let t ← IO.monoNanosNow
      let pixels ← nativePixels r grid 96
      nativeTimes := nativeTimes.push ((← IO.monoNanosNow)-t)
      let t ← IO.monoNanosNow
      let ref := exactPixels r grid 96
      pixelSink.set ref
      let forced := ref.size
      leanTimes := leanTimes.push ((← IO.monoNanosNow)-t)
      check (forced == 96*96*4 && pixels.data == ref.data) s!"Pixel parity failed at {completed}"
    report "native tiles" nativeTimes
    report "Lean raster" leanTimes
  -- A completely different, constant sampled slab with disconnected rows.
  -- Bridging the rows would incorrectly cut the middle column.
  let plain : Array (Option Float) := Array.replicate 144 (some 2)
  let disconnected : List CAD.Row := [[⟨-4.5,0.5,0⟩,⟨-3.5,0.5,0⟩],[⟨3.5,0.5,0⟩,⟨4.5,0.5,0⟩]]
  let some slab ← StockTimeline.compileCancellable plain 12 1 disconnected 12
    | throw (IO.userError "Disconnected slab index rejected")
  let sample := fun (g : Array (Option Float)) => [g[6*12+1]!,g[6*12+6]!,g[6*12+9]!].map (Option.map Float.toBits)
  let wanted := ([[2,2,2],[0,2,2],[0,2,0]] : List (List Float)).map (List.map (fun x => some x.toBits))
  for (t,expect) in [0,1,2].zip wanted do
    let g := slab.prefix t
    check (sample g == expect && sameGrid g (StockTimeline.direct plain 12 1 disconnected 12 t))
      "Disconnected slab undesired bridge or exact prefix mismatch"
  let bridged : List CAD.Row := [disconnected.flatten]
  let neg := StockTimeline.direct plain 12 1 bridged 12 3
  check (sample neg != wanted[2]!) "Disconnected negative control did not distinguish bridge"
  let some reordered ← StockTimeline.compileCancellable plain 12 1 disconnected.reverse 12 slab.rows
    | throw (IO.userError "Disconnected reorder rejected")
  check (sameGrid (slab.prefix 2) (reordered.prefix 2) && reordered.retainedRows == 2 &&
    sameGrid (slab.prefix 0) plain) "Disconnected slab row reorder/rewind failed"
  -- Tiny/degenerate and one-point rows retain the same semantics, with
  -- missing cells and both signed zeros retained exactly.
  let small : Array (Option Float) := #[some (Float.ofBits 0),some (Float.ofBits 0x8000000000000000),none,some 1]
  let smallRows : List CAD.Row := [[⟨0,0,0⟩],[],[⟨0,0,0⟩,⟨0,0,-1⟩],[⟨1,1,-0.1⟩]]
  let some smallIdx := StockTimeline.compile small 2 1 smallRows 2
    | throw (IO.userError "Degenerate index rejected")
  let some smallWorker ← StockTimeline.compileCancellable small 2 1 smallRows 2
    | throw (IO.userError "Cancellable degenerate index rejected")
  for i in [:smallIdx.count+1] do
    check (sameGrid (smallWorker.prefix i) (smallIdx.prefix i) &&
      sameGrid (smallIdx.prefix i) (StockTimeline.direct small 2 1 smallRows 2 i))
      "Signed zero/one-point row parity"
  check ((StockTimeline.compile small 2 1 (List.replicate 513 []) 2).isNone) "Unbounded index accepted"
  IO.println "Exact heights, rows, native shading, and bounded fallback checks passed."

unsafe def denseIndex (rt : Run.Runtime) (doc : Document) : IO Unit := do
  let some (id,v) := CamExport.namedCell doc "knurl density"
    | throw (IO.userError "Missing authored density")
  let .record fields := v | throw (IO.userError "Wrong density wrapper")
  for d in [8,20,40] do
    let edited := Value.ofKind Kinds.valueWrapper ((fields.toList.filter fun (k,_) =>
      k != Kinds.isa && k != Kinds.value) ++ [(Kinds.value,.u64 d)])
    let r ← requestFor rt {doc with cells := doc.cells.insert id edited}
    let .ok rows := r.paths | throw (IO.userError "Invalid dense authored paths")
    let base := StockRender.baseFrozen r.field r.size 64
    let sink ← IO.mkRef base
    let base ← sink.get
    let start ← IO.monoNanosNow
    let lean := StockTimeline.compile base r.size r.radius rows 64
    let sink ← IO.mkRef lean
    let lean ← sink.get
    let elapsed := ((← IO.monoNanosNow)-start)/1000
    let start ← IO.monoNanosNow
    let worker ← StockTimeline.compileCancellable base r.size r.radius rows 64
    let workerUs := ((← IO.monoNanosNow)-start)/1000
    match lean,worker with
    | some a,some b =>
      check (a.count == b.count && a.events == b.events && sameGrid (a.prefix a.count) (b.prefix b.count))
        "Dense exact index mismatch"
      IO.println s!"DENSE density={d} segments={a.count} events={a.events} lean_us={elapsed} worker_us={workerUs}"
    | none,none => IO.println s!"DENSE density={d} bounded fallback lean_us={elapsed} worker_us={workerUs}"
    | _,_ => throw (IO.userError "Dense worker/index budget disagreement")

unsafe def canceledTile (rt : Run.Runtime) (doc : Document) : IO Unit := do
  if (← IO.getEnv "PROGRED_DISABLE_STOCK_TILE") == some "1" then return
  let expression ← match CamExport.namedCall doc "machined cube preview" [] with
    | .ok value => pure value
    | .error e => throw (IO.userError e)
  let .ok (commands,term) := Skinny.layer doc Builtin.library expression
    | throw (IO.userError "Actual timeline syntax conversion failed")
  let live ← IO.mkRef true
  let seen ← IO.mkRef 0
  let progress : NativeField.Progress := ⟨1,live.get,fun count total gs => do
    check (count == 24*24 && total == 384*384 && !(gs.any fun g => g.linkOf.any (· matches .viewControl ..)))
      "Partial tile was mislabeled or exposed a non-final interactive control"
    seen.modify (·+1)
    live.set false⟩
  let cache ← IO.mkRef ({} : Outside.Projections)
  let query : Outside.ViewQuery := ⟨⟨default,expression,true⟩,some 648,false,true,false,.home,false,[],0⟩
  let answer ← Outside.runLayerMaybeProgress rt cache ⟨commands,term⟩ (some progress) none (some query)
  check (answer.isNone && (← seen.get) == 1 &&
    (← cache.get).stock.timelines.isEmpty && (← cache.get).timelineRequests.isEmpty)
    "Superseded native tile installed an incomplete/stale answer"
  IO.println "Actual first selected tile published once, cancellation retained no incomplete cache."

def control (w : Boxed.Window) : Option (ViewKey × Nat × Float × Float) := do
  let (key,total) ← w.m.layouts.val.findSome? fun
    | .layer _ _ (.ready gs) => gs.findSome? fun g =>
      match g.linkOf with
      | some (.viewControl key .seek total _) => some (key,total)
      | _ => none
    | _ => none
  let h ← (texts ⟨0,0⟩ w.scene).find? fun h => h.text.startsWith "Completed segments"
  return (key,total,h.x,h.y+16)

def hasExactCursor (w : Boxed.Window) (completed total : Nat) : Bool :=
  inScene w s!"Completed segments  {completed} / {total}"

def timelineRaster (w : Boxed.Window) : Option RasterSource := do
  let graphics ← w.m.layouts.val.findSome? fun
    | .layer _ _ (.ready gs) =>
      if gs.any (fun g => g.linkOf.any (· matches .viewControl ..)) then some gs else none
    | _ => none
  graphics.findSome? fun
    | .raster _ _ _ _ im _ => some im
    | _ => none

unsafe def snapshot (folder : System.FilePath) (name : String) (w : Boxed.Window) : IO Unit := do
  IO.FS.writeFile (folder / (name++".scene.json")) (WebWire.scene w.scene).compress
  if let some im := timelineRaster w then
    IO.FS.writeBinFile (folder / (name++".rgba")) im.rgba

unsafe def editor (rt : Run.Runtime) (doc : Document) (r : Prelude.StockPreviewRequest)
    (folder : System.FilePath) : IO Unit := do
  IO.FS.createDirAll folder
  let async ← Outside.AsyncEval.new
  let cache ← IO.mkRef ({} : Outside.Projections)
  let effects := Outside.editsAsync rt (← IO.mkRef []) cache async (← Outside.Files.inMemory) .none
    (← Outside.Clipboard.inMemory)
  let ctx : Context := ⟨async,effects,cache⟩
  let initial : Boxed.Window := {
    m := ({doc,file := some "fidget-cube.gid"} : Model).taken
    d := ⟨1,1⟩,width := .ofDevice 1440,height := .ofDevice 1900}
  let start ← IO.monoMsNow
  let w ← settle ctx (← tick ctx initial)
  let (key,total,x,y) ← match control w with
    | some c => pure c
    | none => throw (IO.userError "Missing actual drawn timeline")
  check (hasExactCursor w total total) "Initial timeline is not final"
  IO.println s!"WINDOW cold_ms={(← IO.monoMsNow)-start} total={total} control={x},{y}"
  let original := exported w
  let originalFinal := timelineRaster w
  let .ok rows := r.paths | throw (IO.userError "Invalid authored rows")
  let base := StockRender.baseFrozen r.field r.size 64
  snapshot folder "final" w
  let mut w := w
  let mut seeks := #[]
  for (f,i) in ([0.0,0.37,0.38,0.39,0.85,0.2,0.75,0.99,0.1,0.5] : List Float).zipIdx do
    let px := x+1+f*342
    let prior := w
    let start ← IO.monoNanosNow
    let old := prior.m.viewCursor key total
    let input ← Outside.batch ctx.effects prior (App.batches [.press px y 0 true,.press px y 0 false])
    let ack := ((← IO.monoNanosNow)-start)/1000000
    let requested := input.m.viewCursor key total
    let b ← tick ctx input
    let selected := b.m.viewCursor key total
    w ← settle ctx b
    let t := (← IO.monoNanosNow)-start
    seeks := seeks.push t
    check (inScene input s!"Requested {requested}" && hasExactCursor input old total &&
      timelineRaster input == timelineRaster prior) "Input did not immediately distinguish requested and displayed prefixes"
    check ((WebWire.scene (run sceneEdits input.frame prior.scene)).compress ==
      (WebWire.scene input.scene).compress) "Pending cursor incremental scene edits differ from full scene"
    if i == 1 then snapshot folder "pending" input
    check (old != selected) s!"Pointer hit failed on actual timeline: {i} old={old} selected={selected}"
    check (exported b == original && !b.m.dirty && b.m.undo.isEmpty && b.m.redo.isEmpty)
      "Timeline edit mutated document/history"
    check (hasExactCursor w selected total) "Selected-prefix scene label mismatch"
    let some raster := timelineRaster w | throw (IO.userError "No selected-prefix raster")
    check (raster.rgba.data == (exactPixels r (StockTimeline.direct base r.size r.radius rows 64 selected) 384).data)
      s!"Actual raster wrong after seek {selected}"
    let worker := (← cache.get).stock
    IO.println s!"SEEK {i} completed={selected} input_ack_ms={ack} end_to_end_ms={t/1000000} base_us={worker.timelineBaseNs/1000} prefix_us={worker.timelinePrefixNs/1000} raster_us={worker.timelineRasterNs/1000}"
    if i == 0 || i == 4 || i == 9 then snapshot folder s!"seek-{i}" w
  report "window seek" seeks
  check (w.m.viewFocus == some key) "Timeline focus not held after click"
  let kbd ← settle ctx (← tick ctx w [.key Model.keyHome true 0,.key Model.keyHome false 0])
  check (hasExactCursor kbd 0 total && kbd.m.viewCursor key total == 0) "Home did not seek uncut stock"
  snapshot folder "start" kbd
  let kbd ← settle ctx (← tick ctx kbd [.key Model.keyRight true 0,.key Model.keyRight false 0])
  check (hasExactCursor kbd 1 total) "Right did not seek one exact segment"
  let kbd ← settle ctx (← tick ctx kbd [.key Model.keyEnd true 0,.key Model.keyEnd false 0])
  check (timelineRaster kbd == originalFinal) "End did not restore exact final"
  let kbd ← tick ctx kbd [.key Model.keyEscape true 0,.key Model.keyEscape false 0]
  check (kbd.m.viewFocus.isNone && kbd.m.viewPlaying.isNone) "Escape did not leave view focus"
  check (exported kbd == original && !kbd.m.dirty && kbd.m.undo.isEmpty) "Keyboard changed authored data"
  w := kbd
  let focused ← tick ctx w [.press (x+170) y 0 true,.press (x+170) y 0 false]
  let menu ← tick ctx focused [.key Model.keyF10 true 0,.key Model.keyF10 false 0]
  check (menu.m.menu.isSome && menu.m.viewFocus.isNone) "Ordinary menu shortcut was hijacked by timeline"
  let menu ← tick ctx menu [.key Model.keyEscape true 0,.key Model.keyEscape false 0]
  check (menu.m.menu.isNone) "Menu Escape did not work after view focus"
  w ← settle ctx menu
  -- Press/drag multiple positions in one event batch, then release.
  let drag ← tick ctx w [.press (x+18) y 0 true,.move (x+210) y,.move (x+310) y,.press (x+310) y 0 false]
  let chosen := drag.m.viewCursor key total
  check (chosen > total*4/5 && drag.m.viewDrag.isNone) "Actual slider drag/release failed"
  w ← settle ctx drag
  check (hasExactCursor w chosen total) "Dragged prefix not displayed"
  let mut held ← tick ctx w [.press (x+30) y 0 true]
  check (held.m.viewDrag.isSome) "Initial actual pointer grab missing"
  for px in [x+90,x+140,x+222,x+290] do
    let (next,handled) ← ctx.async.sample ctx.effects (fun ms => do IO.sleep ms; pure [])
      held [.move px y]
    if handled then held := next.sent
    else
      let (made,_) ← Outside.given ctx.effects next
      held := made.sent
    check (held.m.viewDrag.isSome && held.m.viewFocus == some key)
      "Warm scrub lost pointer grab during worker completion/supersession"
  held ← tick ctx held [.press (x+290) y 0 false]
  check (held.m.viewDrag.isNone) "Release did not end held multi-generation scrub"
  w ← settle ctx held
  check (hasExactCursor w (w.m.viewCursor key total) total) "Latest absolute drag prefix did not settle"
  -- Obsolete worker after fast competing seek: only last query wins.
  let a ← tick ctx w [.press (x+20) y 0 true,.press (x+20) y 0 false]
  let b ← tick ctx a [.press (x+300) y 0 true,.press (x+300) y 0 false]
  let chosen := b.m.viewCursor key total
  w ← settle ctx b
  check (hasExactCursor w chosen total && exported w == original) "Stale generation changed frame or GID"
  -- Play and pause with the actual drawn button.
  let yPlay := y+19
  let play ← tick ctx w [.press (x+15) yPlay 0 true,.press (x+15) yPlay 0 false]
  check (play.m.viewPlaying == some key) "Play button was not hit"
  let mut play := play
  for _ in [:250] do
    IO.sleep 20
    play ← tick ctx play
    if play.m.viewCursor key total > chosen then break
  check (play.m.viewCursor key total > chosen) "Playback did not advance"
  play ← tick ctx play [.press (x+15) yPlay 0 true,.press (x+15) yPlay 0 false]
  check (play.m.viewPlaying.isNone) "Pause button did not stop"
  w ← settle ctx play
  check (exported w == original && !w.m.dirty && w.m.undo.isEmpty) "Playback mutated GID"
  -- Restore final via exact right endpoint then check authored edits/undo.
  w ← settle ctx (← tick ctx w [.press (x+343) y 0 true,.move (x+350) y,.press (x+350) y 0 false])
  check (w.m.viewCursor key total == total && timelineRaster w == originalFinal) "Endpoint did not restore final raster"
  for (name,old,next) in [("material","Aluminum 6061","Brass C360"),("knurl density","5","8")] do
    let b ← settle ctx (← editControl ctx w name old next)
    check (exported b != original) "Authored edit not applied"
    let u ← settle ctx (← undo ctx b)
    check (exported u == original && timelineRaster u == originalFinal && !u.m.dirty)
      "Authored undo did not restore exact final"
  -- Distinct logical request identities cannot adopt another cursor, even
  -- when they refer to byte-identical numerical geometry.
  let other : ViewKey := {key with kind := default}
  let independent := w.m.seekView key total 7
  check (key != other && independent.viewCursor other total == total)
    "Distinct logical request identities coupled"
  let switched := independent.opened doc (some "other.gid")
  check (switched.viewCursor key total == total && switched.viewFocus.isNone && switched.viewPlaying.isNone)
    "Document-open retained timeline view state"
  let drag := (← tick ctx w [.press (x+130) y 0 true])
  check (drag.m.viewDrag.isSome) "Missing drag before focus loss"
  let lost ← tick ctx drag [.focus false]
  check (lost.m.viewDrag.isNone && lost.m.viewFocus.isNone && lost.m.viewPlaying.isNone)
    "Focus loss did not release control"
  w ← settle ctx (← tick ctx lost [.press (x+343) y 0 true,.move (x+350) y,.press (x+350) y 0 false])
  let hidden ← tick ctx w [.press (x+15) yPlay 0 true,.press (x+15) yPlay 0 false]
  let hidden ← tick ctx hidden [.resize 1000 500]
  check (hidden.m.viewPlaying.isNone && hidden.m.viewFocus.isNone) "Hidden view kept playback or captured focus"
  w ← settle ctx (← tick ctx hidden [.resize 1440 1900])
  w ← settle ctx (← tick ctx w [.press (x+343) y 0 true,.move (x+350) y,.press (x+350) y 0 false])
  w ← settle ctx (← tick ctx w [.resize 1000 1100])
  check (exported w == original && timelineRaster w == originalFinal) "Resize invalidated fixed raster"
  let stock := (← cache.get).stock
  IO.println s!"MEMO hits={stock.timelineHits} misses={stock.timelineMisses} reusedRows={stock.reusedRows} fallbacks={stock.timelineFallbacks} entries={stock.timelines.length}"
  check (stock.timelineHits > 8 && stock.timelines.length ≤ 2) "Timeline cache not retained/bounded"

end Progred.StockTimelineChecks

unsafe def main (args : List String) : IO Unit := do
  let doc ← Progred.CamExport.readDoc "examples/fidget-cube.gid"
  let rt ← Progred.Run.Runtime.load
  let r ← Progred.StockTimelineChecks.requestFor rt doc
  Progred.StockTimelineChecks.engine r
  Progred.StockTimelineChecks.denseIndex rt doc
  Progred.StockTimelineChecks.canceledTile rt doc
  Progred.StockTimelineChecks.editor rt doc r (args.head?.getD "timeline-evidence")
