import Progred.Outside
import Progred.CamExport
import Deui.WebWire

/-! This exercises the real editable document, exact ideal prefix renderer, async window, and physical pointer input. No generated
fixture substitutes the authored fidget toolpaths. -/
namespace Progred.IdealTimelineEditorCheck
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

def report (name : String) (xs : Array Nat) : IO Unit := do
  let ys := xs.qsort (· ≤ ·)
  IO.println s!"BENCH {name} n={ys.size} p50_us={ys[ys.size/2]!/1000} p95_us={ys[ys.size*95/100]!/1000} max_us={ys.back!/1000}"


def checked {α : Type} : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError e)

unsafe def requestFor (rt : Run.Runtime) (doc : Document) : IO Prelude.IdealTimelineRequest := do
  match ← CamExport.eval rt doc "ideal knurled surface preview" [] Prelude.LayerOutput
      (mkConst ``Prelude.LayerOutput) with
  | .idealTimeline r => return r
  | _ => throw (IO.userError "Expected authored general ideal timeline")

def exactPixels (r : Prelude.IdealTimelineRequest) (world : CAD.IdealSweep.SweepRows)
    (k : Nat) : ByteArray :=
  StockRender.rgba (CAD.render ((world.prefix k).build.field r.field.run) r.size r.material r.resolution)

def renderer (r : Prelude.IdealTimelineRequest) (many : Bool := false) : IO Unit := do
  let world ← checked (IdealTimeline.prepare r)
  let total := world.sweeps.length
  let mut memo : IdealTimeline.Memo := {}
  let frames ← IO.mkRef (#[] : Array Nat)
  let live ← IO.mkRef true
  let canceled ← IdealTimeline.render memo r world (some 0) live.get
    (fun count _ _ => do frames.modify (·.push count); live.set false)
  check (canceled.isNone && (← frames.get).size == 1) "Obsolete partial generation completed"
  let queries := if many then List.range (total+1) else [total,total/2,0,total/3,total/2,total]
  for k in queries do
    let t ← IO.monoNanosNow
    let first ← IO.mkRef (none : Option Nat)
    let some ans ← IdealTimeline.render memo r world (some k) (pure true)
      (fun _ _ _ => do if (← first.get).isNone then first.set (some (((← IO.monoNanosNow)-t)/1000)))
      | throw (IO.userError "Unexpected cancel")
    let answer ← checked ans
    let us := ((← IO.monoNanosNow)-t)/1000
    check (answer.bytes == exactPixels r world k) s!"Fresh native reference mismatch at prefix {k}"
    check (answer.completed == k && answer.total == total) "Incorrect selected prefix"
    memo := answer.memo
    IO.println s!"NUMERIC prefix={k} elapsed_us={us} first_partial_us={← first.get} exact_hits={memo.lastHits} misses={memo.lastMisses}"
  let reversed := {r with groups := r.groups.reverse}
  let reversedWorld ← checked (IdealTimeline.prepare reversed)
  let some answer ← IdealTimeline.render memo reversed reversedWorld (some total) | throw (IO.userError "Unexpected cancel")
  let answer ← checked answer
  check (answer.bytes == exactPixels reversed reversedWorld total && answer.memo.reusedRows == world.rows.length)
    "Reorder incorrectly retained certificates or discarded world row tree"
  let recolored := {reversed with material := "Brass C360"}
  let some answer2 ← IdealTimeline.render answer.memo recolored reversedWorld (some total) | throw (IO.userError "Unexpected cancel")
  let answer2 ← checked answer2
  check (answer2.bytes == exactPixels recolored reversedWorld total && answer2.memo.lastHits == r.resolution*r.resolution)
    "Exact same geometry recolor failed"
  let some entry := answer2.memo.entry | throw (IO.userError "No retained timeline entry")
  check (entry.intervals ≤ IdealTimeline.maxIntervals && entry.events ≤ IdealTimeline.maxEvents &&
    entry.samples.all (fun a => a.size ≤ IdealTimeline.maxPerRay)) "Temporal memo caps"
  let actualIntervals := entry.samples.foldl (fun n a => n+a.size) 0
  let actualEvents := entry.samples.foldl (fun n a => n+a.foldl (fun m v => m+v.lights.size) 0) 0
  check (actualIntervals == entry.intervals && actualEvents == entry.events) "Memo budget accounting"

  if many then
    -- A real finite nonmultiple-of-eight lattice uses the same exact selected time.
    let odd := {r with resolution := 17}
    let some result ← IdealTimeline.render memo odd world (some 2) | throw (IO.userError "Unexpected cancel")
    let result ← checked result
    check (result.bytes == exactPixels odd world 2 && result.memo.lastHits == 0) "Resolution key leaked"
    let invalid := {odd with field := Symbolic.reify (fun _ _ _ => .lit (Float.ofBits 0x7ff8000000000000))}
    let some result ← IdealTimeline.render result.memo invalid world (some 2) | throw (IO.userError "Unexpected cancel")
    let result ← checked result
    check (result.bytes == exactPixels invalid world 2 && result.memo.fallbackRays == 17*17)
      "Unsupported nonfinite probe did not retain ordinary selected reference fallback"
    -- Artificially saturate counters with other rays: selected ray
    -- replacement frees its old slots; if no room, retain old cache.
    let some e := answer2.memo.entry | throw (IO.userError "Missing memo for saturation test")
    let sampleIndex := e.samples.findIdx? (fun a => !a.isEmpty)
    let some index := sampleIndex | throw (IO.userError "Missing sample")
    let some existing := e.samples[index]![0]? | throw (IO.userError "Missing interval")
    let saturated := {e with intervals := IdealTimeline.maxIntervals, events := IdealTimeline.maxEvents}
    let replaced := saturated.insert index existing
    check (replaced.withinBudget && replaced.samples[index]!.size == 1) "Per-ray saturation replacement"
    let vacant := {saturated with samples := saturated.samples.set! index #[]}
    let denied := vacant.insert index existing
    check (denied.withinBudget && denied.samples[index]!.isEmpty) "Over-cap miss retained"
    -- Denial affects only retention, never the selected exact raster.
    let cleared := {denied with samples := Array.replicate (r.resolution*r.resolution) #[]}
    let capped : IdealTimeline.Memo := {answer2.memo with entry := some cleared}
    let some cappedResult ← IdealTimeline.render capped recolored reversedWorld (some 1)
      | throw (IO.userError "Unexpected cap cancellation")
    let cappedResult ← checked cappedResult
    check (cappedResult.completed == 1 && cappedResult.bytes == exactPixels recolored reversedWorld 1 &&
      cappedResult.memo.lastMisses == r.resolution*r.resolution)
      "Retention cap returned stale/inexact selected raster"
    let some cappedEntry := cappedResult.memo.entry | throw (IO.userError "Missing capped entry")
    check (cappedEntry.withinBudget && cappedEntry.samples.all Array.isEmpty)
      "Capped query retained new intervals"
unsafe def checkHeldDraft (ctx : Context) (w : Boxed.Window) (r : Prelude.IdealTimelineRequest)
    (world : CAD.IdealSweep.SweepRows) (key : ViewKey) (total : Nat) (x y : Float)
    (folder : System.FilePath) : IO Boxed.Window := do
  -- A held pointer settles only a labeled draft, and release at the
  -- same time must reuse its rays rather than begin an independent raster.
  let heldStart ← IO.monoNanosNow
  let heldDraft ← settle ctx (← tick ctx w [.press (x+30) y 0 true])
  let draftMs := ((← IO.monoNanosNow)-heldStart)/1000000
  check (heldDraft.m.viewDrag.isSome && inScene heldDraft "Draft ·") "Held view did not display a draft"
  snapshot folder "held-draft" heldDraft
  let draftMemo := (← ctx.cache.get).idealTimeline
  let some draftPixels := draftMemo.selected | throw (IO.userError "Missing retained exact draft")
  check (draftPixels.rays < r.resolution*r.resolution) "Held view performed a full raster"
  let selected := heldDraft.m.viewCursor key total
  let start ← IO.monoNanosNow
  let w ← settle ctx (← tick ctx heldDraft [.press (x+30) y 0 false])
  snapshot folder "released-final" w
  let finished := (← ctx.cache.get).idealTimeline
  let some selectedPixels := finished.selected | throw (IO.userError "Missing selected raster")
  check (inScene w s!"Final · {r.resolution}×{r.resolution}" && selectedPixels.rays == r.resolution*r.resolution &&
    finished.lastHits ≥ draftPixels.rays && finished.lastHits+finished.lastMisses == r.resolution*r.resolution &&
    w.m.viewCursor key total == selected) "Release failed to refine and reuse exact draft rays"
  let some image := timelineRaster w | throw (IO.userError "No finished released raster")
  let elapsed := ((← IO.monoNanosNow)-start)/1000000
  check (image.rgba.data == (exactPixels r world selected).data) "Refined released time differs from independent reference"
  IO.println s!"DRAFT draft_ms={draftMs} retained={draftPixels.rays} final={selectedPixels.rays} reused={finished.lastHits} release_ms={elapsed}"
  return w

unsafe def editor (rt : Run.Runtime) (doc : Document) (r : Prelude.IdealTimelineRequest)
    (folder : System.FilePath) : IO Unit := do
  IO.FS.createDirAll folder
  let async ← Outside.AsyncEval.new
  let cache ← IO.mkRef ({} : Outside.Projections)
  let effects := Outside.editsAsync rt (← IO.mkRef []) cache async (← Outside.Files.inMemory) .none
    (← Outside.Clipboard.inMemory)
  let ctx : Context := ⟨async,effects,cache⟩
  let initial : Boxed.Window := {
    m := ({doc,file := some "fidget-cube-ideal-timeline.gid"} : Model).taken
    d := ⟨1,1⟩,width := .ofDevice 1440,height := .ofDevice 1900}
  let start ← IO.monoMsNow
  let mut progressWindow ← tick ctx initial
  let mut firstPartial : Option Nat := none
  while ← ctx.async.busy do
    if firstPartial.isNone && (progressWindow.m.layouts.val.any fun
      | .layer _ _ (.progress _ _ _ gs) => gs.any fun
        | .label _ _ text _ _ => text.contains "Refining" && text.contains "of 256²"
        | _ => false
      | _ => false) then
      firstPartial := some ((← IO.monoMsNow)-start)
    IO.sleep 5
    progressWindow ← tick ctx progressWindow
  let w ← settle ctx progressWindow
  IO.println s!"WINDOW first_partial_ms={firstPartial}"
  let (key,total,x,y) ← match control w with
    | some c => pure c
    | none => throw (IO.userError "Missing actual drawn timeline")
  check (hasExactCursor w total total) "Initial timeline is not final"
  IO.println s!"WINDOW cold_ms={(← IO.monoMsNow)-start} total={total} control={x},{y}"
  let original := exported w
  let originalFinal := timelineRaster w
  let world ← checked (IdealTimeline.prepare r)
  snapshot folder "final" w
  let mut w := w
  let mut seeks := #[]
  for (f,i) in ([0.0,0.37,0.38,0.39,0.85,0.5] : List Float).zipIdx do
    let px := x+1+f*342
    let prior := w
    let start ← IO.monoNanosNow
    let old := prior.m.viewCursor key total
    let input ← Outside.batch ctx.effects prior (App.batches [.press px y 0 true,.press px y 0 false])
    let ack := ((← IO.monoNanosNow)-start)/1000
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
    check (raster.rgba.data == (exactPixels r world selected).data)
      s!"Actual raster wrong after seek {selected}"
    let worker := (← cache.get).idealTimeline
    IO.println s!"SEEK {i} completed={selected} input_ack_us={ack} end_to_end_ms={t/1000000} setup_us={worker.setupNs/1000} raster_us={worker.rasterNs/1000} hits={worker.lastHits} misses={worker.lastMisses}"
    if i == 0 || i == 4 || i == 5 then snapshot folder s!"seek-{i}" w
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
  w ← checkHeldDraft ctx w r world key total x y folder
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
  let memo := (← cache.get).idealTimeline
  let some entry := memo.entry | throw (IO.userError "No retained timeline")
  IO.println s!"MEMO hits={memo.hits} misses={memo.misses} reusedRows={memo.reusedRows} fallbacks={memo.fallbackRays} intervals={entry.intervals} events={entry.events}"
  check (memo.hits > 8 && entry.intervals ≤ IdealTimeline.maxIntervals && entry.events ≤ IdealTimeline.maxEvents)
    "Timeline cache not retained/bounded"


/-- Focused actual input acceptance used for quick targeted verification.
The full editor check also exercises this very same gate. -/
unsafe def draftGate (rt : Run.Runtime) (doc : Document) (r : Prelude.IdealTimelineRequest)
    (folder : System.FilePath) : IO Unit := do
  IO.FS.createDirAll folder
  let async ← Outside.AsyncEval.new
  let cache ← IO.mkRef ({} : Outside.Projections)
  let effects := Outside.editsAsync rt (← IO.mkRef []) cache async (← Outside.Files.inMemory) .none
    (← Outside.Clipboard.inMemory)
  let ctx : Context := ⟨async,effects,cache⟩
  let initial : Boxed.Window := {
    m := ({doc,file := some "fidget-cube-ideal-timeline.gid"} : Model).taken
    d := ⟨1,1⟩
    width := .ofDevice 1440
    height := .ofDevice 1900}
  let w ← settle ctx (← tick ctx initial)
  let some (key,total,x,y) := control w | throw (IO.userError "Missing timeline")
  let world ← checked (IdealTimeline.prepare r)
  let _ ← checkHeldDraft ctx w r world key total x y folder

end Progred.IdealTimelineEditorCheck

unsafe def main (args : List String) : IO Unit := do
  let rt ← Progred.Run.Runtime.load
  let doc ← Progred.CamExport.readDoc "examples/fidget-cube-ideal-timeline.gid"
  let r ← Progred.IdealTimelineEditorCheck.requestFor rt doc
  let folder := args.head?.getD "ideal-timeline-evidence"
  if args[1]? == some "--draft-only" then
    Progred.IdealTimelineEditorCheck.draftGate rt doc r folder
  else
    let asymmetric ← Progred.CamExport.readDoc "tests/fixtures/asymmetric-ideal.gid"
    let asymmetricRequest ← Progred.IdealTimelineEditorCheck.requestFor rt asymmetric
    Progred.IdealTimelineEditorCheck.renderer asymmetricRequest true
    Progred.IdealTimelineEditorCheck.renderer r
    Progred.IdealTimelineEditorCheck.editor rt doc r folder
