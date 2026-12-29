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
  let reversed := {r with program := .flat r.groups.reverse}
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

/-- A real producer glyph's hit location, not an inferred coordinate
from the review name, execution ordinal or any rendered stock pixel. -/
def producerPoint (w : Boxed.Window) (source : Location) : Option (Float × Float) := Id.run do
  for (base,piece) in w.presented.placed do
    for (mark,origin,_) in piece.fitted.placed.rooms do
      if let .drawing links := mark then
        for link in links do
          if link.target == .producer source w.m.reviewRevision then
            let point := base+origin+link.origin+(⟨link.room.width.half,link.room.height.half⟩ : Point)
            if (Boxed.linkUnder w.presented point).any (fun (target,_,_) => target == link.target) then
              let p := w.origin+point
              return some (coord p.x.count,coord p.y.count)
  return none

/-- Actual authored group actions through the native editor. No duplicate
application-side table and no persistent view-state writes. -/
unsafe def groupedGate (rt : Run.Runtime) (doc : Document) (r : Prelude.IdealTimelineRequest)
    (folder : System.FilePath) : IO Unit := do
  IO.FS.createDirAll folder
  let p ← checked (IdealTimeline.prepareReview r)
  let some spans := p.spans | throw (IO.userError "Expected actual graph-authored group tree")
  let total := p.world.sweeps.length
  check (total == 7776) "Unexpected default cube segment count"
  -- Decode the stored producer path from the real graph's stable list key,
  -- not a generated execution ordinal, and compare two invocations.
  let (owner,definition) ← checked (CamExport.uniqueNamedCell doc "indexed face review")
  let children := cell! "d0be5177f821ed4ef57f36250a4867e2"
  let observedPaths := cell! "0f5bd34699d549de8eae15a55b03167f"
  let observeFn := cell! "d770530b658843f487f39d662deedd0f"
  let some (.list items) := (definition.field? Kinds.body).bind (·.field? children)
    | throw (IO.userError "Actual authored face review has no leaf list")
  let some (position, leafValue) := items.toList.head?
    | throw (IO.userError "Missing actual authored observed leaf")
  check ((leafValue.field? observedPaths >>= (·.field? Kinds.function)) == some (.cell observeFn))
    "Actual authored observation boundary missing"
  let producer : Location := ⟨.cell owner,[.key Kinds.body,.key children,.element position,.key observedPaths]⟩
  check (p.producers.lookup [0,0,0] == some producer &&
    p.producers.lookup [1,0,0] == some producer &&
    p.producers.lookup [0,0,1] == none && p.producers.lookup [1,0,1] == none &&
    p.producers.length == 6)
    "Repeated stored producer must survive distinct emitted invocations; unobserved leaves stay unlinked"
  let flat ← checked (CamReview.prepare (.flat r.groups))
  check (flat.producers.isEmpty && flat.world.pack.data == p.world.pack.data)
    "Producer observations altered geometric world or attached to unobserved flat paths"
  for (path,first,count) in [([],0,7776),([0],0,6480),([1],6480,1296),
      ([1,0],6480,1296),([1,0,0],6480,648),([1,0,1],7128,648)] do
    check (((spans.at? path).map (·.span)) == some ⟨first,count⟩) s!"Unexpected authored scope {path}"
  let async ← Outside.AsyncEval.new
  let cache ← IO.mkRef ({} : Outside.Projections)
  let files ← Outside.Files.inMemory
  let effects := Outside.editsAsync rt (← IO.mkRef []) cache async files .none
    (← Outside.Clipboard.inMemory)
  let ctx : Context := ⟨async,effects,cache⟩
  let initial : Boxed.Window := {
    m := ({doc,file := some "fidget-cube-ideal-timeline.gid"} : Model).taken
    d := ⟨1,1⟩,width := .ofDevice 1440,height := .ofDevice 1900}
  let started ← IO.monoMsNow
  let w ← settle ctx (← tick ctx initial)
  let some (key,_,x,y) := control w | throw (IO.userError "Missing actual grouped timeline")
  let original := exported w
  let revision := w.m.reviewRevision
  snapshot folder "group-all" w
  let beforeCache ← cache.get
  let mut ordinary := 0
  let mut scopedCount := 0
  for (k,answer) in beforeCache.viewAnswers do
    let newer := {k with view := {k.view with reviewRevision := k.view.reviewRevision+1}}
    let revisionScoped := Outside.revisionScopedAnswer answer
    check (k.compatible newer answer == !revisionScoped)
      "Revision-scoped group action reused or ordinary exact cache rejected"
    if revisionScoped then scopedCount := scopedCount+1 else ordinary := ordinary+1
  check (scopedCount > 0 && ordinary > 0) "Actual drawn ordinary and grouped answers missing from cache"
  let changed ← settle ctx (← editControl ctx w "independent blank · mm" "32" "34")
  let afterCache ← cache.get
  check (changed.m.reviewRevision != revision &&
    afterCache.viewRevisionHits > beforeCache.viewRevisionHits)
    "Actual unrelated blank-size edit did not reuse exact ordinary view cache"
  IO.println s!"GROUP unrelated authored edit reused {afterCache.viewRevisionHits-beforeCache.viewRevisionHits} ordinary view answers"
  let w ← settle ctx (← undo ctx changed)
  check (exported w == original && !w.m.dirty) "Unrelated authored edit undo failed"
  let expectedRedo := w.m.redo.length
  let clickLabel := fun (w : Boxed.Window) (label : String) => do
    let some h := (texts ⟨0,0⟩ w.scene).find? (·.text == label)
      | throw (IO.userError s!"Missing group label {label}")
    settle ctx (← tick ctx w [.press (h.x+4) (h.y-5) 0 true,.press (h.x+4) (h.y-5) 0 false])
  let w ← clickLabel w "› Setup 2 · underside"
  check (w.m.viewGroupPath key == [1] && w.m.viewCursor key total == total)
    "Actual group focus did not preserve in-range absolute cursor"
  let w ← settle ctx (← tick ctx w [.key Model.keyHome true 0,.key Model.keyHome false 0])
  check (hasExactCursor w 6480 total && (timelineRaster w).any fun im =>
      im.rgba.data == (exactPixels r p.world 6480).data) "Group start discarded earlier cuts"
  snapshot folder "group-start" w
  let w ← clickLabel w "› -Z"
  let w ← clickLabel w "› Diagonal B"
  check (w.m.viewGroupPath key == [1,0,1] && hasExactCursor w 7128 total)
    "Nested leaf focus did not map to absolute prefix"
  let reloaded := w.m.reloadedLibraries [] []
  check (reloaded.reviewRevision != w.m.reviewRevision &&
    reloaded.viewGroupPath key == [] && reloaded.doc.root == w.m.doc.root &&
    reloaded.doc.cells.toList == w.m.doc.cells.toList &&
    reloaded.undo.length == w.m.undo.length)
    "Library-view change accepted stale group scope or wrote authored history"
  let seekStart ← IO.monoNanosNow
  let w ← settle ctx (← tick ctx w [.press (x+172) y 0 true,.press (x+172) y 0 false])
  let settleMs := ((← IO.monoNanosNow)-seekStart)/1000000
  let selected := w.m.viewCursor key total
  check (selected > 7128 && selected < 7776 && hasExactCursor w selected total)
    "Scoped physical pointer seek was not within leaf"
  check ((timelineRaster w).any fun im => im.rgba.data == (exactPixels r p.world selected).data)
    "Scoped actual raster differs from independent absolute reference"
  snapshot folder "group-leaf-midpoint" w
  IO.println s!"GROUP seek production_settle_ms={settleMs} including_reference_and_scene_ms={((← IO.monoNanosNow)-seekStart)/1000000} selected={selected}"
  let w ← settle ctx (← tick ctx w [.key Model.keyEnd true 0,.key Model.keyEnd false 0])
  check (hasExactCursor w 7776 total) "Scoped End did not seek local endpoint"
  let mut playing ← tick ctx w [.key Model.keyReturn true 0,.key Model.keyReturn false 0]
  check (playing.m.viewPlaying == some key && playing.m.viewCursor key total ≥ 7128 &&
    playing.m.viewCursor key total < 7776) "Scoped play restarted outside selected leaf"
  let startedAt := playing.m.viewCursor key total
  for _ in [:1000] do
    IO.sleep 20
    playing ← tick ctx playing
    if playing.m.viewCursor key total > startedAt then break
  check (playing.m.viewCursor key total > startedAt &&
    playing.m.viewCursor key total ≤ 7776) "Scoped playback did not advance inside leaf"
  let w ← settle ctx (← tick ctx playing [.key Model.keyReturn true 0,.key Model.keyReturn false 0])
  check (w.m.viewPlaying.isNone) "Scoped pause failed"
  let w ← settle ctx (← tick ctx w [.key Model.keyEnd true 0,.key Model.keyEnd false 0])
  check (exported w == original && !w.m.dirty && w.m.undo.isEmpty && w.m.redo.length == expectedRedo)
    "Group navigation wrote authored data"
  let w ← clickLabel w "↑ -Z"
  let w ← clickLabel w "↑ Setup 2 · underside"
  let w ← clickLabel w "↑ All finish passes"
  check (w.m.viewGroupPath key == []) "Parent navigation did not return to whole tree"
  let w ← settle ctx (← editControl ctx w "initial stock · 0 preform / 1 blank" "0" "1")
  let blankGid := exported w
  let blank ← requestFor rt w.m.doc
  let blankWorld ← checked (IdealTimeline.prepareReview blank)
  check (blankWorld.world.pack.data == p.world.pack.data && blank.size == 32 &&
      Symbolic.exportExpr blank.field.expression != Symbolic.exportExpr r.field.expression)
    "Independent initial blank changed nominal sweep geometry or failed to change stock field"
  let w ← settle ctx (← undo ctx w)
  check (exported w == original && w.m.reviewRevision != revision && w.m.viewGroupPath key == [])
    "Authored undo did not restore GID/invalidate old group path"
  let stale := w.m.focusReviewGroup key [1] total 6480 total revision
  check (stale.viewGroupPath key == [] && stale.reviewRevision == w.m.reviewRevision)
    "Obsolete drawing link changed focus"
  let w ← settle ctx (← tick ctx w [.key 121 true 2,.key 121 false 2])
  check (exported w == blankGid) "Authored redo did not restore independent blank"
  let w ← settle ctx (← tick ctx w [.key 115 true 2,.key 115 false 2])
  let saved ← checked (← files.read "fidget-cube-ideal-timeline.gid")
  check (!w.m.dirty && saved == blankGid)
    "Physical save did not save exact edited authored GID"
  let w ← tick ctx w [.key 111 true 2,.key 111 false 2]
  check w.m.prompt.isSome "Physical Open did not start file selection"
  let w ← settle ctx (← tick ctx w [.key 97 true 2,.key 97 false 2,
    .text "fidget-cube-ideal-timeline.gid",.key 13 true 0,.key 13 false 0])
  check (exported w == blankGid && !w.m.dirty && w.m.undo.isEmpty &&
    w.m.viewGroupPath key == [] && w.m.viewCursors.isEmpty)
    "Opening saved authored GID did not reset ephemeral group view"
  snapshot folder "group-blank-reopened" w
  IO.println s!"PASS actual grouped graph, nested linked focus/seek/raster/play/parents, initial blank/undo/redo/save/open/stale; elapsed_ms={(← IO.monoMsNow)-started}"
  -- Two actual physical group navigation contexts. Keep the original reopened
  -- baseline for each, so the source navigation scroll cannot affect the next
  -- test. Scope and camera/cursor changes are ordinary drawing input.
  let reopened := w
  for (setup,face,first) in [("› Setup 1 · five faces","› +Z",0),
      ("› Setup 2 · underside","› -Z",6480)] do
    let shown ← clickLabel reopened setup
    let shown ← clickLabel shown face
    let k := key
    let n := total
    let some track := (texts ⟨0,0⟩ shown.scene).find? (fun h => h.text.startsWith "Completed segments")
      | throw (IO.userError "Missing producer review track")
    let trackX := track.x
    let trackY := track.y+16
    let shown ← settle ctx (← tick ctx shown [.key Model.keyHome true 0,.key Model.keyHome false 0])
    check (shown.m.viewCursor k n == first) "Generated invocation starts at wrong absolute prefix"
    -- Physically orbit the stock before following its source. The preview's
    -- camera and absolute cursor must not be reset by an ordinary source link.
    let px := trackX+175
    let py := trackY-190
    let shown ← settle ctx (← tick ctx shown [.press px py 0 true,.move (px+24) (py+12),
      .press (px+24) (py+12) 0 false])
    let camera := shown.m.viewCamera k
    check (!camera.defaultView) "Producer test did not establish an actual non-home camera"
    let some (sx,sy) := producerPoint shown producer
      | throw (IO.userError "No real observed producer glyph in generated invocation")
    let some occurrence := Boxed.findProducerOcc shown.m shown.presented producer shown.m.reviewRevision
      | throw (IO.userError "Observed producer not uniquely projected in actual document")
    check (shown.m.doc.location? occurrence.path == some producer) "Resolved wrong source occurrence"
    check ((Boxed.findProducerOcc shown.m shown.presented ⟨producer.start,[]⟩ shown.m.reviewRevision).isNone)
      "An unobserved or wrong source anchor was invented"
    let links := shown.m.layouts.val.flatMap fun
      | .layer _ _ (.ready gs) => gs.filterMap (fun g => match g.linkOf with
        | some (.producer loc rev) => some (loc,rev)
        | _ => none)
      | _ => []
    check (links == [(producer,shown.m.reviewRevision)])
      "Actual unobserved sibling gained a producer link or a stale revision was drawn"
    let localPoint := App.pointAt sx sy - shown.origin
    let hovered ← tick ctx shown [.move sx sy]
    let some (.graphic hoveredLink _) := hovered.hovered hovered.laid
      | throw (IO.userError "Pointer hover did not identify the real producer link")
    check (hoveredLink.target == .producer producer shown.m.reviewRevision)
      "Producer hover used a different or stale source identity"
    -- Ordinary press on the source glyph never follows the producer.
    let ordinaryPress ← tick ctx shown [.press sx sy 0 true,.press sx sy 0 false]
    check (ordinaryPress.m.selection.map (·.path) != some occurrence.path &&
      ordinaryPress.m.viewCursor k n == first && ordinaryPress.m.viewCamera k == camera)
      "Plain producer glyph press navigated or changed geometry view"
    let reloaded := shown.m.reloadedLibraries [] []
    let some stalePress := Boxed.producerPress reloaded shown.presented localPoint
      | throw (IO.userError "Stale producer event bypassed guarded handling")
    check (stalePress.selection == reloaded.selection &&
      stalePress.reviewRevision == reloaded.reviewRevision)
      "Obsolete producer graphic followed a stale source"
    -- Actual control-click on the rendered source glyph; the matching
    -- occurrence rather than a cell/label fallback must be selected.
    let followed ← settle ctx (← tick ctx shown [.press sx sy 0 true 1 2,.press sx sy 0 false 1 2])
    check (followed.m.selection.map (·.path) == some occurrence.path &&
      inScene followed "observe producer" &&
      followed.m.viewCursor k n == first && followed.m.viewCamera k == camera &&
      followed.m.viewGroupPath k == shown.m.viewGroupPath k &&
      exported followed == exported shown && followed.m.undo.length == shown.m.undo.length &&
      followed.m.redo.length == shown.m.redo.length && followed.m.stepsFromSave == shown.m.stepsFromSave)
      "Producer navigation failed exact selection or changed camera/cursor/graph/history"
    snapshot folder s!"producer-source-{first}" followed
  IO.println "PASS same authored producer selected from two generated execution locations; ordinary/stale source guard and camera/prefix/history preserved."

/-- Fully visible text in the actual clipped native scene, including the
real font's horizontal advance and ascent/descent. -/
structure ReadingClip where
  left : Int
  top : Int
  right : Int
  bottom : Int

def ReadingClip.intersect (a b : ReadingClip) : ReadingClip :=
  ⟨max a.left b.left,max a.top b.top,min a.right b.right,min a.bottom b.bottom⟩

partial def visibleReadingLabels (origin : Deui.Point) (clip : ReadingClip) : Scene → List String
  | .group at_ xs => xs.flatMap (visibleReadingLabels (origin+at_) clip)
  | .clip at_ xs width height =>
    let p := origin+at_
    xs.flatMap (visibleReadingLabels p (clip.intersect
      ⟨p.x.count,p.y.count,p.x.count+width.count,p.y.count+height.count⟩))
  | .shape (.text p font size _ text) =>
    let p := origin+p
    if clip.left ≤ p.x.count && p.x.count+(font.advance size text).count ≤ clip.right &&
       clip.top ≤ p.y.count-(font.ascent size).count &&
       p.y.count+(font.descent size).count ≤ clip.bottom then [text] else []
  | _ => []

/-- The demonstration's authored strategy, not just its pictures, must be
readable from the ordinary native first viewport at desktop and narrower
widths. A real edit of the linked density control must still reach the
same graph and exact grouped program. -/
unsafe def readingGate (rt : Run.Runtime) (doc : Document) (folder : System.FilePath) : IO Unit := do
  IO.FS.createDirAll folder
  let async ← Outside.AsyncEval.new
  let cache ← IO.mkRef ({} : Outside.Projections)
  let effects := Outside.editsAsync rt (← IO.mkRef []) cache async (← Outside.Files.inMemory) .none
    (← Outside.Clipboard.inMemory)
  let ctx : Context := ⟨async,effects,cache⟩
  let initial : Boxed.Window := {
    m := ({doc,file := some "fidget-cube-ideal-timeline.gid"} : Model).taken
    d := ⟨1,1⟩,width := .ofDevice 1440,height := .ofDevice 900}
  let w ← settle ctx (← tick ctx initial)
  let original := exported w
  let verify := fun (w : Boxed.Window) (width : Nat) => do
    let labels := visibleReadingLabels ⟨0,0⟩ ⟨0,0,width,900⟩ w.scene
    for name in ["Finish review","Design","Finish settings","Functional assembly",
        "nominalField","knurlStrategy","ordered finish review","initial stock field",
        "finishReview","grouped ideal timeline request","Completed segments  7776 / 7776"] do
      check (labels.contains name) s!"First viewport {width} lacks actual visible {name}"
    for title in ["Finish review","Functional assembly","Design","Finish settings"] do
      check ((labels.filter (· == title)).length == 1) s!"Duplicate visible heading: {title}"
    if width == 1440 then check (labels.contains "resolution") "Wide assembly request not fully visible"
    snapshot folder s!"reading-{width}x900" w
  verify w 1440
  let w ← settle ctx (← tick ctx w [.resize 1000 900])
  verify w 1000
  let w ← settle ctx (← editControl ctx w "knurl density" "5" "8")
  let dense ← requestFor rt w.m.doc
  let denseWorld ← checked (IdealTimeline.prepare dense)
  check (denseWorld.sweeps.length == 12960 && exported w != original)
    "Narrow visible density edit did not reach authored shared strategy"
  let w ← settle ctx (← undo ctx w)
  check (exported w == original && !w.m.dirty && w.m.undo.isEmpty)
    "Narrow linked edit undo changed saved graph"
  verify w 1000
  IO.println "PASS actual 1440×900/1000×900 native reading layout, distinct headings, narrow linked density edit and exact undo."

/-- Find the actual projected reference in a particular named argument,
not a duplicate display-name occurrence or coordinate from another layout. -/
def rasterReferencePoint (w : Boxed.Window) (value param : CellId) :
    Option (Float × Float) := Id.run do
  for (base,piece) in w.presented.placed do
    for (mark,origin,room) in piece.fitted.placed.rooms do
      if let some o := mark.stop? then
        if o.kind == .value && o.cell == some value && o.path.contains (.key param) then
          let point := origin + (⟨room.width.half,0⟩ : Point)
          if (Boxed.hitAt piece point).any (fun h => h.target.path == o.path && h.target.kind == .value) then
            let p := w.origin+base+point
            return some (coord p.x.count,coord p.y.count)
  return none

/-- The user selects an ordinary graph function in the actual typed
reference chooser, changes only the independent stock parameter, and
reviews the composed raster/finish geometric prefix. -/
unsafe def rasterGate (rt : Run.Runtime) (doc : Document) (folder : System.FilePath) : IO Unit := do
  IO.FS.createDirAll folder
  let async ← Outside.AsyncEval.new
  let cache ← IO.mkRef ({} : Outside.Projections)
  let files ← Outside.Files.inMemory
  let effects := Outside.editsAsync rt (← IO.mkRef []) cache async files .none
    (← Outside.Clipboard.inMemory)
  let ctx : Context := ⟨async,effects,cache⟩
  let initial : Boxed.Window := {
    m := ({doc,file := some "fidget-cube-ideal-timeline.gid"} : Model).taken
    d := ⟨1,1⟩,width := .ofDevice 1440,height := .ofDevice 1900}
  let w ← settle ctx (← tick ctx initial)
  let original := exported w
  check (hasExactCursor w 7776 7776) "Original finish-only strategy changed"
  let (old,_) ← checked (CamExport.uniqueNamedCell doc "ordered finish review")
  let (target,_) ← checked (CamExport.uniqueNamedCell doc "topSetupReview")
  let some fn := Builtin.functions.find? (·.name == "grouped ideal timeline request")
    | throw (IO.userError "Missing grouped request function")
  let some (treeArg,_) := fn.params.find? (·.2 == "tree")
    | throw (IO.userError "Missing authored tree argument")
  let some (x,y) := rasterReferencePoint w old treeArg
    | throw (IO.userError "Missing actual editable tree reference")
  let w ← tick ctx w [.press x y 0 true,.press x y 0 false]
  let some selection := w.m.selection | throw (IO.userError "Projected reference click did not select")
  check (selection.path.contains (.key treeArg)) "Click did not select actual authored tree argument"
  check ((w.m.at? selection.path) == some (.cell old)) "Click did not select expected graph function cell"
  -- Typing at a selected reference opens the ordinary replacement query;
  -- don't delete the call's function or enter a neighboring structural hole.
  let w ← tick ctx w [.text "topSetupReview"]
  let some query := w.m.selection | throw (IO.userError "Replacement query lost selection")
  IO.println s!"RASTER selector stage={repr query.stage} query={query.editing.bind Editing.typed?} offers={(w.m.offers.take 12).map (·.text)}"
  snapshot folder "raster-strategy-picker" w
  let some choice := w.m.offers.findIdx? (fun o => o.text == "topSetupReview" && o.detail == "function")
    | throw (IO.userError "Replacement query lacks actual topSetupReview function")
  let some (at_,room) := w.laid.roomOf (.offer choice)
    | throw (IO.userError "Actual topSetupReview chooser row is not drawn")
  let px := coord at_.x.count+min 2 (room.width.count.toFloat/2)
  let py := coord at_.y.count
  let w ← settle ctx (← tick ctx w [.press px py 0 true,.press px py 0 false])
  check ((w.m.at? selection.path) == some (.cell target))
    "Physical function chooser did not write the actual topSetupReview cell identity"
  let r ← requestFor rt w.m.doc
  let p ← checked (IdealTimeline.prepareReview r)
  check (p.world.sweeps.length == 5252 && exported w != original)
    "Reference edit did not select actual grouped raster/finish strategy"
  let w ← settle ctx (← editControl ctx w "initial stock · 0 preform / 1 blank" "0" "1")
  let r ← requestFor rt w.m.doc
  let p ← checked (IdealTimeline.prepareReview r)
  let total := p.world.sweeps.length
  check (total == 5252 && r.size == 32) "Composed blank setup did not retain complete authored paths"
  let some (key,_,_,_) := control w | throw (IO.userError "Missing actual composed review track")
  let letChosen := exported w
  snapshot folder "raster-composed-blank" w
  let some finish := (texts ⟨0,0⟩ w.scene).find? (·.text == "› Top knurl finish")
    | throw (IO.userError "Missing actual authored finish group")
  let w ← settle ctx (← tick ctx w [.press (finish.x+4) (finish.y-5) 0 true,
    .press (finish.x+4) (finish.y-5) 0 false])
  let w ← settle ctx (← tick ctx w [.key Model.keyHome true 0,.key Model.keyHome false 0])
  check (w.m.viewGroupPath key == [1] && hasExactCursor w 3956 total &&
    (timelineRaster w).any (fun im => im.rgba.data == (exactPixels r p.world 3956).data))
    "Focused finish erased the actual preceding rough stock or mismatched its absolute prefix"
  snapshot folder "raster-finish-start" w
  let w ← settle ctx (← tick ctx w [.key Model.keyEnd true 0,.key Model.keyEnd false 0])
  check (hasExactCursor w total total && exported w == letChosen)
    "Composed review cursor mutated authored plan or failed exact endpoint"
  let w ← settle ctx (← editControl ctx w "independent blank · mm" "32" "34")
  let changed ← requestFor rt w.m.doc
  let changedWorld ← checked (IdealTimeline.prepare changed)
  check (changed.size == 34 && changedWorld.pack.data != p.world.pack.data)
    "Visible blank-size graph edit did not recompute its explicit sampled plan"
  let w ← settle ctx (← undo ctx w)
  let restored ← requestFor rt w.m.doc
  check (exported w == letChosen && (← checked (IdealTimeline.prepare restored)).pack.data == p.world.pack.data)
    "Actual blank-size undo did not restore authored plan exactly"
  let w ← settle ctx (← tick ctx w [.key 115 true 2,.key 115 false 2])
  let saved ← checked (← files.read "fidget-cube-ideal-timeline.gid")
  check (!w.m.dirty && saved == letChosen) "Actual composed strategy save did not preserve graph"
  let w ← tick ctx w [.key 111 true 2,.key 111 false 2]
  let w ← settle ctx (← tick ctx w [.key 97 true 2,.key 97 false 2,
    .text "fidget-cube-ideal-timeline.gid",.key 13 true 0,.key 13 false 0])
  check (exported w == letChosen && !w.m.dirty && w.m.undo.isEmpty && w.m.viewGroupPath key == [])
    "Saved composed strategy did not reopen with cleared view state"
  IO.println "PASS actual typed reference chooser, composed sampled raster/finish geometric review, prior-stock prefix, blank edit/Undo, Save/Open."

end Progred.IdealTimelineEditorCheck

unsafe def main (args : List String) : IO Unit := do
  let rt ← Progred.Run.Runtime.load
  let doc ← Progred.CamExport.readDoc "examples/fidget-cube-ideal-timeline.gid"
  let r ← Progred.IdealTimelineEditorCheck.requestFor rt doc
  let folder := args.head?.getD "ideal-timeline-evidence"
  if args[1]? == some "--draft-only" then
    Progred.IdealTimelineEditorCheck.draftGate rt doc r folder
  else if args[1]? == some "--grouped" then
    Progred.IdealTimelineEditorCheck.groupedGate rt doc r folder
  else if args[1]? == some "--reading" then
    Progred.IdealTimelineEditorCheck.readingGate rt doc folder
  else if args[1]? == some "--raster-review" then
    Progred.IdealTimelineEditorCheck.rasterGate rt doc folder
  else
    let asymmetric ← Progred.CamExport.readDoc "tests/fixtures/asymmetric-ideal.gid"
    let asymmetricRequest ← Progred.IdealTimelineEditorCheck.requestFor rt asymmetric
    Progred.IdealTimelineEditorCheck.renderer asymmetricRequest true
    Progred.IdealTimelineEditorCheck.renderer r
    Progred.IdealTimelineEditorCheck.editor rt doc r folder
