import Progred.Outside
import Progred.CamExport
import Progred.NativeSourceWorkspace

/-! Actual native headless Window/Outside/SourceWork semantics. A coalescing
native timed condition wait substitutes for the SDL event wait, not for the editor,
geometry worker, or its publications. Both variants receive identical
notifications and use the ordinary generation-checked poll. This measures
host acceptance, not physical GPU presentation. -/
namespace Progred.NativeWakeLatencyCheck
open Progred Deui

def check (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

structure Stamp where
  notice : AsyncWake.Notice
  time : Nat
  deriving Inhabited

-- Test-only native timed condition wait, with the same coalescing and
-- 16 ms fallback as SDL. No worker-pool timeout tasks are created.
@[extern "progred_wake_test_notify"] opaque notifyHost : IO Unit
@[extern "progred_wake_test_clear"] opaque clearHost : IO Unit
@[extern "progred_wake_test_wait"] opaque waitHost (wake : Bool) : IO Bool

abbrev Channel := Std.Mutex (Array Stamp)

def Channel.new : IO Channel := do
  clearHost
  Std.Mutex.new #[]

def Channel.notify (c : Channel) (notice : AsyncWake.Notice) : IO Unit := do
  let t ← IO.monoNanosNow
  c.atomically (modify (·.push ⟨notice,t⟩))
  notifyHost

def Channel.clear (c : Channel) : IO Unit := do
  c.atomically (set (#[] : Array Stamp))
  clearHost

def Channel.wait (_ : Channel) (wake : Bool) : IO Bool := waitHost wake

def Channel.finished (c : Channel) (notice : AsyncWake.Notice) : IO (Option Nat) := do
  let log ← c.atomically get
  return (log.find? (fun s => s.notice == notice)).map (·.time)

structure RasterHit where
  x : Float
  y : Float
  width : Nat
  height : Nat
  image : Raster

def coord (n : Int) : Float := if n < 0 then -n.natAbs.toFloat else n.natAbs.toFloat

partial def rasters (origin : Point) : Scene → List RasterHit
  | .group p xs | .clip p xs _ _ => xs.flatMap (rasters (origin+p))
  | .shape (.raster p w h image) => let p := origin+p; [⟨coord p.x.count,coord p.y.count,w.count,h.count,image⟩]
  | _ => []

def orbitImage (w : Boxed.Window) : Option (ViewKey × OrbitAngles × RasterSource) :=
  w.m.layouts.val.findSome? fun
    | .layer _ _ (.ready gs) | .layer _ _ (.progress _ _ _ gs) =>
      gs.findSome? fun
        | .raster _ _ _ _ im (some (.orbitControl key angles)) => some (key,angles,im)
        | _ => none
    | _ => none

structure Context where
  async : Outside.AsyncEval
  effects : Outside.Effects
  channel : Channel
  wake : Bool

structure WaitStats where
  polls : Nat := 0
  wakes : Nat := 0
  timeouts : Nat := 0
  deriving Inhabited

unsafe def tick (ctx : Context) (w : Boxed.Window) (events : List App.Event := []) : IO Boxed.Window := do
  let input ← Outside.batch ctx.effects w (App.batches events)
  let next := (← Outside.given ctx.effects input).1
  return next.sent

unsafe def settle (ctx : Context) (initial : Boxed.Window) : IO (Boxed.Window × WaitStats) := do
  let mut w := initial
  let mut stats : WaitStats := {}
  for _ in [:16000] do
    if !(← ctx.async.busy) then return (w,stats)
    let got ← ctx.channel.wait ctx.wake
    stats := ⟨stats.polls+1,stats.wakes+if got then 1 else 0,stats.timeouts+if got then 0 else 1⟩
    w ← tick ctx w
  throw (IO.userError "Native wake settle timeout")

structure Sample where
  wallUs : Nat
  initialUs : Nat
  replyUs : Option Nat
  stats : WaitStats
  bytes : ByteArray
  angle : OrbitAngles

unsafe def replyLatency (c : Channel) (notice : AsyncWake.Notice) (accepted : Nat) : IO (Option Nat) := do
  let mut seen ← c.finished notice
  -- A continuation can be scheduled slightly after a fallback poll
  -- already saw the finished original task. Count that separately.
  for _ in [:10] do
    if seen.isSome then break
    IO.sleep 1
    seen ← c.finished notice
  let some published := seen | return none
  return if published <= accepted then some ((accepted-published)/1000) else none

unsafe def runMode (rt : Run.Runtime) (wake : Bool) (path : String) : IO (Array Sample × ByteArray) := do
  let doc ← CamExport.readDoc path
  let channel ← Channel.new
  let async ← Outside.AsyncEval.new (some channel.notify)
  let cache ← IO.mkRef ({} : Outside.Projections)
  let effects := Outside.editsAsync rt (← IO.mkRef []) cache async (← Outside.Files.inMemory)
    .none (← Outside.Clipboard.inMemory)
  let ctx : Context := ⟨async,effects,channel,wake⟩
  let initial : Boxed.Window := {
    m := ({doc,file := some path} : Model).taken
    d := ⟨1,1⟩,width := .ofDevice 1440,height := .ofDevice 1900}
  let mut w := (← settle ctx (← tick ctx initial)).1
  let some (key,home,initialImage) := orbitImage w | throw (IO.userError "Missing actual orbit drawing")
  let some hit := (rasters ⟨0,0⟩ w.scene).find? (fun h => h.image.rgba.data == initialImage.rgba.data)
    | throw (IO.userError "Missing actual drawing hit")
  let x := hit.x+hit.width.toFloat/2
  let y := hit.y+hit.height.toFloat/2
  let graph := GidText.write w.m.doc w.m.library
  w := ← tick ctx w [.press x y 0 true]
  check (w.m.viewDrag.any (·.isOrbit)) "Actual pointer did not grab drawing"
  let mut samples := #[]
  for i in [1:13] do
    channel.clear
    let t ← IO.monoNanosNow
    w ← tick ctx w [.move (x+i.toFloat*12) (y+i.toFloat*3)]
    let initialUs := ((← IO.monoNanosNow)-t)/1000
    let generation ← async.generation.atomically get
    let (next,stats) ← settle ctx w
    let accepted ← IO.monoNanosNow
    w := next
    let some (got,angle,image) := orbitImage w | throw (IO.userError "Current draft missing")
    check (got == key && angle == w.m.viewCamera key && angle != home && image.columns == 288 &&
      GidText.write w.m.doc w.m.library == graph && w.m.undo.isEmpty && !w.m.dirty) "Stale or wrong actual draft"
    let delay ← replyLatency channel (.finished generation) accepted
    let sample : Sample := ⟨(accepted-t)/1000,initialUs,delay,stats,image.rgba,angle⟩
    IO.println s!"MOTION wake={wake} step={i} wall_us={sample.wallUs} initial_us={initialUs} final_reply_us={delay} polls={stats.polls} wakes={stats.wakes} timeouts={stats.timeouts}"
    samples := samples.push sample
  -- Supersede an obsolete wide rotation while the worker is active,
  -- then lose focus. The accepted final remains the actual latest camera.
  w ← tick ctx w [.move (x-30) (y+12)]
  w ← tick ctx w [.move (x+50) (y-18),.focus false]
  w := (← settle ctx w).1
  let some (got,angle,final) := orbitImage w | throw (IO.userError "Final image missing")
  check (got == key && angle == w.m.viewCamera key && final.columns == initialImage.columns &&
    w.m.viewDrag.isNone && GidText.write w.m.doc w.m.library == graph && w.m.undo.isEmpty && !w.m.dirty)
    "Supersession/final release changed selected graph or visibility"
  IO.println s!"PASS mode wake={wake} real native camera motion and latest final selection"
  return (samples,final.rgba)

def report (label : String) (xs : Array Nat) : IO Unit := do
  let ys := xs.qsort (· ≤ ·)
  unless ys.isEmpty do
    IO.println s!"BENCH {label} n={ys.size} p50={ys[ys.size/2]!} p95={ys[ys.size*95/100]!} max={ys.back!}"

def summarize (mode : String) (xs : Array Sample) : IO Unit := do
  report (mode++"_motion_wall_us") (xs.map (·.wallUs))
  report (mode++"_initial_host_us") (xs.map (·.initialUs))
  report (mode++"_final_notice_to_accept_us") (xs.filterMap (·.replyUs))
  let sum := fun f => xs.foldl (fun a x => a+f x) 0
  IO.println s!"HOST {mode} polls={sum (·.stats.polls)} wakes={sum (·.stats.wakes)} timeouts={sum (·.stats.timeouts)} pre_notice_or_missing={xs.size-(xs.filterMap (·.replyUs)).size}"

/-- Deterministic source work using its actual current request/acceptance
and cancellation logic; load delay is controlled, not a compiler timing. -/
unsafe def sourceMode (doc : Document) (wake : Bool) : IO Unit := do
  let channel ← Channel.new
  let work ← NativeSourceWorkspace.SourceWork.new (some channel.notify)
  let prior : Browser := {view := .sourceWorkspace}
  let mut m := ({doc} : Model).taken
  for delay in [6,17,23,33,49] do
    channel.clear
    m ← work.begin m prior .import_ "wake fixture" (do IO.sleep delay; pure ⟨doc,none,{}⟩)
    let started ← IO.monoNanosNow
    m := (← work.poll m).1
    let mut polls := 0
    let mut woke := 0
    for _ in [:1000] do
      if !(← work.busy) then break
      let got ← channel.wait wake
      polls := polls+1
      if got then woke := woke+1
      m := (← work.poll m).1
    let accept ← IO.monoNanosNow
    check (!(← work.busy) && m.prompt.isNone && GidText.write m.doc m.library == GidText.write doc m.library) "Source worker accepted wrong document"
    let gen := ((← work.next.get)-1)
    let latency ← replyLatency channel (.source gen) accept
    IO.println s!"SOURCE wake={wake} delay_ms={delay} wall_us={(accept-started)/1000} final_reply_us={latency} polls={polls} wakes={woke}"
  -- A completion from a canceled source request still notifies cleanup;
  -- it cannot open a document or resurrect the dismissed loading prompt.
  m ← work.begin m prior .import_ "obsolete wake fixture" (do IO.sleep 40; pure ⟨doc,none,{}⟩)
  m := (← work.poll m).1
  let canceled := {m with prompt := none}
  m := (← work.poll canceled).1
  for _ in [:1000] do
    if !(← work.busy) then break
    discard (channel.wait wake)
    m := (← work.poll m).1
  check (!(← work.busy) && m.prompt.isNone && GidText.write m.doc m.library == GidText.write canceled.doc canceled.library) "Canceled source reply changed editor"
  IO.println s!"PASS source mode wake={wake} current acceptance/cancellation"

/-- Completion wake follows actual task readiness; exceptions from an
unavailable host wake cannot affect the original worker result. -/
def boundary : IO Unit := do
  let checked ← IO.Promise.new
  let task ← IO.asTask (do IO.sleep 12; pure 42)
  AsyncWake.after (some fun _ => do checked.resolve (← IO.hasFinished task)) (.finished 4) task
  check (← IO.wait checked.result!) "Completion wake before original task ready"
  AsyncWake.signal (some fun _ => throw (IO.userError "simulated unavailable host")) (.first 4)
  check (task.get.toOption == some 42) "Wake error changed original worker"
  IO.println "Completion continuation and wake error fallback checked"

end Progred.NativeWakeLatencyCheck

open Progred.NativeWakeLatencyCheck in
unsafe def main (args : List String) : IO Unit := do
  boundary
  let rt ← Progred.Run.Runtime.load
  let path := "examples/fidget-cube.gid"
  let mode := args.headD "paired"
  let doc ← Progred.CamExport.readDoc path
  if mode == "poll" || mode == "wake" then
    let wake := mode == "wake"
    let (samples,_) ← runMode rt wake path
    summarize mode samples
    sourceMode doc wake
  else
    let (poll,finalP) ← runMode rt false path
    let (wake,finalW) ← runMode rt true path
    check (poll.size == wake.size && (poll.zip wake).all (fun (a,b) => a.angle == b.angle && a.bytes.data == b.bytes.data) && finalP.data == finalW.data)
      "Polling and reply wake changed exact native pixels"
    summarize "poll" poll
    summarize "wake" wake
    sourceMode doc false
    sourceMode doc true
    IO.println "PASS exact paired native rendering and source wake"
