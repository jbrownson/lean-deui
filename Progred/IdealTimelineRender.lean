import Progred.IdealTimeline
import Progred.IdealField
import Progred.NativeExactField

/-! A bounded native selected-time renderer for the authored general
world-volume request. The cache owns only immutable numeric data, never
view identity or authored graph state. The outside effect owns publication. -/
namespace Progred.IdealTimeline
open Progred.CAD Progred.CAD.IdealSweep

def prepare (r : Prelude.IdealTimelineRequest) : Except String SweepRows := do
  if !finite r.size || !(r.size > 0) || r.size > coordinateLimit/4 ||
    r.resolution == 0 || r.resolution > 160 then throw "Invalid ideal model bounds or resolution"
  if r.groups.length > 4096 then throw "World swept volume exceeds group budget"
  prepareOriented (← r.groups.mapM id)

structure Key where
  graph : String
  sizeBits : UInt64
  resolution : Nat
  rows : Array (Array UInt64)
  deriving DecidableEq

def Key.of (r : Prelude.IdealTimelineRequest) (world : SweepRows) : Key :=
  ⟨Symbolic.exportExpr r.field.expression,r.size.toBits,r.resolution,world.rows.toArray.map rowKey⟩

/-- Only the proved classification interval and compiled binary64 lighting
words are retained. Temporary boundary and normal probe data is released. -/
structure RayInterval where
  valid : Interval
  lights : Array LightingEvent

def RayInterval.of (r : AnchoredRay) : RayInterval := ⟨r.certificate.valid,r.lights⟩

def RayInterval.includes (r : RayInterval) (k : Nat) : Bool :=
  r.valid.since ≤ k && k < r.valid.endExclusive

def RayInterval.light (r : RayInterval) (k : Nat) : Option Lighting :=
  lightingAt r.lights k

structure Entry where
  key : Key
  scene : Scene
  samples : Array (Array RayInterval)
  intervals : Nat := 0
  events : Nat := 0

structure Memo where
  entry : Option Entry := none
  hits : Nat := 0
  misses : Nat := 0
  reusedRows : Nat := 0
  fallbackRays : Nat := 0
  lastHits : Nat := 0
  lastMisses : Nat := 0
  setupNs : Nat := 0
  rasterNs : Nat := 0

/-- A single immutable geometry entry, no unchecked tape identity or
hash-only lookup. At most three intervals per ray and global ceilings;
when full, keep exact selected pixels even if not retained for future seeks. -/
def maxIntervals : Nat := 65000
def maxEvents : Nat := 262144
def maxPerRay : Nat := 3

private def Entry.replacementCounts (e : Entry) (index : Nat) (r : RayInterval)
    (kept : Array RayInterval) : Nat × Nat :=
  let old := e.samples[index]!
  let oldEvents := old.foldl (fun n a => n+a.lights.size) 0
  let newEvents := kept.foldl (fun n a => n+a.lights.size) r.lights.size
  (e.intervals-old.size+kept.size+1,e.events-oldEvents+newEvents)

private def withinCounts (counts : Nat × Nat) : Bool :=
  counts.1 ≤ maxIntervals && counts.2 ≤ maxEvents

private def Entry.replace (e : Entry) (index : Nat) (r : RayInterval) (kept : Array RayInterval)
    (counts : Nat × Nat) : Entry :=
  {e with
    samples := e.samples.set! index (kept.push r)
    intervals := counts.1
    events := counts.2}

def Entry.withinBudget (e : Entry) : Bool := withinCounts (e.intervals,e.events)

def Entry.insert (e : Entry) (index : Nat) (r : RayInterval) : Entry :=
  let old := e.samples[index]!
  let kept := if old.size ≥ maxPerRay then old.extract 1 old.size else old
  let counts := e.replacementCounts index r kept
  if withinCounts counts then e.replace index r kept counts
  else
    -- Keep the new selected interval whenever its own ray can free room.
    -- Test counts before allocating/updating the potentially large ray array.
    let fresh := e.replacementCounts index r #[]
    if withinCounts fresh then e.replace index r #[] fresh else e

theorem insert_withinBudget (e : Entry) (i : Nat) (r : RayInterval)
    (h : e.withinBudget = true) : (e.insert i r).withinBudget = true := by
  simp only [Entry.insert]
  split <;> split <;> first
    | simpa [Entry.replace,Entry.withinBudget] using (by assumption : _)
    | (split <;> simp_all [Entry.replace,Entry.withinBudget])

structure Rendered where
  bytes : ByteArray
  completed : Nat
  total : Nat
  memo : Memo

def init (key : Key) (world : SweepRows) (old : Option Entry) :
    Except String (Entry × Bool) := do
  if let some e := old then
    if e.key = key then return (e,true)
  let scene ← compile world.rows ((old.map (·.scene.rows)).getD #[])
  return (⟨key,scene,Array.replicate (key.resolution*key.resolution) #[],0,0⟩,false)

def rasterState (r : Prelude.IdealTimelineRequest) : ProgressiveRaster.State :=
  let n := r.resolution
  let stride := if n%8 == 0 then 8 else 1
  ⟨0,ProgressiveRaster.Kernel.of r.field.run r.size r.material n,n,stride,0,0,0,
    Array.replicate (n*n) none,⟨Array.replicate (n*n) 0⟩,Array.replicate (n*n) none⟩

/-- Render only the selected time. Exact final-lattice rays are reused
across refinement; partial frames are explicitly provisional and not
retained as final rasters. Unsupported point/event cases fall back to the
same selected spatial volume, not a heightfield or a guessed sign. -/
def render (m : Memo) (r : Prelude.IdealTimelineRequest) (world : SweepRows)
    (requested : Option Nat) (live : IO Bool := pure true)
    (partialFrame : Nat → Nat → ByteArray → IO Unit := fun _ _ _ => pure ()) :
    IO (Option (Except String Rendered)) := do
  if !(← live) then return none
  let clock ← IO.monoNanosNow
  let key := Key.of r world
  let retain := key.graph.length ≤ 262144
  let prior := if retain then m.entry else none
  let .ok (initial,hit) := init key world prior | return some (.error "Invalid temporal sweep index")
  let mut entry := initial
  let total := entry.scene.count
  let completed := min total (requested.getD total)
  let base := (← NativeExactField.prepare r.field).getD r.field.run
  if !(← live) then return none
  let setupNs := (← IO.monoNanosNow)-clock
  let clock ← IO.monoNanosNow
  let mut state := rasterState r
  let mut fallback : Option ProgressiveRaster.Kernel := none
  let mut hits := 0
  let mut misses := 0
  let mut fallbackRays := 0
  for _ in [:4] do
    let width := state.width
    let offset := 2%state.stride
    for cursor in [:width*width] do
      if cursor%16 == 0 && !(← live) then return none
      let i := offset+(cursor%width)*state.stride
      let j := offset+(cursor/width)*state.stride
      let index := j*r.resolution+i
      if state.visited[index]! != 0 then continue
      let mut light : Option Lighting := none
      if let some cached := entry.samples[index]!.find? (·.includes completed) then
        hits := hits+1
        light := cached.light completed
      else
        misses := misses+1
        let computed := do
          let certificate ← anchor entry.scene base (origin r.size r.resolution i j)
            direction (r.size*0.95) completed
          attachNormal entry.scene base certificate r.size
        match computed with
        | .ok ray =>
          let compact := RayInterval.of ray
          light := compact.light completed
          if retain then entry := entry.insert index compact
        | .error _ =>
          fallbackRays := fallbackRays+1
          if fallback.isNone then
            let volume := (world.prefix completed).build
            fallback := some (ProgressiveRaster.Kernel.of (volume.field r.field.run)
              r.size r.material r.resolution)
          light := fallback.bind (fun kernel => kernel.sampleLight i j)
      let color := light.map (ProgressiveRaster.Lighting.shade state.kernel.base)
      state := {state with
        pixels := state.pixels.set! index color
        visited := state.visited.set! index 1
        rays := state.rays+1}
    state := {state with cursor := width*width}
    if !(← live) then return none
    let some frame := ProgressiveRaster.frame state | return some (.error "Invalid ideal timeline frame")
    if frame.complete then
      let memo : Memo := {
        entry := if retain then some entry else none
        hits := m.hits+(if hit then 1 else 0)
        misses := m.misses+(if hit then 0 else 1)
        reusedRows := if hit then 0 else entry.scene.reused
        fallbackRays := m.fallbackRays+fallbackRays
        lastHits := hits
        lastMisses := misses
        setupNs := setupNs
        rasterNs := (← IO.monoNanosNow)-clock}
      return some (.ok ⟨frame.rgba,completed,total,memo⟩)
    partialFrame frame.samples (r.resolution*r.resolution) frame.rgba
    let some next := state.next | return some (.error "Missing next ideal timeline lattice")
    state := next
  return some (.error "Ideal timeline render did not finish")

end Progred.IdealTimeline
