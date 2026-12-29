import Progred.IdealTimeline
import Progred.IdealRevision
import Progred.NativeField
import Progred.NativeExactField

/-! A bounded native selected-time renderer for the authored general
world-volume request. The cache owns only immutable numeric data, never
view identity or authored graph state. The outside effect owns publication. -/
namespace Progred.IdealTimeline
open Progred.CAD Progred.CAD.IdealSweep

def prepareReview (r : Prelude.IdealTimelineRequest) : Except String CamReview.Prepared := do
  if !finite r.size || !(r.size > 0) || r.size > coordinateLimit/4 ||
    r.resolution == 0 || r.resolution > 512 then throw "Invalid ideal model bounds or resolution"
  CamReview.prepare r.program

def prepare (r : Prelude.IdealTimelineRequest) : Except String SweepRows :=
  (prepareReview r).map (·.world)

structure Key where
  graph : String
  sizeBits : UInt64
  resolution : Nat
  angles : Progred.OrbitAngles
  rows : Array (Array UInt64)
  deriving DecidableEq

def Key.of (r : Prelude.IdealTimelineRequest) (world : SweepRows)
    (angles : Progred.OrbitAngles := .home) : Key :=
  ⟨Symbolic.exportExpr r.field.expression,r.size.toBits,r.resolution,angles,world.rows.toArray.map rowKey⟩

def Key.sameRayOwner (a b : Key) : Bool :=
  a.graph == b.graph && a.sizeBits == b.sizeBits && a.resolution == b.resolution && a.angles == b.angles

def Key.sameGeometry (a b : Key) : Bool :=
  a.graph == b.graph && a.sizeBits == b.sizeBits && a.rows == b.rows

/-- Only the proved classification interval and compiled binary64 lighting
words are retained. Temporary boundary and normal probe data is released. -/
structure RayInterval where
  valid : Interval
  lights : Array LightingEvent
  word : UInt16
  threshold : Float

def RayInterval.of (r : AnchoredRay) (word : UInt16) (threshold : Float) : RayInterval :=
  -- The temporal lighting remains exact even if an exceptional value
  -- cannot support a revision proof. Normalize metadata once, not on
  -- every warmed selected-time history lookup.
  if finite threshold && r.lights.all (fun ev => finite ev.value.intensity && finite ev.value.glossy) then
    ⟨r.certificate.valid,r.lights,word,threshold⟩
  else ⟨r.certificate.valid,r.lights,65535,0⟩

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

/-- One selected-time raster, not a sequence of dense frames. Retain exact
lighting and visited bits independently of material, including the sparse draft
when interaction pauses. Geometry identity is the containing Memo entry. -/
structure SelectedRaster where
  -- This is the same immutable Entry object published in Memo.entry, a
  -- shared reference rather than another historical cache. Certificates
  -- must always read this exact provider snapshot, never a later entry.
  entry : Entry
  completed : Nat
  stride : Nat
  rays : Nat
  visited : ByteArray
  lights : Array (Option Lighting)
  backing : Option IdealRevision.Packed

def SelectedRaster.valid (s : SelectedRaster) (key : Key) : Bool :=
  let n := key.resolution*key.resolution
  s.entry.key == key && s.completed ≤ s.entry.scene.count &&
    s.entry.samples.size == n && s.visited.size == n && s.lights.size == n &&
    (s.backing.map (fun p => p.valid n)).getD true

/-- The same first retained interval that supplied the selected light.
The paired entry is immutable; a later same-key eviction cannot switch
this logical certificate to stale packed backing. -/
def SelectedRaster.provider (s : SelectedRaster) (i : Nat) : Option RayInterval :=
  if i < s.visited.size && s.visited[i]! == 1 then
    (s.entry.samples[i]?).bind (fun intervals => intervals.find? (·.includes s.completed))
  else none

def SelectedRaster.certificateAt (s : SelectedRaster) (i : Nat) : Option (Nat × Float) := do
  guard (i < s.visited.size && s.visited[i]! == 1)
  if let some interval := s.provider i then return (interval.word.toNat,interval.threshold)
  let packed ← s.backing
  guard (i < packed.thresholds.size && 2*i+1 < packed.words.size)
  return (packed.wordAt i,packed.thresholds[i]!)

structure Memo where
  entry : Option Entry := none
  selected : Option SelectedRaster := none
  hits : Nat := 0
  misses : Nat := 0
  reusedRows : Nat := 0
  fallbackRays : Nat := 0
  lastHits : Nat := 0
  lastMisses : Nat := 0
  lastRevisionHits : Nat := 0
  lastTransferredIntervals : Nat := 0
  lastTemporalSelectedHits : Nat := 0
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
  complete : Bool := true
  samples : Nat := 0

def init (key : Key) (world : SweepRows) (old : Option Entry) :
    Except String (Entry × Bool) := do
  if let some e := old then
    if e.key = key then return (e,true)
  let scene : Scene ← match old with
    | some e =>
      if e.key.sameGeometry key then
        pure {e.scene with reused := e.scene.rows.size}
      else compile world.rows e.scene.rows
    | none => compile world.rows
  return (⟨key,scene,Array.replicate (key.resolution*key.resolution) #[],0,0⟩,false)

def rasterState (r : Prelude.IdealTimelineRequest) (camera : Progred.OrbitCamera := .home) : ProgressiveRaster.State :=
  let n := r.resolution
  let stride := if n ≥ 256 then 16 else if n ≥ 8 then 8 else 1
  ⟨0,ProgressiveRaster.Kernel.of r.field.run r.size r.material n camera,n,stride,0,0,0,
    Array.replicate (n*n) none,⟨Array.replicate (n*n) 0⟩,Array.replicate (n*n) none⟩

/-- Render only the selected time. Exact final-lattice rays are reused
across refinement; partial frames are explicitly provisional and not
retained as final rasters. Unsupported point/event cases fall back to the
same selected spatial volume, not a heightfield or a guessed sign. -/
def render (m : Memo) (r : Prelude.IdealTimelineRequest) (world : SweepRows)
    (requested : Option Nat) (live : IO Bool := pure true)
    (partialFrame : Nat → Nat → ByteArray → IO Unit := fun _ _ _ => pure ())
    (draftOnly : Bool := false) (retainTemporal : Bool := true)
    (angles : Progred.OrbitAngles := .home) : IO (Option (Except String Rendered)) := do
  if !(← live) then return none
  if !finite r.size || !(r.size > 0) || r.size > coordinateLimit/4 ||
      r.resolution == 0 || r.resolution > 512 then return some (.error "Invalid ideal model bounds or resolution")
  let clock ← IO.monoNanosNow
  let key := Key.of r world angles
  let camera := Progred.OrbitCamera.of angles
  let retain := retainTemporal && key.graph.length ≤ 262144
  let retainRevision := retain && !System.Platform.isEmscripten
  let prior := if retain then m.entry else none
  let .ok (initial,hit) := init key world prior | return some (.error "Invalid temporal sweep index")
  let mut entry := initial
  let total := entry.scene.count
  let completed := min total (requested.getD total)
  let base := (← NativeExactField.prepare r.field).getD r.field.run
  if !(← live) then return none
  let setupNs := (← IO.monoNanosNow)-clock
  let clock ← IO.monoNanosNow
  let mut state := rasterState r camera
  let mut resumed := 0
  -- Old packed backing is merely optional allocation reuse. Logical
  -- certificate lookup always uses the old selected's paired Entry.
  let seed : Option SelectedRaster := do
    guard retainRevision
    let e ← prior
    let selected ← m.selected
    guard (e.key.sameRayOwner key && selected.valid e.key)
    return selected
  let mut backing := seed.bind (·.backing)
  let mut backingNeeded := false
  if hit then
    if let some selected := m.selected then
      if selected.completed == completed && selected.valid key then
        -- Resume from the selected's exact provider snapshot, not an
        -- independently paired later same-key entry with evicted slots.
        entry := selected.entry
        let old := {state with
          stride := selected.stride
          rays := selected.rays
          visited := selected.visited
          lights := selected.lights
          pixels := selected.lights.map (Option.map (ProgressiveRaster.Lighting.shade state.kernel.base))}
        state := {old with cursor := old.width*old.width}
        resumed := selected.rays
        backing := selected.backing
        backingNeeded := backing.isSome
  -- Full-world temporal reuse requires equal counts and an exact owner.
  -- Every copied interval independently proves the entire changed middle
  -- strictly irrelevant at its own trace and normal probes. Equal-count
  -- prefix/suffix keep unchanged sweeps at the same chronological index.
  -- Insert/delete/large/global revisions never inherit old time history.
  let historyRevision : Option (Entry × IdealRevision.Delta) := do
    guard (!hit && retainRevision)
    let e ← prior
    guard (e.key.sameRayOwner key)
    let d ← IdealRevision.alignedDelta e.scene initial.scene
    return (e,d)
  let selectedPlan : Option (SelectedRaster × IdealRevision.Delta) := do
    guard retainRevision
    let e ← prior
    let selected ← seed
    let plan : Option IdealRevision.Delta :=
      if hit then
        if selected.completed == completed then none
        else IdealRevision.temporalDelta initial.scene selected.completed completed
      else if selected.completed == e.scene.count && completed == initial.scene.count &&
          e.scene.count == initial.scene.count then historyRevision.map (·.2)
      else IdealRevision.delta (IdealRevision.selectedPrefix e.scene selected.completed) (IdealRevision.selectedPrefix initial.scene completed)
    let d ← plan
    return (selected,d)
  let mut revisionHits := 0
  let mut temporalSelectedHits := 0
  let mut transferredIntervals := 0
  let mut fallback : Option ProgressiveRaster.Kernel := none
  let mut hits := 0
  let mut misses := 0
  let mut fallbackRays := 0
  for _ in [:5] do
    let width := state.width
    let offset := 2%state.stride
    for cursor in [state.cursor:width*width] do
      if cursor%16 == 0 && !(← live) then return none
      let i := offset+(cursor%width)*state.stride
      let j := offset+(cursor/width)*state.stride
      let index := j*r.resolution+i
      if state.visited[index]! != 0 then continue
      let mut light : Option Lighting := none
      let mut word := IdealRevision.unsupported
      let mut threshold := 0.0
      let mut historySupplies := false
      -- Ordinary warm path: the existing first covering interval is
      -- the exact current supplier. Its metadata will be read only if
      -- a later selected revision actually needs a certificate.
      if let some cached := entry.samples[index]!.find? (·.includes completed) then
        hits := hits+1
        light := cached.light completed
        historySupplies := true
      else
        let mut aligned : Option RayInterval := none
        let mut retainedAligned : Option RayInterval := none
        if let some (old,d) := historyRevision then
          let o := origin r.size r.resolution i j camera
          for interval in old.samples[index]! do
            if interval.lights.all (fun ev => finite ev.value.intensity && finite ev.value.glossy) &&
              IdealRevision.reusable d interval.word.toNat interval.threshold o camera.direction r.size then
              entry := entry.insert index interval
              if interval.includes completed then aligned := some interval
          transferredIntervals := transferredIntervals+entry.samples[index]!.size
          retainedAligned := entry.samples[index]!.find? (·.includes completed)
        -- Choose the actual first retained supplier after ALL capped
        -- inserts; never claim an unstored interval as the provider.
        if let some cached := retainedAligned then
          revisionHits := revisionHits+1
          light := cached.light completed
          historySupplies := true
        else if let some cached := aligned then
          revisionHits := revisionHits+1
          light := cached.light completed
          word := cached.word.toNat
          threshold := cached.threshold
        else
          let previous : Option (Option Lighting × Nat × Float) := do
            let (selected,d) ← selectedPlan
            let (w,t) ← selected.certificateAt index
            guard (IdealRevision.reusable d w t (origin r.size r.resolution i j camera) camera.direction r.size)
            return (selected.lights[index]!,w,t)
          if let some (value,w,t) := previous then
            if hit then temporalSelectedHits := temporalSelectedHits+1
            else revisionHits := revisionHits+1
            light := value
            word := w
            threshold := t
          else
            misses := misses+1
            let keepHistory := retain && (r.resolution ≤ 160 ||
              (ProgressiveRaster.onLattice 4 i && ProgressiveRaster.onLattice 4 j))
            let computed : Except String (Option Lighting × UInt16 × Float × Option RayInterval) := do
              let o := origin r.size r.resolution i j camera
              if keepHistory then
                let (cert,w) ← anchorRecorded entry.scene base o camera.direction (r.size*0.95) completed
                let (ray,t) ← attachNormalRecorded entry.scene base cert r.size camera.direction
                let compact := RayInterval.of ray w t
                return (none,compact.word,compact.threshold,some compact)
              else
                let (cert,w) ← selectedAnchorRecorded entry.scene base o camera.direction (r.size*0.95) completed
                let (value,t) ← selectedLightingRecorded entry.scene base cert r.size completed camera.direction
                return (value,w,t,none)
            match computed with
            | .ok (value,w,t,compact) =>
              if let some interval := compact then
                entry := entry.insert index interval
                if let some supplying := entry.samples[index]!.find? (·.includes completed) then
                  light := supplying.light completed
                  historySupplies := true
                else
                  light := interval.light completed
                  word := interval.word.toNat
                  threshold := interval.threshold
              else
                light := value
                word := w.toNat
                threshold := t
            | .error _ =>
              fallbackRays := fallbackRays+1
              if fallback.isNone then
                let volume := (world.prefix completed).build
                fallback := some (ProgressiveRaster.Kernel.of (volume.field r.field.run)
                  r.size r.material r.resolution camera)
              light := fallback.bind (fun kernel => kernel.sampleLight i j)
      -- Only a visited ray with no exact retained supplier needs packed
      -- backing; unsupported results use canonical sentinel bits. A
      -- warmed interval performs none of this materialization.
      if retainRevision && !historySupplies then
        if !finite threshold || light.any (fun l => !finite l.intensity || !finite l.glossy) then
          word := IdealRevision.unsupported
          threshold := 0
        backingNeeded := true
        let packed := match backing with
          | some p => p
          | none => IdealRevision.Packed.empty (r.resolution*r.resolution)
        match seed with
        | some old =>
          if old.visited[index]! != 1 then
            backing := some (packed.set index word threshold)
          else if !packed.sameBitsAt index word threshold then
            backing := some (packed.set index word threshold)
          else backing := some packed
        | none => backing := some (packed.set index word threshold)
      let color := light.map (ProgressiveRaster.Lighting.shade state.kernel.base)
      state := {state with
        pixels := state.pixels.set! index color
        visited := state.visited.set! index 1
        lights := state.lights.set! index light
        rays := state.rays+1}
    state := {state with cursor := width*width}
    if !(← live) then return none
    let some frame := ProgressiveRaster.frame state | return some (.error "Invalid ideal timeline frame")
    if frame.complete || (draftOnly && frame.width ≥ 32) then
      let memo : Memo := {
        entry := if retain then some entry else none
        selected := if retain then some ⟨entry,completed,state.stride,state.rays,state.visited,state.lights,(if backingNeeded then backing else none)⟩ else none
        hits := m.hits+(if hit then 1 else 0)
        misses := m.misses+(if hit then 0 else 1)
        reusedRows := if hit then 0 else entry.scene.reused
        fallbackRays := m.fallbackRays+fallbackRays
        lastHits := hits+resumed+revisionHits+temporalSelectedHits
        lastRevisionHits := revisionHits
        lastTransferredIntervals := transferredIntervals
        lastTemporalSelectedHits := temporalSelectedHits
        lastMisses := misses
        setupNs := setupNs
        rasterNs := (← IO.monoNanosNow)-clock}
      return some (.ok ⟨frame.rgba,completed,total,memo,frame.complete,frame.samples⟩)
    partialFrame frame.samples (r.resolution*r.resolution) frame.rgba
    let some next := state.next | return some (.error "Missing next ideal timeline lattice")
    state := next
  return some (.error "Ideal timeline render did not finish")

end Progred.IdealTimeline
