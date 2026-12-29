import Progred.IdealLocality
import Progred.IdealRevision
import Progred.CamExport
import Progred.Outside
import Lean

/-! Independent recorder for actual production selected raster. No temporary shadow renderer. -/
namespace Progred.IdealRevisionProductCheck
open Progred Lean CAD CAD.IdealSweep

def check (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

def checked {α : Type} : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError e)

-- Coarse code 0 = inside at extent; 1..32 = first inside at that
-- coarse position; 33 = all 33 samples outside. Low 10 bits record
-- actual midpoint decisions least significant bit first (inside=1).
-- 0xffff and malformed codes are never eligible for reuse.
def unsupported : Nat := 65535
def encode (coarse bits : Nat) : Nat := coarse*1024+bits
def decode (word : Nat) : Option (Nat × Nat) := do
  guard (word < 65536)
  let coarse := word / 1024
  let bits := word % 1024
  guard (decide (coarse ≤ 33))
  guard ((coarse != 0 && coarse != 33) || bits == 0)
  return (coarse,bits)

def coarseT (extent : Float) (i : Nat) : Float :=
  if i == 0 then extent else extent-(2*extent)*i.toFloat/32

def sampleAt (o d : Point) (t : Float) : Point := o.add (d.scale t)

-- Duplicate only fixed sample control flow from selectedAnchor for the
-- experimental recorder. Reference comparison uses original CAD.trace.
@[noinline] def recordTrace (scene : IdealTimeline.Scene) (base : CAD.Field)
    (o d : Point) (extent : Float) (k : Nat) :
    Except String (Nat × Option Point) := do
  if k > scene.count || !(extent > 0) || !finite extent then throw "Invalid anchor"
  let inside := fun t => do
    let p := sampleAt o d t
    let b := base.at p
    if !finite b || !boundedPoint p then throw "Unsupported finite point"
    return b ≤ 0 && !(scene.tree.any (fun q => q.prefixNegative p k))
  if ← inside extent then return (encode 0 0,some (sampleAt o d extent))
  let mut upper := extent
  for i in [1:33] do
    let lower := coarseT extent i
    if ← inside lower then
      let mut lo := lower
      let mut hi := upper
      let mut bits := 0
      for j in [:10] do
        let middle := (lo+hi)/2
        if ← inside middle then
          lo := middle
          bits := bits+2^j
        else
          hi := middle
      return (encode i bits,some (sampleAt o d lo))
    upper := lower
  return (encode 33 0,none)

structure Replay where
  points : Array Point
  hit : Option Point

-- Reconstruct the actual original probes, not a continuous geometric
-- ray approximation or a changed depth quantization.
@[noinline] def replay (word : Nat) (o d : Point) (extent : Float) : Option Replay := do
  let (coarse,bits) ← decode word
  let mut points := #[sampleAt o d extent]
  if coarse == 0 then return ⟨points,some points[0]!⟩
  for i in [1:(min coarse 32)+1] do
    points := points.push (sampleAt o d (coarseT extent i))
  if coarse == 33 then return ⟨points,none⟩
  let mut lo := coarseT extent coarse
  let mut hi := coarseT extent (coarse-1)
  for j in [:10] do
    let t := (lo+hi)/2
    points := points.push (sampleAt o d t)
    if bits / (2^j) % 2 == 1 then lo := t else hi := t
  return ⟨points,some (sampleAt o d lo)⟩

def normalPoints (p : Point) (size : Float) : Array Point :=
  let e := size/2000
  #[⟨p.x+e,p.y,p.z⟩,⟨p.x-e,p.y,p.z⟩,⟨p.x,p.y+e,p.z⟩,
    ⟨p.x,p.y-e,p.z⟩,⟨p.x,p.y,p.z+e⟩,⟨p.x,p.y,p.z-e⟩]

abbrev Lighting := ProgressiveRaster.Lighting

structure Sample where
  word : Nat
  threshold : Float
  light : Option Lighting

-- A single conservative threshold bounds every actual normal probe:
-- unchanged base b suffices, not an inferred SDF/Lipschitz constant or
-- a signed-distance approximation of the old final surface.
@[noinline] def recordSample (scene : IdealTimeline.Scene) (base : CAD.Field)
    (o d : Point) (size : Float) (k : Nat) : Except String Sample := do
  let (word,hit) ← recordTrace scene base o d (size*0.95) k
  let some p := hit | return ⟨word,0,none⟩
  let mut threshold := -(1/0)
  let mut streams : Array IdealTimeline.ScalarHistory := #[]
  for q in normalPoints p size do
    let b := base.at q
    if !boundedPoint q || !finite b then throw "Invalid normal probe"
    let v := scene.selectedScalar b q k
    if !finite v then throw "Invalid selected scalar"
    threshold := max threshold (-b)
    streams := streams.push ⟨v,#[],false⟩
  let light := IdealTimeline.lightFrom streams k d
  if !finite threshold || !finite light.intensity || !finite light.glossy then
    throw "Unsupported normal result"
  return ⟨word,threshold,some light⟩

def samePoint (a b : Point) : Bool :=
  a.x.toBits == b.x.toBits && a.y.toBits == b.y.toBits && a.z.toBits == b.z.toBits

def sameSweep (a b : Option BallSweep) : Bool :=
  match a,b with
  | some x,some y =>
    samePoint x.centres.start y.centres.start &&
      samePoint x.centres.stop y.centres.stop && x.radius.toBits == y.radius.toBits
  | _,_ => false

def sameLight (a b : Option Lighting) : Bool :=
  match a,b with
  | none,none => true
  | some x,some y => IdealTimeline.sameLighting x y
  | _,_ => false

def productTimed (r : Prelude.IdealTimelineRequest) (world : SweepRows)
    (k : Nat) (angles : OrbitAngles) (prior : IdealTimeline.Memo) :
    IO (IdealTimeline.Rendered × Nat) := do
  let t ← IO.monoNanosNow
  let some result ← IdealTimeline.render prior r world (some k) (angles := angles) |
    throw (IO.userError "Unexpected baseline product cancellation")
  let answer ← checked result
  check (answer.complete && answer.completed == k) "Product baseline not exact final selected time"
  let sealed ← IO.mkRef answer
  let stop ← IO.monoNanosNow
  let retained ← sealed.get
  return (retained,(stop-t)/1000)

unsafe def request (rt : Run.Runtime) (doc : Document) : IO Prelude.IdealTimelineRequest := do
  match ← CamExport.eval rt doc "ideal knurled surface preview" [] Prelude.LayerOutput
      (mkConst ``Prelude.LayerOutput) with
  | .idealTimeline r => pure r
  | _ => throw (IO.userError "Missing authored ideal timeline")

unsafe def requestFile (rt : Run.Runtime) (path : String) : IO Prelude.IdealTimelineRequest := do
  request rt (← CamExport.readDoc path)

-- Bend the shared endpoint of two actual neighboring prepared world
-- sweeps; does not touch source GID. A separate test below edits the
-- explicit authored point in an actual asymmetric GID in memory.
def bendRows : List (List BallSweep) → Option (List (List BallSweep))
  | [] => none
  | (a::b::tail)::rs =>
    if samePoint a.centres.stop b.centres.start then
      let p := a.centres.stop
      let q := {p with z := p.z-0.4}
      let aa := {a with centres := {a.centres with stop := q}}
      let bb := {b with centres := {b.centres with start := q}}
      let changed := aa::bb::tail
      some (changed::rs)
    else (bendRows rs).map (fun next => (a::b::tail)::next)
  | r::rs => (bendRows rs).map (fun next => r::next)

def encodingGate : IO Unit := do
  check ((IdealRevision.decode unsupported).isNone && (IdealRevision.decode (encode 33 4)).isNone &&
    (IdealRevision.decode (encode 0 4)).isNone && (IdealRevision.decode (encode 34 0)).isNone) "Sentinel/invalid encoding accepted"
  for coarse in [1:33] do
    for bits in [:1024] do
      check (IdealRevision.decode (encode coarse bits) == some (coarse,bits)) "Descriptor roundtrip failed"
  check (IdealRevision.decode (encode 0 0) == some (0,0) && IdealRevision.decode (encode 33 0) == some (33,0))
    "Initial-inside or no-hit encoding failed"
  let negativeZero := Float.ofBits 0x8000000000000000
  let packed := (IdealRevision.Packed.empty 2).set 0 (encode 33 0) negativeZero
  check (packed.sameBitsAt 0 (encode 33 0) negativeZero &&
    !packed.sameBitsAt 0 (encode 33 0) 0 &&
    !packed.sameBitsAt 0 (encode 0 0) negativeZero)
    "Conditional packed update must compare exact word and signed-zero bits"

-- Mathematical geometry-only negative controls. Existing bounds must
-- fail closed at exact contact (including signed-zero threshold), just
-- inside and nonfinite threshold/point; no machining safety claim.
def negativeGate : IO Unit := do
  let contact : BallSweep := ⟨⟨⟨0,0,0⟩,⟨0,0,0⟩⟩,1⟩
  let t := IdealTimeline.build 32 [Prepared.of contact 0]
  let d : IdealRevision.Delta := ⟨t,none,1,0,0,0⟩
  let below := Float.ofBits 0x3fefffffffffffff
  let minusZero := Float.ofBits 0x8000000000000000
  let nan := Float.ofBits 0x7ff8000000000000
  let inf := Float.ofBits 0x7ff0000000000000
  check (!IdealRevision.allSafe d #[⟨1,0,0⟩] 0 && !IdealRevision.allSafe d #[⟨1,0,0⟩] minusZero &&
    !IdealRevision.allSafe d #[⟨below,0,0⟩] 0) "Tangent/near-zero cut guard discarded equality or inside"
  check (IdealRevision.allSafe d #[⟨2,0,0⟩] 0) "Strictly distant cut not certified"
  check (!IdealRevision.allSafe d #[⟨2,0,0⟩] nan && !IdealRevision.allSafe d #[⟨2,0,0⟩] inf &&
    !IdealRevision.allSafe d #[⟨nan,0,0⟩] 0) "Nonfinite bound/point accepted"
  check (!IdealRevision.reusable d unsupported 0 ⟨0,0,0⟩ ⟨0,0,1⟩ 1)
    "Exceptional descriptor accepted"
  let empty : IdealRevision.Delta := ⟨none,none,0,0,0,0⟩
  let raw : IdealTimeline.AnchoredRay := ⟨⟨⟨0,1⟩,none⟩,#[],#[⟨0,⟨nan,0⟩⟩]⟩
  let normalized := IdealTimeline.RayInterval.of raw 0 0
  check (normalized.word.toNat == unsupported && normalized.threshold.toBits == (0.0 : Float).toBits &&
    normalized.lights[0]!.value.intensity.toBits == nan.toBits)
    "Unsupported interval metadata must normalize without changing actual light events"
  check (!IdealRevision.reusable empty (encode 33 0) nan ⟨0,0,0⟩ ⟨0,0,1⟩ 1 &&
    !IdealRevision.reusable empty unsupported 0 ⟨0,0,0⟩ ⟨0,0,1⟩ 1) "Invalid prior retained with unchanged prefix"


def verify (r : Prelude.IdealTimelineRequest) (world : SweepRows) (k : Nat)
    (angles : OrbitAngles) (ans : IdealTimeline.Rendered) (complete : Bool := true) : IO Unit := do
  let some selected := ans.memo.selected | throw (IO.userError "No real selected raster")
  let some e := ans.memo.entry | throw (IO.userError "No current temporal scene")
  let n := r.resolution*r.resolution
  check (selected.valid e.key && selected.completed == k && selected.visited.size == n && selected.lights.size == n &&
    selected.entry.intervals == e.intervals && selected.entry.events == e.events &&
    selected.rays == (selected.visited.data.foldl (fun a b => a+b.toNat) 0) &&
    ans.complete == complete && (!complete || selected.rays == n))
    "Packed actual product payload/visited-count mismatch"
  let scene ← checked (IdealTimeline.compile world.rows)
  check (e.key == IdealTimeline.Key.of r world angles && e.withinBudget) "Actual temporal owner or caps differ"
  let base := (← NativeExactField.prepare r.field).getD r.field.run
  let camera := OrbitCamera.of angles
  let independent := ProgressiveRaster.Kernel.of ((world.prefix k).build.field r.field.run)
    r.size r.material r.resolution camera
  let mut full : Array (Option Lighting) := #[]
  let mut historyVisited := 0
  let mut packedVisited := 0
  for j in [:r.resolution] do
    for i in [:r.resolution] do
      let index := j*r.resolution+i
      let raw := independent.sampleLight i j
      full := full.push raw
      if selected.visited[index]! == 1 then
        let expected ← checked (recordSample scene base (IdealTimeline.origin r.size r.resolution i j camera)
          camera.direction r.size k)
        let some (word,threshold) := selected.certificateAt index | throw (IO.userError "Visited selected pixel has no logical certificate")
        check (word == expected.word && threshold.toBits == expected.threshold.toBits &&
          sameLight selected.lights[index]! expected.light && sameLight selected.lights[index]! raw)
          "Actual product logical descriptor, binary64 threshold or raw reference lighting mismatch"
        let actual := e.samples[index]!.find? (·.includes k)
        if let some supplying := selected.provider index then
          historyVisited := historyVisited+1
          let some chosen := actual | throw (IO.userError "Selected paired history not present in published current entry")
          check (supplying.word == chosen.word && supplying.threshold.toBits == chosen.threshold.toBits &&
            sameLight (supplying.light k) selected.lights[index]! &&
            sameLight (chosen.light k) selected.lights[index]!)
            "Selected logical provider differs from actual first covering supplier"
        else
          packedVisited := packedVisited+1
          check actual.isNone "Packed selected backing used despite exact retained supplier"
          let some packed := selected.backing | throw (IO.userError "Uncovered visited ray missing packed backing")
          check (packed.sameBitsAt index word threshold) "Packed fallback differs from logical certificate"
  if complete then
    check (ans.bytes == ProgressiveRaster.recolor full r.material) "Independent full exact product RGBA mismatch"
  let payload := (selected.backing.map (fun p => p.words.size+8*p.thresholds.size)).getD 0
  check (historyVisited+packedVisited == selected.rays &&
    selected.backing.isSome == (packedVisited > 0) &&
    payload == (if packedVisited > 0 then 10*n else 0)) "Selected provider/packed payload accounting failed"
  let storedIntervals := e.samples.foldl (fun a xs => a+xs.size) 0
  check (storedIntervals ≤ e.intervals) "Retained interval storage exceeds accounted cap"
  IO.println s!"CERT payload={payload} intervals={storedIntervals} interval_metadata_logic={10*storedIntervals} res={r.resolution} visited={selected.rays} history_visited={historyVisited} packed_visited={packedVisited} revision_hits={ans.memo.lastRevisionHits}"

/-- Independently reconstruct each currently retained temporal interval
on its new ordered scene at its own lower endpoint. Compare the complete
event stream, interval boundaries, exact descriptor and threshold, not
just one selected lighting lookup. The audited set includes every
transferred old interval still retained plus newly reconstructed ones. -/
def verifyHistory (r : Prelude.IdealTimelineRequest) (world : SweepRows)
    (angles : OrbitAngles) (ans : IdealTimeline.Rendered) : IO Unit := do
  let some entry := ans.memo.entry | throw (IO.userError "No current temporal history")
  let scene ← checked (IdealTimeline.compile world.rows)
  let base := (← NativeExactField.prepare r.field).getD r.field.run
  let c := OrbitCamera.of angles
  let mut verified := 0
  let mut events := 0
  for index in [:entry.samples.size] do
    let i := index%r.resolution
    let j := index/r.resolution
    for cached in entry.samples[index]! do
      let k := cached.valid.since
      check (k < cached.valid.endExclusive && cached.valid.endExclusive ≤ scene.count+1 &&
        cached.lights.all (fun ev => ev.completed ≥ k && ev.completed < cached.valid.endExclusive))
        "Invalid transferred temporal interval"
      let o := IdealTimeline.origin r.size r.resolution i j c
      let (cert,word) ← checked (IdealTimeline.anchorRecorded scene base o c.direction (r.size*0.95) k)
      let (ray,threshold) ← checked (IdealTimeline.attachNormalRecorded scene base cert r.size c.direction)
      check (cached.valid.since == cert.valid.since && cached.valid.endExclusive == cert.valid.endExclusive &&
        cached.word == word && cached.threshold.toBits == threshold.toBits &&
        cached.lights.size == ray.lights.size &&
        (List.range cached.lights.size).all (fun q =>
          cached.lights[q]!.completed == ray.lights[q]!.completed &&
          IdealTimeline.sameLighting cached.lights[q]!.value ray.lights[q]!.value))
        "Transferred temporal validity or complete exact event stream differs"
      verified := verified+1
      events := events+cached.lights.size
  check (verified == entry.intervals && events == entry.events && entry.withinBudget &&
    ans.memo.lastTransferredIntervals ≤ verified) "Transferred temporal counted budget mismatch"
  IO.println s!"HISTORY res={r.resolution} validated_intervals={verified} events={events} transferred={ans.memo.lastTransferredIntervals} temporal_selected_hits={ans.memo.lastTemporalSelectedHits}"

unsafe def authoredDocs : IO (Document × Document) := do
  let src ← IO.FS.readFile "tests/fixtures/asymmetric-ideal.gid"
  let res := "ideal_timeline_resolution: {isa: u64, bytes: 0x1000000000000000}"
  check ((src.splitOn res).length == 2) "Expected authored fixture resolution"
  let src := src.replace res "ideal_timeline_resolution: {isa: u64, bytes: 0x6000000000000000}"
  let anchor := "point_3d_x: {isa: f64, bytes: 0x000000000000f0bf}, point_3d_y: {isa: f64, bytes: 0x000000000000f0bf}, point_3d_z: {isa: f64, bytes: 0x000000000000f83f}"
  let next := "point_3d_x: {isa: f64, bytes: 0x000000000000f0bf}, point_3d_y: {isa: f64, bytes: 0x000000000000f0bf}, point_3d_z: {isa: f64, bytes: 0x9a9999999999f13f}"
  check ((src.splitOn anchor).length == 2) "Authored local point anchor changed"
  return (← checked (← GidText.parse src),← checked (← GidText.parse (src.replace anchor next)))


unsafe def gate : IO Unit := do
  encodingGate
  negativeGate
  let rt ← Run.Runtime.load
  let cube ← requestFile rt "examples/fidget-cube-ideal-timeline.gid"
  let world ← checked (IdealTimeline.prepare cube)
  let some rows := bendRows world.rows | throw (IO.userError "Missing actual derived local sweep pair")
  let edited ← checked (prepareWorldRows rows)
  let k := world.sweeps.length
  let a : OrbitAngles := ⟨192,48⟩
  for res in [160,256] do
    let r := {cube with resolution := res}
    let (old,_) ← productTimed r world k a {}
    if res == 256 then
      let some paired := old.memo.selected | throw (IO.userError "Missing mixed old selected snapshot")
      let some oldBacking := paired.backing | throw (IO.userError "Expected actual mixed history/packed backing")
      let some i := paired.entry.samples.findIdx? (fun intervals => intervals.any (·.includes k))
        | throw (IO.userError "Missing actual history-supplied ray")
      let some (word,threshold) := paired.certificateAt i | throw (IO.userError "Missing original provider")
      -- The mixed backing deliberately contains invalid stale data where
      -- the paired history is authoritative. Evict that provider from
      -- another same-key Entry; the old selected snapshot must not consult it.
      let poisonedHistory := {paired with backing := some (oldBacking.set i (encode 0 0) (Float.ofBits 0x7ff8000000000000))}
      let later := {paired.entry with samples := paired.entry.samples.set! i #[]}
      let some (w,t) := poisonedHistory.certificateAt i | throw (IO.userError "Original paired provider lost after later eviction")
      check (later.key == paired.entry.key && later.samples[i]!.isEmpty &&
        w == word && t.toBits == threshold.toBits) "Selected lookup depended on evicted later entry or stale packed slot"
      let (resumed,_) ← productTimed r world k a {old.memo with entry := some later,selected := some poisonedHistory}
      verify r world k a resumed
      let some recovered := resumed.memo.selected | throw (IO.userError "Missing exact resumed snapshot")
      check (recovered.provider i).isSome "Resume switched to evicted later entry"
    let (next,_) ← productTimed r edited k a old.memo
    check (next.memo.lastRevisionHits*100 ≥ 95*res*res && next.memo.lastMisses > 0)
      "Actual product local revision missed eligibility threshold"
    verify r edited k a next
    let some oldEntry := old.memo.entry | throw (IO.userError "Missing old aligned temporal entry")
    check (next.memo.lastTransferredIntervals*100 ≥ 95*oldEntry.intervals &&
      next.memo.lastTransferredIntervals < oldEntry.intervals)
      "Aligned revision did not retain safe histories or incorrectly retained affected history"
    verifyHistory r edited a next
    let mut scrub := next
    for q in [k-1,k-72,k-144,k-10,k/2,k/2+1,0,k] do
      let (result,_) ← productTimed r edited q a scrub.memo
      check (result.memo.lastRevisionHits == 0 && result.memo.lastTransferredIntervals == 0)
        "Same-key time seek transferred a geometry-revision history"
      verify r edited q a result
      if res == 256 && q == k-1 then
        check (result.memo.lastTemporalSelectedHits*100 ≥ 90*(res*res-4096))
          "Same-key high-resolution temporal misses did not use bounded selected fallback"
      IO.println s!"SEEKCERT res={res} k={q} transferred={result.memo.lastTransferredIntervals} temporal_selected_hits={result.memo.lastTemporalSelectedHits} ordinary_hits={result.memo.lastHits-result.memo.lastTemporalSelectedHits} misses={result.memo.lastMisses}"
      scrub := result
    let (undone,_) ← productTimed r world k a next.memo
    verify r world k a undone
    verifyHistory r world a undone
    let (same,_) ← productTimed r world (k-1) a undone.memo
    check (same.memo.lastRevisionHits == 0) "Same-key seek used cross-revision path"
    verify r world (k-1) a same
    let (restored,_) ← productTimed r world k a same.memo
    verify r world k a restored
    let some row := world.rows.head? | throw (IO.userError "No actual sweep row")
    let appended ← checked (prepareWorldRows (world.rows++[row]))
    let (future,_) ← productTimed r appended k a restored.memo
    check (future.memo.lastRevisionHits == res*res && future.memo.lastMisses == 0 &&
      future.memo.lastTransferredIntervals == 0) "Unequal-count future-only edit transferred history or lost selected pixels"
    -- Equal-count future-only change: edit a pair in the final row, so
    -- selected pixels at half time remain exact; interval guard must
    -- nevertheless consider the complete changed future world.
    let some tailRows := bendRows world.rows.reverse | throw (IO.userError "Missing final derived row")
    let tailEdit ← checked (prepareWorldRows tailRows.reverse)
    let half := k/2
    let (halfBefore,_) ← productTimed r world half a {}
    let (halfAfter,_) ← productTimed r tailEdit half a halfBefore.memo
    check (halfAfter.memo.lastRevisionHits == res*res && halfAfter.bytes == halfBefore.bytes)
      "Aligned later-only edit changed the selected earlier prefix"
    verify r tailEdit half a halfAfter
    verifyHistory r tailEdit a halfAfter
    let some selected := future.memo.selected | throw (IO.userError "No retained exact raster")
    let some fodder := selected.backing | throw (IO.userError "Future-only selected reuse must have packed backing")
    let broken := {selected with backing := some (fodder.set 0 unsupported 0)}
    let (repaired,_) ← productTimed r world k a {future.memo with selected := some broken}
    check (repaired.memo.lastRevisionHits == res*res-1 && repaired.memo.lastMisses == 1)
      "Invalid sentinel reused across revision"
    verify r world k a repaired
    let malformed := {selected with backing := some (fodder.set 0 (fodder.wordAt 0) (Float.ofBits 0x7ff8000000000000))}
    let (finiteRepair,_) ← productTimed r world k a {future.memo with selected := some malformed}
    check (finiteRepair.memo.lastRevisionHits == res*res-1 && finiteRepair.memo.lastMisses == 1)
      "Previously visited nonfinite threshold was retained"
    verify r world k a finiteRepair
    let reordered ← checked (prepareWorldRows world.rows.reverse)
    let (globalResult,_) ← productTimed r reordered k a repaired.memo
    check (globalResult.memo.lastRevisionHits == 0 && globalResult.memo.lastTransferredIntervals == 0) "Unbounded geometry edit retained old selection"
    let (camera,_) ← productTimed r world k .home repaired.memo
    check (camera.memo.lastRevisionHits == 0) "Wrong camera retained old selection"
    let some originalSelection := repaired.memo.selected | throw (IO.userError "Missing original selected owner")
    let some differentOwner := camera.memo.entry | throw (IO.userError "Missing changed camera owner")
    check (!originalSelection.valid differentOwner.key) "Old paired selected owner accepted changed camera"
    let (resize,_) ← productTimed {r with resolution := 96} world k a repaired.memo
    check (resize.memo.lastRevisionHits == 0) "Wrong resolution retained old selection"
    let (size,_) ← productTimed {r with size := r.size+1} world k a repaired.memo
    check (size.memo.lastRevisionHits == 0) "Wrong size retained old selection"
    let wrongBase := {r with field := Symbolic.reify (fun _ _ _ => .lit 1)}
    let (baseChanged,_) ← productTimed wrongBase world k a repaired.memo
    check (baseChanged.memo.lastRevisionHits == 0) "Wrong base retained old selection"
    let invalid := {r with resolution := 17, field := Symbolic.reify (fun _ _ _ => .lit (Float.ofBits 0x7ff8000000000000))}
    let (fallback,_) ← productTimed invalid world k a repaired.memo
    let some fallbackPixels := fallback.memo.selected | throw (IO.userError "Missing fallback selected raster")
    check (fallback.memo.lastRevisionHits == 0 && fallback.memo.fallbackRays-repaired.memo.fallbackRays == 17*17 &&
      (List.range (17*17)).all (fun i => (fallbackPixels.certificateAt i).map (·.1) == some unsupported))
      "Exceptional actual fallback pixel retained a reusable certificate"
    let some draftAnswer ← IdealTimeline.render {} r world (some k) (draftOnly := true) (angles := a)
      | throw (IO.userError "Draft canceled")
    let draft ← checked draftAnswer
    if !draft.complete then
      verify r world k a draft false
      let some draftPixels := draft.memo.selected | throw (IO.userError "Missing partial selected payload")
      let some unseen := draftPixels.visited.data.findIdx? (· == 0) | throw (IO.userError "Draft did not leave unvisited rays")
      -- Seed bytes from the same owner may contain old/unvisited payload,
      -- but the independent visited bit must prevent semantic reuse.
      let packed := match draftPixels.backing with
        | some p => p
        | none => IdealRevision.Packed.empty (res*res)
      let poisoned := {draftPixels with backing := some (packed.set unseen (encode 0 0) (Float.ofBits 0x7ff8000000000000))}
      let poisonedMemo := {draft.memo with selected := some poisoned}
      let some editedAnswer ← IdealTimeline.render poisonedMemo r edited (some k) (draftOnly := true) (angles := a)
        | throw (IO.userError "Edited draft canceled")
      let editedDraft ← checked editedAnswer
      verify r edited k a editedDraft false
      let (refined,_) ← productTimed r edited k a editedDraft.memo
      verify r edited k a refined
  let (oldDoc,newDoc) ← authoredDocs
  let r ← request rt oldDoc
  let rr ← request rt newDoc
  let ow ← checked (IdealTimeline.prepare r)
  let nw ← checked (IdealTimeline.prepare rr)
  let k := ow.sweeps.length
  let a : OrbitAngles := ⟨-240,-88⟩
  let (old,_) ← productTimed r ow k a {}
  let some e := old.memo.entry | throw (IO.userError "Missing actual prior cache")
  let saturated := {e with samples := Array.replicate (96*96) #[], intervals := IdealTimeline.maxIntervals, events := IdealTimeline.maxEvents}
  let (denied,_) ← productTimed r ow k a {old.memo with entry := some saturated,selected := none}
  let some deniedSelection := denied.memo.selected | throw (IO.userError "Cap denial lost exact selected raster")
  let some deniedEntry := denied.memo.entry | throw (IO.userError "Cap denial lost current entry")
  check (deniedEntry.samples.all Array.isEmpty && deniedSelection.backing.isSome &&
    denied.memo.lastMisses == 96*96) "Real retained-budget denial did not publish exact packed-only selection"
  verify r ow k a denied
  let some laterRow := ow.rows.head? | throw (IO.userError "Missing actual asymmetric row")
  let futureOnly ← checked (prepareWorldRows (ow.rows++[laterRow]))
  let (fromDenied,_) ← productTimed r futureOnly k a denied.memo
  check (fromDenied.memo.lastRevisionHits == 96*96 && fromDenied.memo.lastTransferredIntervals == 0)
    "Packed-only selected raster after interval cap denial lost exact future-prefix reuse"
  verify r futureOnly k a fromDenied
  let (localized,_) ← productTimed rr nw k a old.memo
  check (localized.memo.lastRevisionHits*100 ≥ 95*96*96 && localized.memo.lastMisses > 0)
    "Actual asymmetric authored point did not retain local rays"
  verify rr nw k a localized
  verifyHistory rr nw a localized
  let (undone,_) ← productTimed r ow k a localized.memo
  verify r ow k a undone
  verifyHistory r ow a undone
  let some sw := ow.sweeps.head? | throw (IO.userError "Missing asymmetric sweep")
  let ins ← checked (prepareWorldRows ([{sw with radius := sw.radius+0.27}]::ow.rows))
  let (inserted,_) ← productTimed r ins (k+1) a old.memo
  check (inserted.memo.lastTransferredIntervals == 0) "Unequal-count insert transferred old histories"
  verify r ins (k+1) a inserted
  let (deleted,_) ← productTimed r ow k a inserted.memo
  check (deleted.memo.lastTransferredIntervals == 0) "Unequal-count delete transferred old histories"
  verify r ow k a deleted
  let reversed ← checked (prepareWorldRows ow.rows.reverse)
  let (reordered,_) ← productTimed r reversed k a old.memo
  verify r reversed k a reordered
  verifyHistory r reversed a reordered
  IO.println "PASS actual product certificates, parity and fallback"

end Progred.IdealRevisionProductCheck

unsafe def main : IO Unit := Progred.IdealRevisionProductCheck.gate
