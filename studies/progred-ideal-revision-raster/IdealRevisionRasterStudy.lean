import Progred.IdealLocality
import Progred.CamExport
import Progred.Outside
import Lean

/-! Standalone source-only gate for compact, exact selected-raster locality.
No production renderer, document, machine, or browser changes. -/
namespace Progred.IdealRevisionRasterStudy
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

structure Owner where
  graph : String
  sizeBits : UInt64
  res : Nat
  angles : OrbitAngles
  deriving DecidableEq

def ownerOf (r : Prelude.IdealTimelineRequest) (angles : OrbitAngles) : Owner :=
  ⟨Symbolic.exportExpr r.field.expression,r.size.toBits,r.resolution,angles⟩

structure Delta where
  removed : Option IdealTimeline.SequenceTree
  inserted : Option IdealTimeline.SequenceTree
  oldCount : Nat
  newCount : Nat
  commonPrefix : Nat
  commonSuffix : Nat

def maxDelta : Nat := 256

-- Actual selected ordered geometry (not full program, row identity, or
-- cursor index). Identical prefix/suffix have equal endpoint/radius bits
-- in the same order. The entire changed middle is conservatively dirty.
-- A change strictly after both selected prefixes costs zero.
@[noinline] def delta (old new : Array BallSweep) : Option Delta := Id.run do
  let limit := min old.size new.size
  let mut p := 0
  for i in [:limit] do
    if !sameSweep old[i]? new[i]? then break
    p := p+1
  let mut s := 0
  for i in [:limit-p] do
    if !sameSweep old[old.size-1-i]? new[new.size-1-i]? then break
    s := s+1
  let a := old.extract p (old.size-s)
  let b := new.extract p (new.size-s)
  if a.size+b.size > maxDelta then return none
  let build := fun (xs : Array BallSweep) =>
    IdealTimeline.build 32 (xs.toList.zipIdx.map (fun (x,i) => Prepared.of x i))
  return some ⟨build a,build b,a.size,b.size,p,s⟩

def Delta.empty (d : Delta) : Bool := d.oldCount == 0 && d.newCount == 0

def pointMatters (d : Delta) (p : Point) (threshold : Float) : Bool :=
  d.removed.any (fun t => IdealLocality.rangeMatters t p 0 t.count threshold) ||
    d.inserted.any (fun t => IdealLocality.rangeMatters t p 0 t.count threshold)

def boxMatters (d : Delta) (lo hi : Point) (threshold : Float) : Bool :=
  d.removed.any (fun t => IdealLocality.rangeBoxMatters t lo hi 0 t.count threshold) ||
    d.inserted.any (fun t => IdealLocality.rangeBoxMatters t lo hi 0 t.count threshold)

-- Exact AABB formed only from replayed actual Float sample coordinates.
-- No reconstructed continuous interval or inferred ray support needed.
def boxOf (points : Array Point) : Option (Point × Point) := do
  let first ← points[0]?
  guard (points.all boundedPoint)
  return points.foldl (fun (lo,hi) p => (pointMin lo p,pointMax hi p)) (first,first)

-- If broad box inconclusive, test actual discrete points. The strict
-- threshold margin intentionally rejects equality, including +/-0.
def allSafe (d : Delta) (points : Array Point) (threshold : Float) : Bool :=
  if !finite threshold then false
  else
    match boxOf points with
    | none => false
    | some (lo,hi) =>
      !boxMatters d lo hi threshold ||
        points.all (fun p => !pointMatters d p threshold)

@[noinline] def reusable (d : Delta) (word : Nat) (threshold : Float)
    (o direction : Point) (size : Float) : Bool :=
  if (decode word).isNone || !finite threshold || !(size > 0) || !finite size then false
  else if d.empty then true
  else
    match replay word o direction (size*0.95) with
    | none => false
    | some ray =>
      -- Every branch must retain the old strictly-negative cut test.
      -- Conservatively ask whether either changed set can be <= 0.
      allSafe d ray.points 0 &&
        match ray.hit with
        | none => true
        | some p =>
          -- If every changed sweep in either set is strictly farther
          -- than -base at all six probes, the displayed old scalar
          -- cannot change. One max threshold is conservative.
          allSafe d (normalPoints p size) threshold

structure Frame where
  owner : Owner
  scene : IdealTimeline.Scene
  selected : Nat
  -- two little-endian bytes per exact ray, not per midpoint
  words : ByteArray
  thresholds : FloatArray
  lights : Array (Option Lighting)

def pushWord (b : ByteArray) (word : Nat) : ByteArray :=
  (b.push ((word % 256).toUInt8)).push ((word / 256).toUInt8)

def wordAt (f : Frame) (i : Nat) : Nat :=
  f.words[2*i]!.toNat+256*f.words[2*i+1]!.toNat

def selectedPrefix (s : IdealTimeline.Scene) (k : Nat) : Array BallSweep :=
  (s.flat.take k).toArray

def revisionPlan (prior : Frame) (owner : Owner) (scene : IdealTimeline.Scene)
    (k : Nat) : Option Delta := do
  guard (prior.owner == owner && prior.selected ≤ prior.scene.count && k ≤ scene.count)
  guard (prior.words.size == 2*owner.res*owner.res &&
    prior.thresholds.size == owner.res*owner.res && prior.lights.size == owner.res*owner.res)
  delta (selectedPrefix prior.scene prior.selected) (selectedPrefix scene k)

structure Counts where
  reused : Nat := 0
  dirty : Nat := 0
  fallback : Nat := 0
  plan : Bool := false
  changed : Nat := 0

-- Pure numerical study of a completed selected raster. No temporal
-- interval transfer, no progress publication and no arbitrary graph input.
-- Product integration must preserve retained draft/partial visited bits and
-- existing generation mutex, not replace those interfaces with this study.
@[noinline] def render (r : Prelude.IdealTimelineRequest) (world : SweepRows)
    (k : Nat) (angles : OrbitAngles) (prior : Option Frame) (reuse : Bool)
    (live : IO Bool) : IO (Option (Frame × Counts)) := do
  if !(← live) then return none
  if !finite r.size || !(r.size > 0) || r.size > coordinateLimit/4 ||
      r.resolution == 0 || r.resolution > 512 then throw (IO.userError "Invalid raster bounds")
  let owner := ownerOf r angles
  let scene ← checked (IdealTimeline.compile world.rows ((prior.map (·.scene.rows)).getD #[]))
  if k > scene.count then throw (IO.userError "Invalid selected prefix")
  let base := (← NativeExactField.prepare r.field).getD r.field.run
  let camera := OrbitCamera.of angles
  -- For experimental parity, prebuild identical reference fallback once
  -- in *both* scratch and reuse cases. Production fallback can remain lazy.
  let vol ← IO.mkRef ((world.prefix k).build)
  let fallback := ProgressiveRaster.Kernel.of ((← vol.get).field r.field.run)
    r.size r.material r.resolution camera
  let plan := if reuse then prior.bind (fun p => revisionPlan p owner scene k) else none
  let mut counts : Counts := {
    plan := plan.isSome
    changed := (plan.map (fun d => d.oldCount+d.newCount)).getD 0 }
  let mut words := ByteArray.empty
  let mut thresholds := FloatArray.empty
  let mut lights : Array (Option Lighting) := #[]
  for i in [:r.resolution*r.resolution] do
    if i%16 == 0 && !(← live) then return none
    let x := i%r.resolution
    let y := i/r.resolution
    let o := IdealTimeline.origin r.size r.resolution x y camera
    let previous : Option Sample := do
      let p ← prior
      let d ← plan
      let word := wordAt p i
      let threshold := p.thresholds[i]!
      guard (reusable d word threshold o camera.direction r.size)
      return ⟨word,threshold,p.lights[i]!⟩
    let mut answer : Sample := ⟨unsupported,0,none⟩
    match previous with
    | some v =>
      counts := {counts with reused := counts.reused+1}
      answer := v
    | none =>
      counts := {counts with dirty := counts.dirty+1}
      match recordSample scene base o camera.direction r.size k with
      | .ok v => answer := v
      | .error _ =>
        counts := {counts with fallback := counts.fallback+1}
        answer := ⟨unsupported,0,fallback.sampleLight x y⟩
    words := pushWord words answer.word
    thresholds := thresholds.push answer.threshold
    lights := lights.push answer.light
  if !(← live) then return none
  return some (⟨owner,scene,k,words,thresholds,lights⟩,counts)

def sameLight (a b : Option Lighting) : Bool :=
  match a,b with
  | none,none => true
  | some x,some y => IdealTimeline.sameLighting x y
  | _,_ => false

def sameFrame (a b : Frame) : Bool :=
  a.owner == b.owner && a.selected == b.selected && a.words == b.words &&
    a.thresholds.size == b.thresholds.size && a.lights.size == b.lights.size &&
      (List.range a.lights.size).all (fun i =>
        a.thresholds[i]!.toBits == b.thresholds[i]!.toBits &&
        sameLight a.lights[i]! b.lights[i]!)

-- Independent full selected world BVH and direct reference trace,
-- finite-difference normals plus shading, no chronological records,
-- descriptors or changed-tree cache. Supports actual rotated views.
@[noinline] def reference (r : Prelude.IdealTimelineRequest) (world : SweepRows)
    (k : Nat) (angles : OrbitAngles) : ByteArray := Id.run do
  let field := (world.prefix k).build.field r.field.run
  let c := OrbitCamera.of angles
  let n := r.resolution
  let side := r.size*1.52
  let pixel := side/n.toFloat
  let light := (CAD.Point.mk 0.25 0.55 0.85).normalized
  let color := CAD.materialColor r.material
  let half := (light.add c.direction).normalized
  let mut out : Array (Option Nat) := #[]
  for j in [:n] do
    for i in [:n] do
      let u := -side/2+(i.toFloat+0.5)*pixel
      let v := side/2-(j.toFloat+0.5)*pixel
      let o := (c.right.scale u).add (c.up.scale v)
      let hit := CAD.trace field o c.direction (r.size*0.95) 32
      out := out.push (hit.map fun p =>
        let normal := CAD.normal field p (r.size/2000)
        let diffuse := max 0 (normal.dot light)
        let spec := max 0 (normal.dot half)
        let glossy := spec*spec*spec*spec*spec*spec*spec*spec
        let intensity := 0.22+0.70*diffuse
        CAD.packColor ((color.scale intensity).add ((CAD.Point.mk 0.24 0.24 0.24).scale glossy)))
  return StockRender.rgba out

def renderTimed (r : Prelude.IdealTimelineRequest) (world : SweepRows)
    (k : Nat) (angles : OrbitAngles) (prior : Option Frame) (reuse : Bool) :
    IO (Frame × Counts × ByteArray × Nat) := do
  let t ← IO.monoNanosNow
  let some (f,c) ← render r world k angles prior reuse (pure true) |
    throw (IO.userError "Unexpected selected render cancellation")
  let bytes ← IO.mkRef (ProgressiveRaster.recolor f.lights r.material)
  let stop ← IO.monoNanosNow
  let packed ← bytes.get
  return (f,c,packed,(stop-t)/1000)

def pixelDiff (a b : ByteArray) : Nat :=
  if a.size != b.size || a.size % 4 != 0 then 0
  else (List.range (a.size/4)).foldl (fun n i =>
    n+(if (List.range 4).any (fun j => a[4*i+j]! != b[4*i+j]!) then 1 else 0)) 0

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

def pair (label : String) (r : Prelude.IdealTimelineRequest) (world : SweepRows)
    (k : Nat) (angles : OrbitAngles) (prior : Frame) (expectAll : Bool := false)
    (scratchFirst : Bool := false) : IO Frame := do
  let (candidate,scratchResult) ← if scratchFirst then do
      let b ← renderTimed r world k angles (some prior) false
      let a ← renderTimed r world k angles (some prior) true
      pure (a,b)
    else do
      let a ← renderTimed r world k angles (some prior) true
      let b ← renderTimed r world k angles (some prior) false
      pure (a,b)
  let (a,counts,bytes,candidateUs) := candidate
  let (b,_,scratch,scratchUs) := scratchResult
  let expected ← IO.mkRef (reference r world k angles)
  check (sameFrame a b && bytes == scratch && bytes == (← expected.get))
    s!"{label}: exact selected pixels / trace words / raw illumination differ"
  let n := r.resolution*r.resolution
  check (a.words.size == 2*n && a.thresholds.size == n && counts.reused+counts.dirty == n)
    "Selected payload dimensions / accounting differ"
  let changed := pixelDiff (ProgressiveRaster.recolor prior.lights r.material) bytes
  if expectAll then
    check (counts.plan && counts.reused == n && changed == 0) s!"{label}: unchanged prefix not all reused"
  IO.println s!"REV {label} res={r.resolution} k={k} total={world.sweeps.length} delta={counts.changed} plan={counts.plan} reused={counts.reused} dirty={counts.dirty} fallback={counts.fallback} changed_pixels={changed} bytes_logic={a.words.size+8*a.thresholds.size} candidate_us={candidateUs} scratch_us={scratchUs}"
  return a

def cancelGate (r : Prelude.IdealTimelineRequest) (world : SweepRows)
    (k : Nat) (angles : OrbitAngles) (prior : Frame) : IO Unit := do
  let checks ← IO.mkRef 0
  let live := do
    checks.modify (·+1)
    return (← checks.get) < 4
  let canceled ← render r world k angles (some prior) true live
  check (canceled.isNone && (← checks.get) ≥ 4) "Obsolete in-progress selected raster escaped"
  -- Old frame is immutable; a fresh new request can safely start from it.
  let _ ← pair "after-cancel" r world k angles prior
  pure ()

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

unsafe def authoredEdit (rt : Run.Runtime) : IO (Prelude.IdealTimelineRequest × Prelude.IdealTimelineRequest) := do
  let src ← IO.FS.readFile "tests/fixtures/asymmetric-ideal.gid"
  -- Actual middle point of first authored world path (-1,-1,1.5), exactly
  -- one occurrence. Change only its z to 1.1 (little endian binary64).
  let anchor := "point_3d_x: {isa: f64, bytes: 0x000000000000f0bf}, point_3d_y: {isa: f64, bytes: 0x000000000000f0bf}, point_3d_z: {isa: f64, bytes: 0x000000000000f83f}"
  let new := "point_3d_x: {isa: f64, bytes: 0x000000000000f0bf}, point_3d_y: {isa: f64, bytes: 0x000000000000f0bf}, point_3d_z: {isa: f64, bytes: 0x9a9999999999f13f}"
  check ((src.splitOn anchor).length == 2) "Authored local point anchor changed"
  let oldDoc ← checked (← GidText.parse src)
  let newDoc ← checked (← GidText.parse (src.replace anchor new))
  let old ← request rt oldDoc
  let revised ← request rt newDoc
  check (ownerOf old .home == ownerOf revised .home) "Authored local edit changed base/size/res"
  return (old,revised)

def encodingGate : IO Unit := do
  check ((decode unsupported).isNone && (decode (encode 33 4)).isNone &&
    (decode (encode 0 4)).isNone && (decode (encode 34 0)).isNone) "Sentinel/invalid encoding accepted"
  for coarse in [1:33] do
    for bits in [:1024] do
      check (decode (encode coarse bits) == some (coarse,bits)) "Descriptor roundtrip failed"
  check (decode (encode 0 0) == some (0,0) && decode (encode 33 0) == some (33,0))
    "Initial-inside or no-hit encoding failed"

-- Mathematical geometry-only negative controls. Existing bounds must
-- fail closed at exact contact (including signed-zero threshold), just
-- inside and nonfinite threshold/point; no machining safety claim.
def negativeGate : IO Unit := do
  let contact : BallSweep := ⟨⟨⟨0,0,0⟩,⟨0,0,0⟩⟩,1⟩
  let t := IdealTimeline.build 32 [Prepared.of contact 0]
  let d : Delta := ⟨t,none,1,0,0,0⟩
  let below := Float.ofBits 0x3fefffffffffffff
  let minusZero := Float.ofBits 0x8000000000000000
  let nan := Float.ofBits 0x7ff8000000000000
  let inf := Float.ofBits 0x7ff0000000000000
  check (!allSafe d #[⟨1,0,0⟩] 0 && !allSafe d #[⟨1,0,0⟩] minusZero &&
    !allSafe d #[⟨below,0,0⟩] 0) "Tangent/near-zero cut guard discarded equality or inside"
  check (allSafe d #[⟨2,0,0⟩] 0) "Strictly distant cut not certified"
  check (!allSafe d #[⟨2,0,0⟩] nan && !allSafe d #[⟨2,0,0⟩] inf &&
    !allSafe d #[⟨nan,0,0⟩] 0) "Nonfinite bound/point accepted"
  check (!reusable d unsupported 0 ⟨0,0,0⟩ ⟨0,0,1⟩ 1)
    "Exceptional descriptor accepted"
  let empty : Delta := ⟨none,none,0,0,0,0⟩
  check (!reusable empty (encode 33 0) nan ⟨0,0,0⟩ ⟨0,0,1⟩ 1 &&
    !reusable empty unsupported 0 ⟨0,0,0⟩ ⟨0,0,1⟩ 1) "Invalid prior retained with unchanged prefix"

unsafe def study : IO Unit := do
  IO.println "GATE encoding-and-negative"
  encodingGate
  negativeGate
  IO.println "GATE authored-cube"
  let rt ← Run.Runtime.load
  let cube ← requestFile rt "examples/fidget-cube-ideal-timeline.gid"
  check (← NativeExactField.prepare cube.field).isSome "Authored cube native exact field not available"
  let world ← checked (IdealTimeline.prepare cube)
  let some editedRows := bendRows world.rows | throw (IO.userError "Actual cube has no adjacent sweep pair")
  let edited ← checked (prepareWorldRows editedRows)
  let n := world.sweeps.length
  check (edited.sweeps.length == n) "Unexpected changed sweep cardinality"
  for res in [160,256] do
    IO.println s!"GATE cube-resolution res={res}"
    let r := {cube with resolution := res}
    let a : OrbitAngles := ⟨192,48⟩
    let (old,_,rgb,us) ← renderTimed r world n a none false
    let expected ← IO.mkRef (reference r world n a)
    check (rgb == (← expected.get)) "Old cube recorder differs from independent full raster"
    IO.println s!"REV baseline-cube res={res} scratch_us={us}"
    -- Alternate actual selected-only scratch/candidate ordering (ABBA).
    -- The production baseline retains the same existing before-edit memo
    -- for each changed edit, rather than benchmarking a repeat seek.
    let (productBefore,_) ← productTimed r world n a {}
    check (productBefore.bytes == rgb) "Product old final raster differs"
    let newer ← pair "cube-local-ab" r edited n a old
    let (prodAB,prodABUs) ← productTimed r edited n a productBefore.memo
    check (prodAB.bytes == ProgressiveRaster.recolor newer.lights r.material)
      "Product changed final raster differs"
    IO.println s!"PROD cube-local-ab res={res} product_us={prodABUs}"
    let (prodBA,prodBAUs) ← productTimed r edited n a productBefore.memo
    let again ← pair "cube-local-ba" r edited n a old false true
    check (prodBA.bytes == ProgressiveRaster.recolor again.lights r.material &&
      sameFrame newer again) "Repeated selected product final differs"
    IO.println s!"PROD cube-local-ba res={res} product_us={prodBAUs}"
    let _ ← pair "cube-local-undo" r world n a newer
    let k := n/2
    let (before,_,_,_) ← renderTimed r world k a none false
    let some row := world.rows.head? | throw (IO.userError "Empty actual cube")
    let appended ← checked (prepareWorldRows (world.rows++[row]))
    let _ ← pair "cube-future-insert" r appended k a before true
    let (future,_,_,_) ← renderTimed r appended k a none false
    let _ ← pair "cube-future-delete" r world k a future true
    let reordered ← checked (prepareWorldRows world.rows.reverse)
    let reorderedScene ← checked (IdealTimeline.compile reordered.rows)
    check ((revisionPlan old old.owner reorderedScene n).isNone) "Distant edit did not reject bounded delta"

  IO.println "GATE authored-asymmetric"
  let (oldRequest,revisedRequest) ← authoredEdit rt
  check (← NativeExactField.prepare oldRequest.field).isSome "Asymmetric native exact field not available"
  let r := {oldRequest with resolution := 96}
  let rr := {revisedRequest with resolution := 96}
  let oldWorld ← checked (IdealTimeline.prepare r)
  let newWorld ← checked (IdealTimeline.prepare rr)
  let k := oldWorld.sweeps.length
  check (newWorld.sweeps.length == k) "Authored point edit altered cardinality"
  let a : OrbitAngles := ⟨-240,-88⟩
  let (old,_,bytes,_) ← renderTimed r oldWorld k a none false
  let expected ← IO.mkRef (reference r oldWorld k a)
  check (bytes == (← expected.get)) "Actual asymmetric baseline differs"
  let changed ← pair "asymmetric-authored-gid-local-point" rr newWorld k a old
  check ((revisionPlan old changed.owner changed.scene k).any (fun d => d.oldCount == 2 && d.newCount == 2))
    "Authored middle point must change exactly two neighboring sweeps"
  let _ ← pair "asymmetric-authored-undo" r oldWorld k a changed
  let some s := oldWorld.sweeps.head? | throw (IO.userError "Missing asymmetric sweep")
  let insertedSweep := {s with radius := s.radius+0.27}
  let insertion ← checked (prepareWorldRows ([insertedSweep]::oldWorld.rows))
  let inserted ← pair "asymmetric-prefix-insert" r insertion (k+1) a old
  let _ ← pair "asymmetric-prefix-delete" r oldWorld k a inserted
  let reversed ← checked (prepareWorldRows oldWorld.rows.reverse)
  let _ ← pair "asymmetric-prefix-reorder" r reversed k a old
  let _ ← pair "asymmetric-temporal-seek" r oldWorld (k-1) a old
  let broken := {old with words := (old.words.set! 0 255).set! 1 255}
  let (clean,c,_,_) ← renderTimed r oldWorld k a (some broken) true
  check (c.dirty ≥ 1 && sameFrame clean old) "Unsupported descriptor incorrectly reused or repaired raster differs"
  let wrong := {r with size := r.size+1}
  check ((revisionPlan old (ownerOf wrong a) old.scene k).isNone) "Wrong size reused"
  check ((revisionPlan old {old.owner with graph := old.owner.graph ++ "changed"} old.scene k).isNone)
    "Wrong base identity reused"
  check ((revisionPlan old (ownerOf r .home) old.scene k).isNone) "Wrong camera reused"
  check ((revisionPlan old (ownerOf {r with resolution := 64} a) old.scene k).isNone)
    "Wrong resolution reused"
  IO.println "GATE supersession"
  cancelGate rr newWorld k a old
  IO.println "PASS compact exact selected-raster revision study"

end Progred.IdealRevisionRasterStudy

unsafe def main : IO Unit := Progred.IdealRevisionRasterStudy.study
