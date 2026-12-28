import Progred.IdealTimelineRender
import Progred.OrbitSurface

/-! Exact selected-world scalar locality. A changed chronological sweep
range whose computed distance is strictly above -f cannot change the
old displayed scalar f=max(base,-nearest), forward or reverse. Block
certificates conservatively retain exact corner values; any doubt asks
the ordinary selected model. No all-time lattice, approximate key,
or assumption that the base is a signed-distance function. The Float
bounds use the existing guarded rounded-residual argument, not a
claimed formal IEEE monotonicity proof. -/
namespace Progred.IdealLocality
open Progred CAD CAD.IdealSweep IdealTimeline

def keyOf (r : Prelude.IdealTimelineRequest) (world : SweepRows) (completed : Nat) : OrbitSurface.Key :=
  ⟨.idealVolume (Symbolic.exportExpr r.field.expression) (world.rows.toArray.map IdealTimeline.rowKey)
      completed,r.size.toBits,OrbitSurface.latticeWidth⟩

/-- Integer-order model of the strict addition/removal argument. -/
theorem added_cannot_change (old d : Int) (h : d > -old) :
    max old (-d) = old := by omega

theorem removed_cannot_change (base a b : Int)
    (h : b > -(max base (-min a b))) :
    max base (-min a b) = max base (-a) := by omega

def rangeMatters (tree : SequenceTree) (p : Point) (lo hi : Nat)
    (threshold : Float) : Bool :=
  if hi ≤ lo || tree.count ≤ lo then false
  else if tree.bounds.lower p > threshold then false
  else
    match tree with
    | .leaf _ items =>
      ((items.drop lo).take (hi-lo)).any (fun item => !(item.at p > threshold))
    | .branch _ _ l r => rangeMatters l p lo hi threshold ||
      rangeMatters r p (lo-l.count) (hi-l.count) threshold
termination_by structural tree

/-- Conservative numeric residual lower bound for the entire coordinate
box, formed by using monotone rounded operations at interval endpoints.
Do not expand the original sweep to a guessed spatial epsilon. -/
def lowerAbsRange (pLo pHi startLo startHi motionLo motionHi : Float) : Float :=
  let a := (pLo + (-startHi)) + motionLo
  let b := (pHi + (-startLo)) + motionHi
  if a ≤ b then if a > 0 then a else if b < 0 then -b else 0 else 0

def boxLower (b : Bounds) (lo hi : Point) : Float :=
  let d : Point := ⟨lowerAbsRange lo.x hi.x b.startLo.x b.startHi.x b.motionLo.x b.motionHi.x,
    lowerAbsRange lo.y hi.y b.startLo.y b.startHi.y b.motionLo.y b.motionHi.y,
    lowerAbsRange lo.z hi.z b.startLo.z b.startHi.z b.motionLo.z b.motionHi.z⟩
  Float.sqrt (d.dot d)-b.radius

def rangeBoxMatters (tree : SequenceTree) (pLo pHi : Point) (lo hi : Nat)
    (threshold : Float) : Bool :=
  if hi ≤ lo || tree.count ≤ lo then false
  else if boxLower tree.bounds pLo pHi > threshold then false
  else match tree with
    | .leaf _ items =>
      ((items.drop lo).take (hi-lo)).any (fun item => !(boxLower (Bounds.of item) pLo pHi > threshold))
    | .branch _ _ l r => rangeBoxMatters l pLo pHi lo hi threshold ||
      rangeBoxMatters r pLo pHi (lo-l.count) (hi-l.count) threshold
termination_by structural tree

def index (w x y z : Nat) : Nat := x+w*(y+w*z)

structure Block where
  x0 : Nat
  y0 : Nat
  z0 : Nat
  x1 : Nat
  y1 : Nat
  z1 : Nat
  lo : Point
  hi : Point
  threshold : Float

def Block.cornerCount (b : Block) : Nat := (b.x1-b.x0)*(b.y1-b.y0)*(b.z1-b.z0)

def coords (size : Float) (w : Nat) : FloatArray :=
  (List.range w).foldl (fun a k => a.push (OrbitSurface.coord size w k)) FloatArray.empty

def point (c : FloatArray) (x y z : Nat) : Point := ⟨c[x]!,c[y]!,c[z]!⟩

def thresholdOf (values : FloatArray) (w : Nat) (b : Block) : Float := Id.run do
  let mut answer := -(1/0)
  for z in [b.z0:b.z1] do
    for y in [b.y0:b.y1] do
      for x in [b.x0:b.x1] do
        let v := values[index w x y z]!
        if !finite v then return 1/0
        answer := max answer (-v)
  return answer

def blocks (values : FloatArray) (w : Nat) (c : FloatArray) (stride : Nat) : Array Block := Id.run do
  let mut out := #[]
  for bz in [:(w+stride-1)/stride] do
    let z := bz*stride
    let z1 := min w (z+stride)
    for by_ in [:(w+stride-1)/stride] do
      let y := by_*stride
      let y1 := min w (y+stride)
      for bx in [:(w+stride-1)/stride] do
        let x := bx*stride
        let x1 := min w (x+stride)
        let b : Block := ⟨x,y,z,x1,y1,z1,point c x y z,point c (x1-1) (y1-1) (z1-1),0⟩
        out := out.push {b with threshold := thresholdOf values w b}
  return out

structure Frame where
  private mk ::
  atTime : Nat
  lattice : OrbitSurface.Lattice
  blocks : Array Block

/-- Retain at most the selected model lattice's 4³ block thresholds.
Only validated finite model-space lattices can seed locality. -/
def Frame.ofLattice (lattice : OrbitSurface.Lattice) (size : Float) (completed : Nat) :
    Option Frame := do
  let .idealVolume _ _ k := lattice.owner.source | none
  let w := lattice.width
  guard (k == completed && lattice.owner.sizeBits == size.toBits &&
    OrbitSurface.validSize size && w ≥ 2 && w ≤ 65 && lattice.values.size == w^3)
  return ⟨completed,lattice,IdealLocality.blocks lattice.values w (coords size w) 4⟩

/-- Bounded local dispatch: a distant seek builds the exact selected
lattice once, avoiding a large changed-range certificate. This threshold
is a perf policy, not a condition of correctness. -/
def maxChangedSweeps : Nat := 256

structure Counts where
  blocksTested : Nat := 0
  blocksSkipped : Nat := 0
  tested : Nat := 0
  dirty : Nat := 0
  changed : Nat := 0

/-- Keep the exact old corner whenever its changed chronological range is
strictly irrelevant. Otherwise ask the original selected world model.
An entire spatial block is skipped only if its worst incumbent threshold
is strictly below a conservative bound for every changed sweep. -/
@[noinline] private def refreshCore (r : Prelude.IdealTimelineRequest) (world : SweepRows) (scene : Scene)
    (base : CAD.Field) (target : Nat) (prior : Frame)
    (live : IO Bool) : IO (Option (Frame × Counts)) := do
  let w := prior.lattice.width
  let start := min target prior.atTime
  let stop := max target prior.atTime
  -- For small adjacent changes, build only the actual changed temporal
  -- segment set once. Avoid walking the full timeline at every corner.
  let selectedTree := IdealTimeline.build 32
    (((world.sweeps.drop start).take (stop-start)).zipIdx.map (fun (s,i) => Prepared.of s i))
  let lo := 0
  let hi := stop-start
  let c := coords r.size w
  let mut values := prior.lattice.values
  let mut nextBlocks := #[]
  let mut counts : Counts := {}
  for b in prior.blocks do
    if !(← live) then return none
    counts := {counts with blocksTested := counts.blocksTested+1}
    if finite b.threshold && boundedPoint b.lo && boundedPoint b.hi &&
        !(selectedTree.any (fun t => rangeBoxMatters t b.lo b.hi lo hi b.threshold)) then
      counts := {counts with blocksSkipped := counts.blocksSkipped+1}
      nextBlocks := nextBlocks.push b
      continue
    let mut thisChanged := false
    for z in [b.z0:b.z1] do
      for y in [b.y0:b.y1] do
        for x in [b.x0:b.x1] do
          let i := index w x y z
          let old := values[i]!
          let p := point c x y z
          counts := {counts with tested := counts.tested+1}
          if !finite old || !boundedPoint p || selectedTree.any (fun t => rangeMatters t p lo hi (-old)) then
            let v := scene.selectedScalar (base p.x p.y p.z) p target
            if !finite v then return none
            counts := {counts with dirty := counts.dirty+1}
            if v.toBits != old.toBits then
              counts := {counts with changed := counts.changed+1}
              thisChanged := true
              values := values.set! i v
    let next := if thisChanged then {b with threshold := thresholdOf values w b} else b
    nextBlocks := nextBlocks.push next
  if !(← live) then return none
  let lattice : OrbitSurface.Lattice := ⟨keyOf r world target,w,values,w^3-counts.dirty⟩
  return some (⟨target,lattice,nextBlocks⟩,counts)

/-- Validate the complete structural owner exactly once before calling the
numeric worker. Lean 4.34's optimized generated C could otherwise capture
this expensive equality as the branch-known literal true inside each
corner iteration. The noinline boundary owns no pointer/hash shortcuts. -/
def refresh (r : Prelude.IdealTimelineRequest) (world : SweepRows) (scene : Scene)
    (base : CAD.Field) (target : Nat) (prior : Frame)
    (live : IO Bool) : IO (Option (Frame × Counts)) := do
  let w := prior.lattice.width
  let owner := keyOf r world prior.atTime
  let .idealVolume _ rows _ := owner.source | return none
  if !(← live) || prior.atTime > scene.count || target > scene.count ||
      max prior.atTime target - min prior.atTime target > maxChangedSweeps ||
      prior.lattice.values.size != w^3 || prior.lattice.owner != owner ||
      scene.rows.map (·.key) != rows then return none
  refreshCore r world scene base target prior live



end Progred.IdealLocality
