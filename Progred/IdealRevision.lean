import Progred.IdealTimeline

/-! Selected-ray revision certificates. The lower bounds use the same
rounded-residual conservative argument as spatial locality. This is not
a formal IEEE proof or a continuous implicit field guarantee. -/
namespace Progred.IdealRevision
open Progred CAD CAD.IdealSweep IdealTimeline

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


def samePoint (a b : Point) : Bool :=
  a.x.toBits == b.x.toBits && a.y.toBits == b.y.toBits && a.z.toBits == b.z.toBits

def sameSweep (a b : Option BallSweep) : Bool :=
  match a,b with
  | some x,some y =>
    samePoint x.centres.start y.centres.start &&
      samePoint x.centres.stop y.centres.stop && x.radius.toBits == y.radius.toBits
  | _,_ => false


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
  d.removed.any (fun t => rangeMatters t p 0 t.count threshold) ||
    d.inserted.any (fun t => rangeMatters t p 0 t.count threshold)

def boxMatters (d : Delta) (lo hi : Point) (threshold : Float) : Bool :=
  d.removed.any (fun t => rangeBoxMatters t lo hi 0 t.count threshold) ||
    d.inserted.any (fun t => rangeBoxMatters t lo hi 0 t.count threshold)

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



def selectedPrefix (s : IdealTimeline.Scene) (k : Nat) : Array BallSweep :=
  (s.flat.take k).toArray

/-- Equal-count revision: unchanged ordered prefix and suffix have
the same timing indices. The whole changed middle must be irrelevant
at every actual probe before any old interval can survive. -/
def alignedDelta (old next : IdealTimeline.Scene) : Option Delta := do
  guard (old.count == next.count)
  let d ← delta (selectedPrefix old old.count) (selectedPrefix next next.count)
  guard (d.oldCount == d.newCount)
  return d

/-- Same-scene time change: only the prefix difference matters. Walk
actual row ranges and materialize at most maxDelta changed sweeps, not
the entire selected sequence. -/
def temporalDelta (scene : IdealTimeline.Scene) (oldK newK : Nat) : Option Delta := Id.run do
  let lo := min oldK newK
  let hi := max oldK newK
  if hi > scene.count || hi-lo > maxDelta then return none
  let mut offset := 0
  let mut changed : Array BallSweep := #[]
  for row in scene.rows do
    let end_ := offset+row.sweeps.length
    if end_ > lo && offset < hi then
      changed := changed ++ ((row.sweeps.drop (lo-offset)).take ((min hi end_) - (max lo offset))).toArray
    offset := end_
    if offset ≥ hi then break
  if changed.size != hi-lo then return none
  let t := build 32 (changed.toList.zipIdx.map (fun (x,i) => Prepared.of x i))
  return some (if oldK ≤ newK then ⟨none,t,0,changed.size,lo,0⟩
    else ⟨t,none,changed.size,0,lo,0⟩)

structure Packed where
  words : ByteArray
  thresholds : FloatArray

def Packed.empty (n : Nat) : Packed := Id.run do
  let mut thresholds := FloatArray.empty
  for _ in [:n] do thresholds := thresholds.push 0
  return ⟨⟨Array.replicate (2*n) 255⟩,thresholds⟩

def Packed.valid (p : Packed) (n : Nat) : Bool :=
  p.words.size == 2*n && p.thresholds.size == n

def Packed.wordAt (p : Packed) (i : Nat) : Nat :=
  p.words[2*i]!.toNat+256*p.words[2*i+1]!.toNat

/-- Equality only; this is not a certificate validation. The renderer
must establish current geometric owner and previous visited mask before
using it to skip an already identical write. Float equality would erase
the sign of zero, so compare the two binary64 words instead. -/
def Packed.sameBitsAt (p : Packed) (i word : Nat) (threshold : Float) : Bool :=
  p.wordAt i == word && p.thresholds[i]!.toBits == threshold.toBits

def Packed.set (p : Packed) (i word : Nat) (threshold : Float) : Packed :=
  ⟨(p.words.set! (2*i) (word%256).toUInt8).set! (2*i+1) (word/256).toUInt8,
    p.thresholds.set! i threshold⟩

end Progred.IdealRevision
