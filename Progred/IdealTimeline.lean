import Progred.IdealSweep
import Progred.ProgressiveRaster

/-! Exact world-swept timeline. Rows contain checked actual world ball
sweeps of arbitrary fixed orientations and mixed radii. No mirror
symmetry, sampled stock, controller trajectory or machine safety claim. -/
namespace Progred.IdealTimeline
open Progred.CAD Progred.CAD.IdealSweep

inductive SequenceTree where
  | leaf (bounds : Bounds) (items : List Prepared)
  | branch (bounds : Bounds) (count : Nat) (left right : SequenceTree)

def SequenceTree.bounds : SequenceTree → Bounds
  | .leaf b _ | .branch b _ _ _ => b

def SequenceTree.count : SequenceTree → Nat
  | .leaf _ items => items.length
  | .branch _ n _ _ => n

def SequenceTree.join (l r : SequenceTree) : SequenceTree :=
  .branch (l.bounds.join r.bounds) (l.count+r.count) l r

-- Exact existing rounded residual bounds, but maintain temporal order.
def build : Nat → List Prepared → Option SequenceTree
  | _, [] => none
  | 0, h :: t => some (.leaf (boundsFor h t) (h::t))
  | fuel+1, h :: t =>
    let all := h::t
    if all.length ≤ 8 then some (.leaf (boundsFor h t) all)
    else
      let k := all.length/2
      match build fuel (all.take k), build fuel (all.drop k) with
      | some l,some r => some (l.join r)
      | _,_ => some (.leaf (boundsFor h t) all)

-- Combine unchanged row trees without re-preparing a single segment.
def joinRows : Nat → List SequenceTree → Option SequenceTree
  | _, [] => none
  | _, [t] => some t
  | 0, h::t => some (t.foldl SequenceTree.join h)
  | fuel+1, h::t =>
    let all := h::t
    let k := all.length/2
    match joinRows fuel (all.take k),joinRows fuel (all.drop k) with
    | some l,some r => some (l.join r)
    | some l,none => some l
    | none,r => r

def SequenceTree.firstNegative (tree : SequenceTree) (p : Point) (offset : Nat) :
    Option Nat :=
  if tree.bounds.lower p ≥ 0 then none else
  match tree with
  | .leaf _ items =>
    -- Never add a recursive offset to Prepared.ordinal: that is
    -- row-local absolute, whereas this index is relative to the leaf.
    ((items.zipIdx).find? fun (s,_) => decide (s.at p < 0)).map (fun (_,i) => offset+i)
  | .branch _ _ l r => l.firstNegative p offset <|> r.firstNegative p (offset+l.count)
termination_by structural tree

/-- Classify only the selected prefix, skipping all later sweeps.
Exact same strictly-negative cut predicate as firstNegative < completed. -/
def SequenceTree.prefixNegative (tree : SequenceTree) (p : Point) (count : Nat) : Bool :=
  if count == 0 || tree.bounds.lower p ≥ 0 then false else
  match tree with
  | .leaf _ items => (items.take count).any (fun s => decide (s.at p < 0))
  | .branch _ _ l r => l.prefixNegative p count || r.prefixNegative p (count-l.count)
termination_by structural tree

structure ScalarEvent where
  completed : Nat
  value : Float
  deriving Inhabited

structure ScalarHistory where
  initial : Float
  events : Array ScalarEvent
  overflow : Bool := false
  deriving Inhabited

structure ScalarState where
  nearest : Float
  shown : Float
  events : Array ScalarEvent
  overflow : Bool := false

def ScalarState.add (ss : ScalarState) (s : Prepared) (p : Point) (base : Float)
    (completed : Nat) : ScalarState :=
  -- Preserve exact original Float.min tie order and Float.max's
  -- equality semantics, including a possible signed-zero transition.
  if ss.overflow then ss else
  let nearest := min ss.nearest (s.at p)
  let shown := max base (-nearest)
  let changed := shown.toBits != ss.shown.toBits
  if changed && ss.events.size ≥ 4096 then {ss with overflow := true}
  else
    let events := if changed then ss.events.push ⟨completed,shown⟩ else ss.events
    ⟨nearest,shown,events,false⟩

def SequenceTree.records (tree : SequenceTree) (p : Point) (base : Float)
    (offset : Nat) (state : ScalarState) : ScalarState :=
  if state.overflow || tree.bounds.lower p > min state.nearest (-base) then state else
  match tree with
  | .leaf _ items => items.zipIdx.foldl (fun q (s,i) => q.add s p base (offset+i+1)) state
  | .branch _ _ a b =>
    b.records p base (offset+a.count) (a.records p base offset state)
termination_by structural tree

/-- Evaluate one selected prefix in the same original order without
building future records. Strict pruning retains first-min signed zero. -/
def SequenceTree.selectedMin (tree : SequenceTree) (p : Point) (base : Float)
    (count : Nat) (nearest : Float) : Float :=
  if count == 0 || tree.bounds.lower p > min nearest (-base) then nearest else
  match tree with
  | .leaf _ items => (items.take count).foldl (fun v sweep => min v (sweep.at p)) nearest
  | .branch _ _ l r =>
    r.selectedMin p base (count-l.count) (l.selectedMin p base count nearest)
termination_by structural tree

def rowKey (row : List BallSweep) : Array UInt64 :=
  row.foldl (fun a s =>
    let p := s.centres.start
    let q := s.centres.stop
    a.push p.x.toBits |>.push p.y.toBits |>.push p.z.toBits
      |>.push q.x.toBits |>.push q.y.toBits |>.push q.z.toBits |>.push s.radius.toBits) #[]

structure IndexedRow where
  key : Array UInt64
  sweeps : List BallSweep
  tree : Option SequenceTree

structure Scene where
  rows : Array IndexedRow
  tree : Option SequenceTree
  count : Nat
  reused : Nat
  deriving Inhabited

def Scene.flat (s : Scene) : List BallSweep := s.rows.toList.flatMap (·.sweeps)

def compile (rows : List (List BallSweep)) (prior : Array IndexedRow := #[]) :
    Except String Scene := do
  let count := rows.foldl (fun n row => n+row.length) 0
  if rows.length > 4096 || count > 100000 then throw "World sweep budget exceeded"
  if !(rows.all fun row => row.all fun s =>
    boundedPoint s.centres.start && boundedPoint s.centres.stop &&
    finite s.radius && decide (0 < s.radius ∧ s.radius ≤ coordinateLimit)) then
    throw "Invalid world sweep"
  let mut kept := #[]
  let mut reused := 0
  for r in rows do
    let key := rowKey r
    if let some old := prior.find? (fun p => p.key == key) then
      kept := kept.push old
      reused := reused+1
    else
      kept := kept.push ⟨key,r,build 32 (r.zipIdx.map fun (s,i) => Prepared.of s i)⟩
  return ⟨kept,joinRows 32 (kept.toList.filterMap (·.tree)),count,reused⟩

def Scene.firstNegative (s : Scene) (p : Point) : Option Nat :=
  s.tree.bind (fun t => t.firstNegative p 0)

def Scene.scalar (s : Scene) (b : Float) (p : Point) : ScalarHistory :=
  let start := max b (-(1/0))
  let state : ScalarState := ⟨1/0,start,#[],false⟩
  let result := s.tree.elim state (fun t => t.records p b 0 state)
  ⟨start,result.events,result.overflow⟩

def Scene.selectedScalar (s : Scene) (b : Float) (p : Point) (k : Nat) : Float :=
  max b (-(s.tree.elim (1/0) (fun t => t.selectedMin p b k (1/0))))

def ScalarHistory.at (h : ScalarHistory) (completed : Nat) : Float :=
  h.events.foldl (fun v e => if e.completed ≤ completed then e.value else v) h.initial

inductive Life where
  | outside | forever | removedAt (completed : Nat)

def Scene.life (scene : Scene) (base : Field) (p : Point) : Except String Life := do
  let b := base.at p
  if !finite b || !boundedPoint p then throw "Unsupported finite point"
  if b > 0 then return .outside
  else return (scene.firstNegative p).elim .forever (fun i => .removedAt (i+1))

structure Interval where
  since : Nat
  endExclusive : Nat
  deriving Inhabited

def Life.classify (life : Life) (k : Nat) (i : Interval) : Bool × Interval :=
  match life with
  | .outside => (false,i)
  | .forever => (true,i)
  | .removedAt e => if k < e then (true,{i with endExclusive := min i.endExclusive e})
      else (false,{i with since := max i.since e})

theorem classify_keeps_anchor (life : Life) (k : Nat) (i : Interval)
    (h : i.since ≤ k ∧ k < i.endExclusive) :
    (life.classify k i).2.since ≤ k ∧ k < (life.classify k i).2.endExclusive := by
  cases life
  · exact h
  · exact h
  · rename_i e
    unfold Life.classify
    by_cases h' : k < e
    · simp [h',Nat.lt_min,h.1,h.2]
    · simp [h',Nat.max_le,Nat.le_of_not_gt h',h.1,h.2]

theorem classify_constant (life : Life) (k j : Nat) (i : Interval)
    (h : (life.classify k i).2.since ≤ j ∧ j < (life.classify k i).2.endExclusive) :
    (life.classify k i).1 = (life.classify j i).1 := by
  cases life
  · rfl
  · rfl
  · rename_i e
    unfold Life.classify at h ⊢
    by_cases h' : k < e
    · simp only [h',ite_true] at h ⊢
      have hj := Nat.lt_of_lt_of_le h.2 (Nat.min_le_right i.endExclusive e)
      simp [hj]
    · simp only [h',ite_false] at h ⊢
      have hj := Nat.not_lt_of_ge (Nat.le_trans (Nat.le_max_right i.since e) h.1)
      simp [hj]

structure Certificate where
  valid : Interval
  hit : Option RayEntry
  deriving Inhabited

def classify (scene : Scene) (base : Field) (sample : Float → Point)
    (k : Nat) (i : Interval) (t : Float) : Except String (Bool × Interval) := do
  let life ← scene.life base (sample t)
  return life.classify k i

-- CAD.traceChecked's exact 33 coarse positions and 10 bisections.
-- Every visited inside/outside decision restricts this time interval.
def anchorRecorded (scene : Scene) (base : Field) (o direction : Point)
    (extent : Float) (k : Nat) : Except String (Certificate × UInt16) := do
  if k > scene.count || !(extent > 0) || !finite extent then throw "Invalid anchor"
  let sample := fun t => o.add (direction.scale t)
  let (initial,first) ← classify scene base sample k ⟨0,scene.count+1⟩ extent
  if initial then return (⟨first,some ⟨sample extent,none⟩⟩,0)
  let mut interval := first
  let mut upper := extent
  for i in [1:33] do
    let lower := extent-(2*extent)*i.toFloat/32
    let (inside,valid) ← classify scene base sample k interval lower
    interval := valid
    if inside then
      let mut lo := lower
      let mut hi := upper
      let mut bits := 0
      -- Before iteration j, bit = 2^j. Doubling does not change
      -- trace sample/branch order or the little-endian decision word.
      let mut bit := 1
      for _ in [:10] do
        let middle := (lo+hi)/2
        let (mid,valid) ← classify scene base sample k interval middle
        interval := valid
        if mid then
          lo := middle
          bits := bits+bit
        else hi := middle
        bit := bit*2
      return (⟨interval,some ⟨sample lo,some (sample hi)⟩⟩,(i*1024+bits).toUInt16)
    upper := lower
  return (⟨interval,none⟩,33792)

def anchor (scene : Scene) (base : Field) (o direction : Point) (extent : Float) (k : Nat) :
    Except String Certificate := (anchorRecorded scene base o direction extent k).map (·.1)

/-- The same fixed-point trace and exact selected-prefix cut predicate,
but no future time interval. Use only for transient fine display rays. -/
def selectedAnchorRecorded (scene : Scene) (base : Field) (o direction : Point)
    (extent : Float) (k : Nat) : Except String (Certificate × UInt16) := do
  if k > scene.count || !(extent > 0) || !finite extent then throw "Invalid selected anchor"
  let sample := fun t => o.add (direction.scale t)
  let inside := fun t => do
    let p := sample t
    let b := base.at p
    if !finite b || !boundedPoint p then throw "Unsupported finite point"
    return b ≤ 0 && !(scene.tree.any (fun q => q.prefixNegative p k))
  let interval : Interval := ⟨k,k+1⟩
  if ← inside extent then return (⟨interval,some ⟨sample extent,none⟩⟩,0)
  let mut upper := extent
  for i in [1:33] do
    let lower := extent-(2*extent)*i.toFloat/32
    if ← inside lower then
      let mut lo := lower
      let mut hi := upper
      let mut bits := 0
      -- Before iteration j, bit = 2^j. Doubling does not change
      -- trace sample/branch order or the little-endian decision word.
      let mut bit := 1
      for _ in [:10] do
        let middle := (lo+hi)/2
        if ← inside middle then
          lo := middle
          bits := bits+bit
        else hi := middle
        bit := bit*2
      return (⟨interval,some ⟨sample lo,some (sample hi)⟩⟩,(i*1024+bits).toUInt16)
    upper := lower
  return (⟨interval,none⟩,33792)

def selectedAnchor (scene : Scene) (base : Field) (o direction : Point) (extent : Float) (k : Nat) :
    Except String Certificate := (selectedAnchorRecorded scene base o direction extent k).map (·.1)

abbrev Lighting := Progred.ProgressiveRaster.Lighting

structure LightingEvent where
  completed : Nat
  value : Lighting

instance : Inhabited LightingEvent := ⟨⟨0,⟨0,0⟩⟩⟩

def direction : Point := ⟨0.577350269,0.577350269,0.577350269⟩

/-- The exact normal/light calculation, factored from the six scalar
streams; material is deliberately absent. -/
def lightFrom (streams : Array ScalarHistory) (k : Nat) (viewDirection : Point := direction) : Lighting :=
  let at_ := fun i => (streams[i]?.map (·.at k)).getD 0
  let n := (Point.mk (at_ 0-at_ 1) (at_ 2-at_ 3) (at_ 4-at_ 5)).normalized
  let light := (Point.mk 0.25 0.55 0.85).normalized
  let diffuse := max 0 (n.dot light)
  let halfVector := (light.add viewDirection).normalized
  let spec := max 0 (n.dot halfVector)
  let glossy := spec*spec*spec*spec*spec*spec*spec*spec
  ⟨0.22+0.70*diffuse,glossy⟩

def sameLighting (a b : Lighting) : Bool :=
  a.intensity.toBits == b.intensity.toBits && a.glossy.toBits == b.glossy.toBits

def compileLights (streams : Array ScalarHistory) (interval : Interval)
    (viewDirection : Point := direction) : Except String (Array LightingEvent) := do
  if streams.any (·.overflow) || streams.size != 6 || streams.foldl (fun n s => n+s.events.size) 0 > 32768 then
    throw "Normal envelope event budget"
  let times := streams.toList.flatMap (fun s => s.events.toList.map (·.completed))
  let times := (times.filter fun k => interval.since < k && k < interval.endExclusive).mergeSort (· ≤ ·)
  let mut last := lightFrom streams interval.since viewDirection
  let mut events : Array LightingEvent := #[⟨interval.since,last⟩]
  let mut previous := interval.since
  for k in times do
    if k == previous then continue
    let l := lightFrom streams k viewDirection
    if !sameLighting last l then
      if events.size ≥ 4096 then throw "Lighting event budget"
      events := events.push ⟨k,l⟩
      last := l
    previous := k
  return events

structure AnchoredRay where
  certificate : Certificate
  normals : Array ScalarHistory
  lights : Array LightingEvent
  deriving Inhabited

def attachNormalRecorded (scene : Scene) (base : Field) (cert : Certificate) (size : Float)
    (viewDirection : Point := direction) : Except String (AnchoredRay × Float) := do
  let some hit := cert.hit | return (⟨cert,#[],#[]⟩,0)
  let p := hit.insidePoint
  let e := size/2000
  let points : Array Point := #[⟨p.x+e,p.y,p.z⟩,⟨p.x-e,p.y,p.z⟩,
    ⟨p.x,p.y+e,p.z⟩,⟨p.x,p.y-e,p.z⟩,⟨p.x,p.y,p.z+e⟩,⟨p.x,p.y,p.z-e⟩]
  let mut streams := #[]
  let mut threshold := -(1/0)
  for p in points do
    let b := base.at p
    if !boundedPoint p || !finite b then throw "Invalid normal probe"
    threshold := max threshold (-b)
    streams := streams.push (scene.scalar b p)
  let lights ← compileLights streams cert.valid viewDirection
  return (⟨cert,streams,lights⟩,threshold)

def attachNormal (scene : Scene) (base : Field) (cert : Certificate) (size : Float)
    (viewDirection : Point := direction) : Except String AnchoredRay :=
  (attachNormalRecorded scene base cert size viewDirection).map (·.1)

/-- For fine display rays whose future interval will not be retained,
reuse the exact anchored hit but evaluate only the six selected scalar
probes. No time-stream allocation, and no changed shading arithmetic. -/
def selectedLightingRecorded (scene : Scene) (base : Field) (cert : Certificate) (size : Float)
    (k : Nat) (viewDirection : Point := direction) : Except String (Option Lighting × Float) := do
  let some hit := cert.hit | return (none,0)
  let p := hit.insidePoint
  let e := size/2000
  let points : Array Point := #[⟨p.x+e,p.y,p.z⟩,⟨p.x-e,p.y,p.z⟩,
    ⟨p.x,p.y+e,p.z⟩,⟨p.x,p.y-e,p.z⟩,⟨p.x,p.y,p.z+e⟩,⟨p.x,p.y,p.z-e⟩]
  let mut streams := #[]
  let mut threshold := -(1/0)
  for p in points do
    let b := base.at p
    if !boundedPoint p || !finite b then throw "Invalid normal probe"
    threshold := max threshold (-b)
    streams := streams.push (⟨scene.selectedScalar b p k,#[],false⟩ : ScalarHistory)
  return (some (lightFrom streams k viewDirection),threshold)

def selectedLighting (scene : Scene) (base : Field) (cert : Certificate) (size : Float)
    (k : Nat) (viewDirection : Point := direction) : Except String (Option Lighting) :=
  (selectedLightingRecorded scene base cert size k viewDirection).map (·.1)

def directLighting (ray : AnchoredRay) (k : Nat) (viewDirection : Point := direction) : Option Lighting :=
  if ray.certificate.hit.isNone then none else some (lightFrom ray.normals k viewDirection)

/-- Compact exact lighting words at temporal changes, no repeated normals
or scalar-field arithmetic on a warm query. -/
def lightingAt (a : Array LightingEvent) (k : Nat) : Option Lighting := Id.run do
  let mut lo := 0
  let mut hi := a.size
  while lo < hi do
    let mid := lo+(hi-lo)/2
    if a[mid]!.completed ≤ k then lo := mid+1 else hi := mid
  return if lo == 0 then none else some a[lo-1]!.value

def lighting (ray : AnchoredRay) (k : Nat) : Option Lighting := lightingAt ray.lights k

def shade (ray : AnchoredRay) (material : String) (k : Nat) : Option Nat :=
  (lighting ray k).map (Progred.ProgressiveRaster.Lighting.shade (materialColor material))

def directShade (ray : AnchoredRay) (material : String) (k : Nat) : Option Nat :=
  (directLighting ray k).map (Progred.ProgressiveRaster.Lighting.shade (materialColor material))

def origin (size : Float) (res i j : Nat) (camera : Progred.OrbitCamera := .home) : Point :=
  let right := camera.right
  let up := camera.up
  let side := size*1.52
  let pixel := side/res.toFloat
  (right.scale (-side/2+(i.toFloat+0.5)*pixel)).add (up.scale (side/2-(j.toFloat+0.5)*pixel))

def available (intervals : Array AnchoredRay) (k : Nat) : Option AnchoredRay :=
  intervals.find? fun r => let q := r.certificate.valid; decide (q.since ≤ k ∧ k < q.endExclusive)

def ensure (scene : Scene) (base : Field) (o : Point) (size : Float)
    (k : Nat) (old : Array AnchoredRay) : Except String (AnchoredRay × Array AnchoredRay) := do
  if let some r := available old k then return (r,old)
  let cert ← anchor scene base o direction (size*0.95) k
  let ray ← attachNormal scene base cert size
  return (ray,old.push ray)

end Progred.IdealTimeline
