import Progred.Toolpaths
import Std.Data.HashMap

/-! A small, explicit 2½D path algebra for implicit geometry. Every layer
is a geometric sample plane, not a hardware instruction. A sampled field
may miss features thinner than the grid, and the interpolated boundary
is not a certified offset or a tolerance guarantee. The functions are
independently useful: sample a plane, extract contours, choose hatch lines,
combine disconnected paths, choose layers, or visualize ideal deposition. -/

namespace Progred.Additive

open CAD

structure PlaneGrid where
  xMin : Float
  xMax : Float
  yMin : Float
  yMax : Float
  z : Float
  nx : Nat
  ny : Nat
  deriving Inhabited

def PlaneGrid.valid (g : PlaneGrid) : Bool :=
  [g.xMin,g.xMax,g.yMin,g.yMax,g.z,g.xMax-g.xMin,g.yMax-g.yMin].all CAD.finite &&
  0 < g.nx && g.nx ≤ 256 && 0 < g.ny && g.ny ≤ 256 &&
  g.xMin < g.xMax && g.yMin < g.yMax

def PlaneGrid.point (g : PlaneGrid) (i j : Nat) : CAD.Point :=
  ⟨g.xMin+(g.xMax-g.xMin)*(i.toFloat/g.nx.toFloat),
   g.yMin+(g.yMax-g.yMin)*(j.toFloat/g.ny.toFloat),g.z⟩

structure Samples where
  grid : PlaneGrid
  values : Array Float

def Samples.at (s : Samples) (i j : Nat) : Float :=
  s.values[j*(s.grid.nx+1)+i]!

/-- Sample all grid vertices exactly once, with a bounded work budget. -/
def samplePlane (f : CAD.Field) (g : PlaneGrid) : Except String Samples := do
  if !g.valid then throw "Invalid sample plane or grid (maximum 256 intervals per axis)."
  let mut vs := #[]
  for j in [:g.ny+1] do
    for i in [:g.nx+1] do
      let p := g.point i j
      let v := f.at p
      if !CAD.finite v then throw "Nonfinite field value in sample plane."
      vs := vs.push v
  return ⟨g,vs⟩

/-- Canonical lattice identities, not geographic proximity, determine
whether crossings join. A root exactly on a lattice vertex has its own
identity shared by every incident grid edge. -/
inductive CrossingId where
  | vertex (i j : Nat)
  | horizontal (i j : Nat)
  | vertical (i j : Nat)
  deriving Inhabited, Repr, BEq, Hashable

structure Crossing where
  id : CrossingId
  p : CAD.Point
  deriving Inhabited, Repr, BEq

structure Edge where
  a : Crossing
  b : Crossing
  deriving Inhabited, Repr, BEq

private def signInside (v : Float) : Bool := decide (v ≤ 0)

/-- Linear edge root with a scaled ratio so a+b cannot overflow. Only
called for finite samples on opposite sides of the sign convention. -/
def edgeFraction (a b : Float) : Float :=
  if a == 0 then 0 else if b == 0 then 1 else
    let scale := max a.abs b.abs
    let x := a.abs/scale
    let y := b.abs/scale
    x/(x+y)

private def interpolate (a b : CAD.Point) (t : Float) : CAD.Point :=
  ⟨a.x+(b.x-a.x)*t,a.y+(b.y-a.y)*t,a.z⟩

/-- Horizontal/vertical edges always use the same increasing lattice
coordinate order, even when viewed from different incident cells. -/
def crossing (s : Samples) (vertical : Bool) (i j : Nat) : Option Crossing := do
  let i' := if vertical then i else i+1
  let j' := if vertical then j+1 else j
  let a := s.at i j
  let b := s.at i' j'
  if signInside a == signInside b then none else
    let t := edgeFraction a b
    let id := if a == 0 then CrossingId.vertex i j else if b == 0 then CrossingId.vertex i' j'
      else if vertical then CrossingId.vertical i j else CrossingId.horizontal i j
    some ⟨id,interpolate (s.grid.point i j) (s.grid.point i' j') t⟩

private def edge (a b : Crossing) : List Edge :=
  if a.id == b.id || a.p == b.p then [] else [⟨a,b⟩]

/-- The only ambiguous marching-square case is four edge crossings.
The policy states which connection to use. None certifies unsampled topology. -/
inductive ContourPolicy
  | sampleCenter
  | connectInside
  | connectOutside
  deriving Inhabited, Repr, BEq

def ContourPolicy.ofNat : Nat → Except String ContourPolicy
  | 0 => .ok .sampleCenter
  | 1 => .ok .connectInside
  | 2 => .ok .connectOutside
  | _ => .error "Contour policy must be 0 (sample centre), 1 (join inside), or 2 (join outside)."

/-- March one grid cell with an explicit four-crossing policy. The sampled
centre counts zero as inside. Degenerate zero-length segments are omitted. -/
def cellEdgesWith (policy : ContourPolicy) (f : CAD.Field) (s : Samples)
    (i j : Nat) : Except String (List Edge) := do
  let crossings := [crossing s false i j, crossing s true (i+1) j,
    crossing s false i (j+1), crossing s true i j].filterMap id
  match crossings with
  | [] => return []
  | [a,b] => return edge a b
  | [a,b,c,d] =>
    let p := interpolate (s.grid.point i j) (s.grid.point (i+1) (j+1)) 0.5
    let joinInside ← match policy with
      | .sampleCenter => do
        let center := f.at p
        if !CAD.finite center then throw "Nonfinite ambiguous-cell center sample."
        pure (signInside center)
      | .connectInside => pure true
      | .connectOutside => pure false
    if joinInside == signInside (s.at i j) then
      return edge a b ++ edge c d
    else return edge a d ++ edge b c
  | _ => throw "Invalid marching-square crossing parity."

/-- Backward-compatible centre-sampling policy. -/
def cellEdges (f : CAD.Field) (s : Samples) (i j : Nat) : Except String (List Edge) :=
  cellEdgesWith .sampleCenter f s i j

def contourEdgesWith (policy : ContourPolicy) (f : CAD.Field) (s : Samples) :
    Except String (Array Edge) := do
  let mut es := #[]
  for j in [:s.grid.ny] do
    for i in [:s.grid.nx] do
      es := es ++ (← cellEdgesWith policy f s i j).toArray
  return es

def contourEdges (f : CAD.Field) (s : Samples) : Except String (Array Edge) :=
  contourEdgesWith .sampleCenter f s

abbrev Adjacency := Std.HashMap CrossingId (Array Nat)

private def incident (a : Adjacency) (id : CrossingId) : Array Nat :=
  a[id]?.getD #[]

private def adjacency (edges : Array Edge) : Adjacency := Id.run do
  let mut adj : Adjacency := {}
  for i in [:edges.size] do
    let e := edges[i]!
    adj := adj.insert e.a.id ((incident adj e.a.id).push i)
    adj := adj.insert e.b.id ((incident adj e.b.id).push i)
  return adj

structure Contour where
  points : CAD.Row
  closed : Bool
  deriving Inhabited, Repr

structure Contours where
  paths : List Contour
  branches : Nat
  deriving Inhabited, Repr

def Contours.rows (c : Contours) : CAD.Rows := c.paths.map (·.points)

def Contours.closed (c : Contours) : Bool :=
  c.branches == 0 && c.paths.all (·.closed)

/-- Follow the unique continuation at degree-two vertices. Branches and
boundary endpoints terminate a path rather than inventing a join.
Visited edge identity, not just matching coordinates, closes a cycle. -/
private def walk (edges : Array Edge) (adj : Adjacency) (visited : Array Bool)
    (start : Crossing) (first : Nat) : Contour × Array Bool := Id.run do
  let mut used := visited
  let mut points := #[start.p]
  let mut here := start
  let mut current := first
  let mut closed := false
  for _ in [:edges.size] do
    if used[current]! then break
    let e := edges[current]!
    let there := if e.a.id == here.id then e.b else e.a
    used := used.set! current true
    points := points.push there.p
    here := there
    if here.id == start.id && (incident adj start.id).size == 2 then
      closed := true
      break
    let around := incident adj here.id
    if around.size != 2 then break
    let some next := around.toList.find? (fun n => !used[n]!) | break
    current := next
  return (⟨points.toList,closed⟩,used)

/-- Extract open/branching paths first, then disconnected closed cycles.
Output is deterministic in lattice enumeration order. No segments
between separate contour rows are added. -/
def stitch (edges : Array Edge) : Contours := Id.run do
  let adj := adjacency edges
  let branches := adj.toList.foldl (fun n (_,es) => n + if es.size > 2 then 1 else 0) 0
  let mut used := Array.replicate edges.size false
  let mut paths := #[]
  for i in [:edges.size] do
    let e := edges[i]!
    for start in [e.a,e.b] do
      if !used[i]! && (incident adj start.id).size != 2 then
        let (path,next) := walk edges adj used start i
        used := next
        paths := paths.push path
  for i in [:edges.size] do
    if !used[i]! then
      let (path,next) := walk edges adj used edges[i]!.a i
      used := next
      paths := paths.push path
  return ⟨paths.toList,branches⟩

structure Slice where
  grid : PlaneGrid
  contours : Contours
  touchesBoundary : Bool
  deriving Inhabited

/-- Extract contours from a plane whose field samples are already present.
The caller must supply the same field for the optional centre samples. -/
private def sliceSamples (policy : ContourPolicy) (f : CAD.Field) (samples : Samples) :
    Except String Slice := do
  let g := samples.grid
  let edges ← contourEdgesWith policy f samples
  -- If a sampled boundary vertex is inside, the sampling rectangle
  -- does not establish a closed region, even when no contours were seen.
  let touches := (List.range (g.nx+1)).any (fun i =>
    signInside (samples.at i 0) || signInside (samples.at i g.ny)) ||
    (List.range (g.ny+1)).any (fun j =>
      signInside (samples.at 0 j) || signInside (samples.at g.nx j))
  return ⟨g,stitch edges,touches⟩

/-- Extract an explicit planar contour sample of any implicit field. -/
def sliceWith (policy : ContourPolicy) (f : CAD.Field) (g : PlaneGrid) :
    Except String Slice := do
  sliceSamples policy f (← samplePlane f g)

def slice (f : CAD.Field) (g : PlaneGrid) : Except String Slice :=
  sliceWith .sampleCenter f g

abbrev SliceResult := Except String Slice

def invalidSlice (message : String) : SliceResult := .error message

def squareSlice (f : CAD.Field) (halfExtent z : Float) (intervals : Nat) : SliceResult :=
  slice f ⟨-halfExtent,halfExtent,-halfExtent,halfExtent,z,intervals,intervals⟩

/-- Graph-facing numeric policy selection. An invalid selector does not
silently choose another sampling policy. Existing squareSlice stays exact. -/
def squareSliceWith (f : CAD.Field) (halfExtent z : Float) (intervals policy : Nat) :
    SliceResult := do
  sliceWith (← ContourPolicy.ofNat policy) f
    ⟨-halfExtent,halfExtent,-halfExtent,halfExtent,z,intervals,intervals⟩

def contours (s : SliceResult) : CAD.PathAnswer := do
  let s ← s
  CAD.checkedRows s.contours.rows

/-- A sampled contour set retains its explicit field isovalue. These are
levels of the supplied scalar field, not necessarily distances in mm. -/
structure LevelSlice where
  level : Float
  sample : Slice
  deriving Inhabited

abbrev LevelSlicesResult := Except String (List LevelSlice)

def invalidLevels (message : String) : LevelSlicesResult := .error message

/-- Shift only observed vertex samples; optional ambiguous-cell centre
values are sampled from the same shifted field. This is exactly the
ordinary interpolation/stitching pipeline, not a new offset algorithm. -/
private def sliceAtLevel (policy : ContourPolicy) (f : CAD.Field)
    (base : Samples) (level : Float) : SliceResult := do
  let vs := base.values.map (· - level)
  if !vs.all CAD.finite then throw "Nonfinite shifted field sample."
  let shifted : CAD.Field := fun x y z => f x y z - level
  sliceSamples policy shifted ⟨base.grid,vs⟩

private def levelsFromSamples (policy : ContourPolicy) (f : CAD.Field)
    (base : Samples) : Nat → Nat → List Float → LevelSlicesResult
  | _,_,[] => .ok []
  | rows,points,level::rest =>
    match sliceAtLevel policy f base level with
    | .error e => .error e
    | .ok sample =>
      let nextRows := rows + sample.contours.paths.length
      let nextPoints := sample.contours.paths.foldl (fun n c => n+c.points.length) points
      if nextRows > 10000 || nextPoints > 100000 then
        .error "Contour level sequence exceeded the review budget."
      else
        match levelsFromSamples policy f base nextRows nextPoints rest with
        | .error e => .error e
        | .ok tail => .ok (⟨level,sample⟩::tail)

private theorem levelsFromSamples_order (policy : ContourPolicy) (f : CAD.Field)
    (base : Samples) (rows points : Nat) (levels : List Float) (answer : List LevelSlice)
    (h : levelsFromSamples policy f base rows points levels = .ok answer) :
    answer.map (·.level) = levels := by
  induction levels generalizing rows points answer with
  | nil =>
    simp [levelsFromSamples] at h
    subst answer
    rfl
  | cons level rest ih =>
    simp only [levelsFromSamples] at h
    split at h
    · contradiction
    · split at h
      · contradiction
      · split at h
        · contradiction
        · rename_i tail hr
          have hh := Except.ok.inj h
          rw [← hh]
          simp [ih _ _ tail hr]

/-- Ordered, bounded field-isovalue sampling. Sample the model lattice once
for all chosen levels. Empty levels yield an empty sequence for a valid
plane. Bound cumulative contour rows/points after each level, not after
constructing the entire collection. No sorting, deduplication, or inferred
physical offsets. -/
def sampleLevels (policy : ContourPolicy) (f : CAD.Field) (g : PlaneGrid)
    (levels : List Float) : LevelSlicesResult :=
  if levels.length > 16 || !levels.all CAD.finite then
    .error "At most 16 finite contour levels required."
  else
    match samplePlane f g with
    | .error e => .error e
    | .ok base => levelsFromSamples policy f base 0 0 levels

/-- Successful sampling retains the exact authored label order and
multiplicity, including a valid empty sequence. -/
theorem sampleLevels_order (policy : ContourPolicy) (f : CAD.Field) (g : PlaneGrid)
    (levels : List Float) (answer : List LevelSlice)
    (h : sampleLevels policy f g levels = .ok answer) :
    answer.map (·.level) = levels := by
  unfold sampleLevels at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · exact levelsFromSamples_order _ _ _ _ _ _ _ h

def squareSliceLevels (f : CAD.Field) (halfExtent z : Float) (intervals policy : Nat)
    (levels : List Float) : LevelSlicesResult := do
  sampleLevels (← ContourPolicy.ofNat policy) f
    ⟨-halfExtent,halfExtent,-halfExtent,halfExtent,z,intervals,intervals⟩ levels

/-- Select one authored level for another strategy such as hatch. Index
errors are explicit, not a fallback to the first or last slice. -/
def levelSliceAt (levels : LevelSlicesResult) (index : Nat) : SliceResult := do
  let some slice := (← levels)[index]?
    | throw "Contour level index is out of range."
  return slice.sample

structure Hatch where
  spacing : Float
  angle : Float
  phase : Float
  deriving Inhabited

def Hatch.valid (h : Hatch) : Bool :=
  [h.spacing,h.angle,h.phase].all CAD.finite && 0 < h.spacing

private def along (angle : Float) (p : CAD.Point) : Float := p.x*angle.cos+p.y*angle.sin
private def across (angle : Float) (p : CAD.Point) : Float := -p.x*angle.sin+p.y*angle.cos
private def fromHatch (angle z u v : Float) : CAD.Point :=
  ⟨u*angle.cos-v*angle.sin,u*angle.sin+v*angle.cos,z⟩

/-- Intersect a contour segment with one hatch line. Use half-open
intervals in the across coordinate to avoid double-counting vertices.
Segments parallel to the hatch line contribute no crossing. -/
private def crossingAt (angle offset : Float) (s : CAD.Segment) : Option Float := do
  let a := across angle s.start
  let b := across angle s.stop
  if (a ≤ offset && offset < b) || (b ≤ offset && offset < a) then
    let t := (offset-a)/(b-a)
    some (along angle s.start+(along angle s.stop-along angle s.start)*t)
  else none

private def pairedIntervals : List Float → Except String (List (Float × Float))
  | [] => .ok []
  | a::b::rest => ((a,b)::·) <$> pairedIntervals rest
  | [_] => .error "Odd scanline crossing count; contour is not a closed sampled region."

/-- Even-odd scanline hatch on extracted contours. Multiple islands and
holes work without requiring contour winding. Open/branching contour
samples are not silently filled. Phase is the across-coordinate of
line zero; lines are separated by the explicit spacing. -/
def hatch (s : Slice) (h : Hatch) : CAD.PathAnswer := do
  if !h.valid then throw "Invalid hatch spacing, angle or phase."
  if s.touchesBoundary || !s.contours.closed then
    throw "Cannot hatch an open, clipped, or branching sampled contour."
  let ps := s.contours.rows.flatten
  if ps.isEmpty then return []
  let segments := (CAD.pathSegments s.contours.rows).toArray
  let coords := ps.map (across h.angle)
  let minV := coords.foldl min (1/0)
  let maxV := coords.foldl max (-1/0)
  let i0 := Float.ceil ((minV-h.phase)/h.spacing)
  let i1 := Float.floor ((maxV-h.phase)/h.spacing)
  let countF := max 0 (i1-i0+1)
  if ![i0,i1,countF].all CAD.finite || i0.abs > 4503599627370496 ||
      i1.abs > 4503599627370496 || countF > 10000 ||
      countF*segments.size.toFloat > 5000000 then
    throw "Hatch sampling budget exceeded."
  let mut result := #[]
  for i in [:countF.toUInt64.toNat] do
    let v := h.phase+(i0+i.toFloat)*h.spacing
    let crossings := segments.toList.filterMap (crossingAt h.angle v)
    let sorted := crossings.mergeSort (fun a b => decide (a ≤ b))
    let intervals ← pairedIntervals sorted
    for (lo,hi) in intervals do
      if hi > lo then
        let a := fromHatch h.angle s.grid.z lo v
        let b := fromHatch h.angle s.grid.z hi v
        if result.size ≥ 50000 then throw "Too many disconnected hatch intervals."
        result := result.push (if i % 2 == 0 then [a,b] else [b,a])
  CAD.checkedRows result.toList

def infill (s : SliceResult) (spacing angle phase : Float) : CAD.PathAnswer := do
  hatch (← s) ⟨spacing,angle,phase⟩

/-- Composition is list composition of independent disconnected rows,
not line joining. Reuse with authored contour, hatch, or other paths. -/
def appendPaths (a b : CAD.PathAnswer) : CAD.PathAnswer := do
  CAD.checkedRows ((← a) ++ (← b))

/-- Combine independently evaluated strategy results (for example, a map
over layer indices) without flattening row boundaries. -/
def collectPaths (groups : List CAD.PathAnswer) : CAD.PathAnswer := do
  let mut rows : Array CAD.Row := #[]
  let mut points := 0
  for answer in groups do
    let part ← answer
    points := part.foldl (fun n r => n+r.length) points
    if rows.size + part.length > 10000 || points > 100000 then
      throw "Layer path collection exceeded the review/preview budget."
    rows := rows ++ part.toArray
  CAD.checkedRows rows.toList

/-- Preserve the exact level order and disconnected contour rows. -/
def levelContours (levels : LevelSlicesResult) : CAD.PathAnswer := do
  collectPaths ((← levels).map fun s => contours (.ok s.sample))

/-- The review queue is authored order, not a sorted set or a machine
schedule. Repeated indices are allowed for inspection. Validate the entire
queue before any geometry is sampled, and bound the preview to 16 planes. -/
def validateLayerOrder (total : Nat) (order : List Nat) : Except String (List Nat) :=
  if total == 0 then .error "Invalid layer sequence."
  else if order.length > 16 then .error "Review queue limited to 16 entries."
  else if !order.all (fun i => i < total) then .error "Review queue contains an out-of-range layer."
  else .ok order

/-- A successful validation preserves every authored index, its order,
and multiplicity; it rejects all over-budget or out-of-range indices. -/
theorem validateLayerOrder_exact (total : Nat) (order accepted : List Nat)
    (h : validateLayerOrder total order = .ok accepted) :
    accepted = order ∧ order.length ≤ 16 ∧ ∀ i ∈ order, i < total := by
  unfold validateLayerOrder at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  · rename_i hlen hi
    have ha : order = accepted := Except.ok.inj h
    exact ⟨ha.symm, by omega, by simpa using hi⟩

/-- Evaluate ordered independent layer strategies with a cumulative
review budget, stopping immediately at invalid or excessive geometry.
This never invents connector segments between rows. -/
def orderedLayerPaths (total : Nat) (order : List Nat)
    (strategy : Nat → CAD.PathAnswer) : CAD.PathAnswer := do
  let accepted ← validateLayerOrder total order
  let mut rows : Array CAD.Row := #[]
  let mut points := 0
  for index in accepted do
    let part ← strategy index
    points := part.foldl (fun n r => n+r.length) points
    if rows.size + part.length > 10000 || points > 100000 then
      throw "Layer path collection exceeded the review/preview budget."
    rows := rows ++ part.toArray
  CAD.checkedRows rows.toList

structure LayerSlab where
  lower : Float
  upper : Float
  sampleZ : Float
  deriving Inhabited, Repr

abbrev LayerScheduleResult := Except String (List LayerSlab)

/-- An explicit adjacent pair of authored boundaries. Reject even a
positive-height slab if its floating midpoint cannot be distinguished
from either endpoint. This keeps every selected sample strictly interior. -/
def slabBetween (lo hi : Float) : Except String LayerSlab :=
  let z := lo+(hi-lo)/2
  if ![lo,hi,hi-lo].all CAD.finite || !(lo < hi) then
    .error "Layer boundaries must be finite and strictly increasing."
  else if !CAD.finite z || !(lo < z && z < hi) then
    .error "No distinct finite midpoint at this floating precision."
  else .ok ⟨lo,hi,z⟩

theorem slabBetween_exact (lo hi : Float) (slab : LayerSlab)
    (h : slabBetween lo hi = .ok slab) :
    (slab.lower,slab.upper) = (lo,hi) := by
  unfold slabBetween at h
  split at h
  · contradiction
  dsimp only at h
  split at h
  · contradiction
  · have h' := Except.ok.inj h
    rw [← h']

private def slabsFromPairs : List (Float × Float) → LayerScheduleResult
  | [] => .ok []
  | (lo,hi)::rest =>
    match slabBetween lo hi with
    | .error e => .error e
    | .ok slab =>
      match slabsFromPairs rest with
      | .error e => .error e
      | .ok tail => .ok (slab::tail)

/-- An authored variable-height sequence has one slab for every adjacent
boundary pair. No sorting, duplicate removal or uniform-pitch fallback. -/
def layerSlabsFromBoundaries (cuts : List Float) : LayerScheduleResult :=
  if cuts.length < 2 || cuts.length > 513 then
    .error "Between two and 513 layer boundaries required."
  else slabsFromPairs (cuts.zip cuts.tail)

private theorem slabsFromPairs_exact (pairs : List (Float × Float)) (slabs : List LayerSlab)
    (h : slabsFromPairs pairs = .ok slabs) :
    slabs.map (fun s => (s.lower,s.upper)) = pairs := by
  induction pairs generalizing slabs with
  | nil =>
    simp [slabsFromPairs] at h
    subst slabs
    rfl
  | cons pair rest ih =>
    obtain ⟨lo,hi⟩ := pair
    simp only [slabsFromPairs] at h
    split at h
    · contradiction
    · rename_i slab hm
      split at h
      · contradiction
      · rename_i tail hr
        have hh := Except.ok.inj h
        rw [← hh]
        simp [slabBetween_exact lo hi slab hm, ih tail hr]

/-- The complete adjacent endpoint sequence is unchanged from the input.
This law rejects implementations that silently sort, clamp or reverse it. -/
theorem layerSlabsFromBoundaries_exact (cuts : List Float) (slabs : List LayerSlab)
    (h : layerSlabsFromBoundaries cuts = .ok slabs) :
    slabs.map (fun s => (s.lower,s.upper)) = cuts.zip cuts.tail := by
  unfold layerSlabsFromBoundaries at h
  split at h
  · contradiction
  · exact slabsFromPairs_exact _ _ h

def scheduleCount (schedule : LayerScheduleResult) : Nat :=
  match schedule with | .ok slabs => slabs.length | .error _ => 0

/-- Combine an authored layer schedule with the multiple-level sampling
primitive. Preserve original schedule/policy errors and selected index. -/
def sampleScheduledLevels (f : CAD.Field) (halfExtent : Float) (intervals policy : Nat)
    (schedule : LayerScheduleResult) (index : Nat) (levels : List Float) : LevelSlicesResult := do
  let some slab := (← schedule)[index]?
    | throw "Sample layer index is out of range."
  squareSliceLevels f halfExtent slab.sampleZ intervals policy levels

/-- Independent, explicit per-layer strategy parameters. The author can
construct a different immutable value for each index. No material, nozzle
or machine parameters are inferred. -/
structure LayerStrategy where
  levels : List Float
  hatchIndex : Nat
  hatch : Hatch
  intervals : Nat
  policy : ContourPolicy

abbrev LayerStrategyResult := Except String LayerStrategy

/-- Validate before sampling. The original complete value is returned
unchanged on success: no sorting, default substitution or angle rounding. -/
def LayerStrategy.validate (s : LayerStrategy) : LayerStrategyResult :=
  if s.levels.isEmpty || s.levels.length > 16 || !s.levels.all CAD.finite then
    .error "Layer strategy needs 1..16 finite field levels."
  else if s.hatchIndex ≥ s.levels.length then
    .error "Layer strategy hatch contour index is out of range."
  else if !s.hatch.valid then
    .error "Layer strategy hatch spacing, angle or phase is invalid."
  else if s.intervals == 0 || s.intervals > 256 then
    .error "Layer strategy grid intervals must be 1..256."
  else .ok s

theorem LayerStrategy.validate_exact (s accepted : LayerStrategy)
    (h : s.validate = .ok accepted) : accepted = s := by
  unfold validate at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  · exact (Except.ok.inj h).symm

/-- Ordinary graph constructor. Each authored strategy input retains its
own meaning and exact value, including the unrounded Float parameters. -/
def makeLayerStrategy (levels : List Float) (index : Nat) (spacing angle phase : Float)
    (intervals policy : Nat) : LayerStrategyResult :=
  match ContourPolicy.ofNat policy with
  | .error e => .error e
  | .ok p => (⟨levels,index,⟨spacing,angle,phase⟩,intervals,p⟩ : LayerStrategy).validate

theorem makeLayerStrategy_exact (levels : List Float) (index : Nat)
    (spacing angle phase : Float) (intervals policy : Nat) (s : LayerStrategy)
    (h : makeLayerStrategy levels index spacing angle phase intervals policy = .ok s) :
    s.levels = levels ∧ s.hatchIndex = index ∧ s.hatch.spacing = spacing ∧
      s.hatch.angle = angle ∧ s.hatch.phase = phase ∧ s.intervals = intervals := by
  unfold makeLayerStrategy at h
  split at h
  · contradiction
  · have exact := LayerStrategy.validate_exact _ _ h
    rw [exact]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A successful graph constructor retains the explicitly chosen
contour ambiguity policy as well as every numeric input. -/
theorem makeLayerStrategy_policy (levels : List Float) (index : Nat)
    (spacing angle phase : Float) (intervals policy : Nat) (s : LayerStrategy)
    (h : makeLayerStrategy levels index spacing angle phase intervals policy = .ok s) :
    ContourPolicy.ofNat policy = .ok s.policy := by
  cases hp : ContourPolicy.ofNat policy with
  | error e => simp [makeLayerStrategy,hp] at h
  | ok p =>
    simp only [makeLayerStrategy,hp] at h
    have exact := LayerStrategy.validate_exact _ _ h
    rw [exact]

/-- A sampled observation owns the exact strategy and selected slab.
Hatch failure is kept explicitly alongside sampled contours so an open,
clipped or branching region can still be inspected without inventing paths. -/
structure LayerObservation where
  strategy : LayerStrategy
  slab : LayerSlab
  levels : List LevelSlice
  hatchPaths : CAD.PathAnswer

abbrev LayerObservationResult := Except String LayerObservation

def invalidLayerObservation (message : String) : LayerObservationResult := .error message

/-- Compose one authored parameter value with a selected boundary slab.
Both the actual sample and the chosen hatch are computed once within
this observation. A direct caller's invalid strategy/slab also fails. -/
def observeLayer (f : CAD.Field) (halfExtent : Float) (schedule : LayerScheduleResult)
    (index : Nat) (strategy : LayerStrategyResult) : LayerObservationResult := do
  let s ← (← strategy).validate
  let some slab := (← schedule)[index]?
    | throw "Sample layer index is out of range."
  if ![slab.lower,slab.upper,slab.sampleZ].all CAD.finite ||
      !(slab.lower < slab.sampleZ && slab.sampleZ < slab.upper) then
    throw "Invalid selected layer slab."
  let levels ← sampleLevels s.policy f
    ⟨-halfExtent,halfExtent,-halfExtent,halfExtent,slab.sampleZ,s.intervals,s.intervals⟩ s.levels
  let chosen ← levelSliceAt (.ok levels) s.hatchIndex
  return ⟨s,slab,levels,hatch chosen s.hatch⟩

/-- The contour rows of an observation are useful independently of its
hatch. A failed hatch does not erase observed contours. -/
def observedContourPaths (observation : LayerObservationResult) : CAD.PathAnswer := do
  let layer ← observation
  levelContours (.ok layer.levels)

/-- The chosen independent hatch rows, without any implicit contour
insertion or joining. -/
def observedHatchPaths (observation : LayerObservationResult) : CAD.PathAnswer := do
  let layer ← observation
  layer.hatchPaths

/-- Ordered field-level contours followed by separately chosen hatch.
The checked path boundary forbids invented joins or partial success. -/
def observedLayerPaths (observation : LayerObservationResult) : CAD.PathAnswer :=
  appendPaths (observedContourPaths observation) (observedHatchPaths observation)

/-- The combined convenience function is exactly ordered composition of
the independently available component path values. -/
theorem observedLayerPaths_components (observation : LayerObservationResult) :
    observedLayerPaths observation =
      appendPaths (observedContourPaths observation) (observedHatchPaths observation) := rfl

/-- An explicit planar drawing boundary. Preserve at most eight ordered
path groups and their independent rows; check combined finite/budget
constraints and refuse mixed planes or off-window points rather than
silently clipping supplied path values. This is not an overlap test. -/
def checkedPlanarGroups (halfExtent : Float)
    (answers : List CAD.PathAnswer) : Except String (List CAD.Rows) := do
  if !CAD.finite halfExtent || !(halfExtent > 0) ||
      !CAD.finite (124/halfExtent) || !(124/halfExtent > 0) then
    throw "Invalid planar group preview extent."
  if answers.isEmpty || answers.length > 8 then
    throw "Planar preview needs 1..8 ordered path groups."
  let rows ← collectPaths answers
  if let some p := rows.findSome? List.head? then
    if !rows.all (fun row => row.all (fun q => q.z == p.z)) then
      throw "Path groups must share one sample plane."
  if !rows.all (fun row => row.all (fun q => q.x.abs ≤ halfExtent && q.y.abs ≤ halfExtent)) then
    throw "A path is outside the planar preview extent."
  answers.mapM id

/-- A selected sample height for ordinary graph arithmetic. Invalid
schedule/index/slab has no numerical sample: downstream checked
geometric constructors refuse the nonfinite result. -/
def scheduledCenter (schedule : LayerScheduleResult) (index : Nat) : Float :=
  match schedule with
  | .error _ => 0/0
  | .ok slabs =>
    match slabs[index]? with
    | none => 0/0
    | some slab =>
      if [slab.lower,slab.upper,slab.sampleZ].all CAD.finite &&
          slab.lower < slab.sampleZ && slab.sampleZ < slab.upper then slab.sampleZ
      else 0/0

/-- An authored half-open index band, independent of nominal geometry.
No adjustment is applied outside it. The document decides whether
the range is valid for its current explicit schedule. -/
def bandAdjustment (start stop index : Nat) (value : Float) : Float :=
  if start ≤ index ∧ index < stop then value else 0

theorem bandAdjustment_outside (start stop index : Nat) (value : Float)
    (h : index < start ∨ stop ≤ index) :
    bandAdjustment start stop index value = 0 := by
  unfold bandAdjustment
  split
  · omega
  · rfl

theorem bandAdjustment_inside (start stop index : Nat) (value : Float)
    (lo : start ≤ index) (hi : index < stop) :
    bandAdjustment start stop index value = value := by
  simp [bandAdjustment,lo,hi]

/-- Closed regular polygon in a sample plane, with explicit side count.
The tangent form uses the requested radius as the chord-minimum radius
(in exact circular geometry), not the vertex radius. This avoids
confusing ordinary inscribed chord sagitta with requested clearance.
Floating-point coordinates and sampled ideal envelopes are still
numerical approximations, not a manufactured fit guarantee. -/
private def regularCirclePaths (radius z : Float) (sides : Nat) (tangent : Bool) : CAD.PathAnswer := do
  if ![radius,z].all CAD.finite || !(radius > 0) || sides < 8 || sides > 512 then
    throw "Circle needs positive finite radius, finite z and 8..512 sides."
  let pi : Float := 3.141592653589793
  let vertexRadius := if tangent then radius/(Float.cos (pi/sides.toFloat)) else radius
  let points := (List.range sides).map fun i =>
    let angle := 2*pi*i.toFloat/sides.toFloat
    (⟨vertexRadius*Float.cos angle,vertexRadius*Float.sin angle,z⟩ : CAD.Point)
  let some first := points.head? | throw "No circular path points."
  CAD.checkedRows [points ++ [first]]

def circlePaths (radius z : Float) (sides : Nat) : CAD.PathAnswer :=
  regularCirclePaths radius z sides false

def tangentCirclePaths (minimumRadius z : Float) (sides : Nat) : CAD.PathAnswer :=
  regularCirclePaths minimumRadius z sides true

/-- Conservative radial separation of two actual regular centreline
polygons: the enclosing inner polygon's furthest vertex lies inside
the inscribed outer polygon's nearest chord. This is a numerical
centreline nesting check, not envelope non-overlap or physical fit. -/
def nestedCircularCenterlines (innerMinimum outerVertex : Float) (sides : Nat) : Bool :=
  if ![innerMinimum,outerVertex].all CAD.finite ||
      !(innerMinimum > 0) || !(outerVertex > 0) || sides < 8 || sides > 512 then false
  else
    let c := Float.cos (3.141592653589793/sides.toFloat)
    let outerChord := outerVertex*c
    let innerVertex := innerMinimum/c
    CAD.finite innerVertex && CAD.finite outerChord && innerVertex < outerChord

/-- Return actual straight segments whose ideal round projected envelope
intersects the interior of the protected circle. This is a numerical
planar geometry predicate for a stipulated radius, not a clearance or
physical extrusion guarantee. Tangency is not counted as interior
intersection; stationary visits are included. No bridging rows. -/
def circleEnvelopeIntersections (targetRadius envelope : Float) (paths : CAD.PathAnswer) :
    Except String (List CAD.Segment) := do
  let limit := targetRadius+envelope
  let limitSquared := limit*limit
  if ![targetRadius,envelope,limit,limitSquared].all CAD.finite ||
      !(targetRadius > 0) || !(envelope > 0) || !(limitSquared > 0) then
    throw "Invalid protected circle or ideal envelope radius."
  let rows ← CAD.checkedRows (← paths)
  let some first := rows.findSome? List.head? | return []
  if !rows.all (fun row => row.all (fun p => p.z == first.z)) then
    throw "Circle review requires one sample plane."
  let center : CAD.Point := ⟨0,0,first.z⟩
  let mut overlaps := #[]
  for segment in CAD.pathSegments rows do
    let d := center.segmentDistanceSquared segment.start segment.stop
    if !CAD.finite d then throw "Nonfinite circle distance."
    if d < limitSquared then overlaps := overlaps.push segment
  return overlaps.toList

def circleEnvelopeIntrusions (targetRadius envelope : Float) (paths : CAD.PathAnswer) :
    Except String Nat := List.length <$> circleEnvelopeIntersections targetRadius envelope paths

/-- Build a bounded list of layer slabs. The final slab clips to top and
samples its own midpoint. These are geometric sample levels, not
instructions about layer/nozzle settings. -/
def layerSlabs (bottom top pitch : Float) : Except String (List LayerSlab) := do
  if ![bottom,top,pitch,top-bottom].all CAD.finite || !(top > bottom) || !(pitch > 0) then
    throw "Invalid layer bounds or pitch."
  let n := Float.ceil ((top-bottom)/pitch)
  if !CAD.finite n || n > 512 || !(n > 0) then throw "Layer budget exceeded."
  let mut slabs := #[]
  for i in [:n.toUInt64.toNat] do
    let lo := bottom+i.toFloat*pitch
    let hi := min top (bottom+(i+1).toFloat*pitch)
    if !(hi > lo) then throw "Layer slab collapsed at this floating precision."
    slabs := slabs.push ⟨lo,hi,lo+(hi-lo)/2⟩
  return slabs.toList

/-- Convenience scalar projections for a graph strategy indexed by layer.
Invalid bounds yield a zero count; an invalid index yields a nonfinite
height, rejected by squareSlice rather than sampling a plausible wrong Z. -/
def layerCount (bottom top pitch : Float) : Nat :=
  match layerSlabs bottom top pitch with | .ok slabs => slabs.length | .error _ => 0

def layerCenter (bottom top pitch : Float) (index : Nat) : Float :=
  match layerSlabs bottom top pitch with
  | .ok slabs => (slabs[index]?).map (·.sampleZ) |>.getD (0/0)
  | .error _ => 0/0

/-- An ideal spherical deposition envelope along centreline paths. This
is deliberately not a bead-flow/adhesion/overhang or printability model. -/
def depositedCapsules (paths : CAD.Rows) (radius : Float) : Except String (List CAD.BallSweep) := do
  if !CAD.finite radius || !(radius > 0) then throw "Invalid ideal-deposit radius."
  let rows ← CAD.checkedRows paths
  return (CAD.pathSegments rows).map (fun s => ⟨s,radius⟩)

def depositField (paths : CAD.Rows) (radius : Float) : Except String CAD.Field :=
  CAD.sweptVolume <$> depositedCapsules paths radius

/-- Upper envelope of one ideal swept-ball deposit. Mirror in Z and
reuse the analytic lower envelope already checked by the CAM kernel. -/
def depositUpper (s : CAD.BallSweep) (x y : Float) : Option Float :=
  let mirror := fun (p : CAD.Point) => {p with z := -p.z}
  let reflected : CAD.BallSweep :=
    ⟨⟨mirror s.centres.start,mirror s.centres.stop⟩,s.radius⟩
  (reflected.lower x y).map (fun z => -z)

/-- Reference all-sweeps maximum at one column. -/
def depositHeightAt (sweeps : List CAD.BallSweep) (x y : Float) : Option Float :=
  sweeps.foldl (fun best s =>
    match best, depositUpper s x y with
    | none,v => v
    | v,none => v
    | some a,some b => some (max a b)) none

/-- A sampled top-height projection of the actual ideal union of deposited
capsules. A conservative expanded rectangle accelerates each segment.
It represents only the uppermost height, not voids/adhesion/thermal
behavior; the full depositField is available independently. -/
def depositHeightGrid (paths : CAD.Rows) (halfExtent radius : Float) (n : Nat) :
    Except String (Array (Option Float)) := do
  if ![halfExtent,radius].all CAD.finite || !(halfExtent > 0) || !(radius > 0) ||
      radius > halfExtent || n == 0 || n > 128 then
    throw "Invalid ideal deposit preview bounds."
  let sweeps ← depositedCapsules paths radius
  let step := 2*halfExtent/n.toFloat
  if !CAD.finite step || !(step > 0) then throw "Invalid deposit sampling precision."
  let coord := fun i : Nat => -halfExtent+(i.toFloat+0.5)*step
  let index := fun x : Float =>
    (max 0 (min (n-1).toFloat ((x+halfExtent)/step))).toUInt64.toNat
  let mut out : Array (Option Float) := Array.replicate (n*n) none
  let mut work := 0
  for s in sweeps do
    let a := s.centres.start
    let b := s.centres.stop
    if a.x.abs > halfExtent+radius || a.y.abs > halfExtent+radius ||
        b.x.abs > halfExtent+radius || b.y.abs > halfExtent+radius then
      throw "A path is outside the ideal deposit preview window."
    let imin := index (min a.x b.x-radius-step)
    let imax := index (max a.x b.x+radius+step)
    let jmin := index (min a.y b.y-radius-step)
    let jmax := index (max a.y b.y+radius+step)
    work := work + (imax-imin+1)*(jmax-jmin+1)
    if work > 10000000 then throw "Ideal deposit preview exceeded sampling budget."
    for j in [jmin:jmax+1] do
      for i in [imin:imax+1] do
        if let some upper := depositUpper s (coord i) (coord j) then
          let k := j*n+i
          let best := match out[k]! with | none => upper | some h => max h upper
          out := out.set! k (some best)
  return out

end Progred.Additive
