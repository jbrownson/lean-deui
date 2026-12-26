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

/-- March one grid cell. With four crossing edges the centre's observed
sign chooses the two connections. Exactly-zero centres count inside.
This is a stated sampling policy, not a claim about an unsampled saddle.
Degenerate zero-length segments are omitted. -/
def cellEdges (f : CAD.Field) (s : Samples) (i j : Nat) : Except String (List Edge) := do
  let crossings := [crossing s false i j, crossing s true (i+1) j,
    crossing s false i (j+1), crossing s true i j].filterMap id
  match crossings with
  | [] => return []
  | [a,b] => return edge a b
  | [a,b,c,d] =>
    let p := interpolate (s.grid.point i j) (s.grid.point (i+1) (j+1)) 0.5
    let center := f.at p
    if !CAD.finite center then throw "Nonfinite ambiguous-cell center sample."
    if signInside center == signInside (s.at i j) then
      return edge a b ++ edge c d
    else return edge a d ++ edge b c
  | _ => throw "Invalid marching-square crossing parity."

def contourEdges (f : CAD.Field) (s : Samples) : Except String (Array Edge) := do
  let mut es := #[]
  for j in [:s.grid.ny] do
    for i in [:s.grid.nx] do
      es := es ++ (← cellEdges f s i j).toArray
  return es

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

/-- Extract an explicit planar contour sample of any implicit field. -/
def slice (f : CAD.Field) (g : PlaneGrid) : Except String Slice := do
  let samples ← samplePlane f g
  let edges ← contourEdges f samples
  -- If a sampled boundary vertex is inside, the sampling rectangle
  -- does not establish a closed region, even when no contours were seen.
  let touches := (List.range (g.nx+1)).any (fun i =>
    signInside (samples.at i 0) || signInside (samples.at i g.ny)) ||
    (List.range (g.ny+1)).any (fun j =>
      signInside (samples.at 0 j) || signInside (samples.at g.nx j))
  return ⟨g,stitch edges,touches⟩

abbrev SliceResult := Except String Slice

def invalidSlice (message : String) : SliceResult := .error message

def squareSlice (f : CAD.Field) (halfExtent z : Float) (intervals : Nat) : SliceResult :=
  slice f ⟨-halfExtent,halfExtent,-halfExtent,halfExtent,z,intervals,intervals⟩

def contours (s : SliceResult) : CAD.PathAnswer := do
  let s ← s
  CAD.checkedRows s.contours.rows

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

structure LayerSlab where
  lower : Float
  upper : Float
  sampleZ : Float
  deriving Inhabited, Repr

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
