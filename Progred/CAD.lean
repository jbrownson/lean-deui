import Init

/-! Functional implicit geometry and sampled three-axis machining.
Coordinates and all manufacturing dimensions are millimetres. A field's
sign, not its magnitude, defines the solid; no signed-distance assumption
is made. The sampled renderer and CAM planner are approximations. -/

namespace Progred.CAD

abbrev Field := Float → Float → Float → Float

structure Point where
  x : Float
  y : Float
  z : Float
  deriving Repr, Inhabited, BEq

def Point.add (a b : Point) : Point := ⟨a.x+b.x, a.y+b.y, a.z+b.z⟩
def Point.scale (a : Point) (s : Float) : Point := ⟨a.x*s, a.y*s, a.z*s⟩
def Point.dot (a b : Point) : Float := a.x*b.x+a.y*b.y+a.z*b.z
def Point.normalized (a : Point) : Point :=
  let length := Float.sqrt (a.dot a)
  if length > 0 then a.scale (1/length) else ⟨0,0,1⟩

def Field.at (f : Field) (p : Point) : Float := f p.x p.y p.z

def inside (f : Field) (p : Point) : Bool := decide (f.at p ≤ 0)

def union (f g : Field) : Field := fun x y z => min (f x y z) (g x y z)
def intersection (f g : Field) : Field := fun x y z => max (f x y z) (g x y z)
def difference (f g : Field) : Field := fun x y z => max (f x y z) (-(g x y z))
def translate (f : Field) (dx dy dz : Float) : Field :=
  fun x y z => f (x-dx) (y-dy) (z-dz)
def sphere (radius : Float) : Field := fun x y z => Float.sqrt (x*x+y*y+z*z) - radius
def cuboid (width height depth : Float) : Field := fun x y z =>
  max (Float.abs x - width/2) (max (Float.abs y - height/2) (Float.abs z - depth/2))

/-- Translation changes only the sampling coordinates. -/
theorem translate_at (f : Field) (dx dy dz x y z : Float) :
    translate f dx dy dz x y z = f (x-dx) (y-dy) (z-dz) := rfl

/-- An exact sign-level Boolean solid, independent of the floating field
representation and useful for checking membership contracts. -/
abbrev Solid := Point → Bool
def meet (f g : Solid) : Solid := fun p => f p && g p
def join (f g : Solid) : Solid := fun p => f p || g p
def cut (f g : Solid) : Solid := fun p => f p && !g p

/-- The intersection has precisely the points belonging to both solids. -/
theorem meet_inside (f g : Solid) (p : Point) :
    meet f g p = true ↔ f p = true ∧ g p = true := by
  simp [meet]

/-- A subtraction cannot introduce a point outside its original solid. -/
theorem cut_subset (f g : Solid) (p : Point) (h : cut f g p = true) :
    f p = true := by
  simp [cut] at h
  exact h.1

/-- A subtraction excludes every point of the subtracting solid. -/
theorem cut_disjoint (f g : Solid) (p : Point) (h : cut f g p = true) :
    g p = false := by
  simp [cut] at h
  exact h.2

/-- The six right-handed, indexed cutter setups. Coordinates are always
reported in the *local* setup; the work coordinate system must be chosen
and fixtured for that setup. -/
inductive Face where
  | top | bottom | right | left | front | back
  deriving Repr, Inhabited, BEq, DecidableEq

def Face.ofNat? : Nat → Option Face
  | 0 => some .top | 1 => some .bottom | 2 => some .right
  | 3 => some .left | 4 => some .front | 5 => some .back | _ => none

def Face.name : Face → String
  | .top => "+Z" | .bottom => "-Z" | .right => "+X"
  | .left => "-X" | .front => "+Y" | .back => "-Y"

def Face.point : Face → Point → Point
  | .top, p => p
  | .bottom, p => ⟨p.x, -p.y, -p.z⟩
  | .right, p => ⟨p.z, p.y, -p.x⟩
  | .left, p => ⟨-p.z, p.y, p.x⟩
  | .front, p => ⟨p.x, p.z, -p.y⟩
  | .back, p => ⟨p.x, -p.z, p.y⟩

def Face.field (face : Face) (f : Field) : Field :=
  fun x y z => f.at (face.point ⟨x,y,z⟩)

/-- All setups sample the same world solid rather than six independent CAD
surfaces. -/
theorem face_field_at (face : Face) (f : Field) (p : Point) :
    (face.field f).at p = f.at (face.point p) := by cases p; rfl

/-- Is the scalar finite? Nonfinite samples are errors for manufacturing;
visualization may choose to omit such a ray. -/
def finite (v : Float) : Bool := !v.isNaN && !v.isInf

/-- A sampled crossing bracket. When the ray starts inside its sampling
window there is no observed outside end; that clipped hit is useful for
drawing but is not a usable machining height. -/
structure RayEntry where
  insidePoint : Point
  outsidePoint : Option Point

/-- Find the first sampled entry of the solid along a ray, then refine the
outside/inside bracket. Fixed sampling is intentional: arbitrary implicit
fields are not necessarily distance functions. Thin unsampled components
may be missed. The ray direction points toward the viewer. Reject a
nonfinite sample instead of silently classifying it as empty material. -/
def traceChecked (f : Field) (origin direction : Point) (extent : Float)
    (steps : Nat := 72) : Except String (Option RayEntry) := do
  if steps == 0 || !(extent > 0) || !finite extent then throw "Invalid ray"
  let sample := fun t => origin.add (direction.scale t)
  let sampleInside := fun t =>
    let v := f.at (sample t)
    if finite v then .ok (decide (v ≤ 0)) else .error "Nonfinite implicit field sample"
  let mut upper := extent
  if ← sampleInside upper then return some ⟨sample upper, none⟩
  for i in [1:steps+1] do
    let lower := extent - (2*extent) * i.toFloat / steps.toFloat
    if ← sampleInside lower then
      let mut lo := lower
      let mut hi := upper
      for _ in [:10] do
        let middle := (lo+hi)/2
        if ← sampleInside middle then lo := middle else hi := middle
      return some ⟨sample lo, some (sample hi)⟩
    upper := lower
  return none

/-- Permissive display ray: leave an invalid pixel blank. CAM uses the
checked sampler, and reports errors instead. -/
def trace (f : Field) (origin direction : Point) (extent : Float)
    (steps : Nat := 72) : Option Point :=
  ((traceChecked f origin direction extent steps).toOption.join).map (·.insidePoint)

def normal (f : Field) (p : Point) (e : Float) : Point :=
  (Point.mk
    (f (p.x+e) p.y p.z - f (p.x-e) p.y p.z)
    (f p.x (p.y+e) p.z - f p.x (p.y-e) p.z)
    (f p.x p.y (p.z+e) - f p.x p.y (p.z-e))).normalized

def surfaceHeight (f : Field) (extent x y : Float) (steps : Nat := 96) : Option Float :=
  (trace f ⟨x,y,0⟩ ⟨0,0,1⟩ extent steps).map (·.z)

/-- A material's display color; cutting settings are independent explicit
inputs. These are illustrative colors, not a physically based BRDF. -/
def materialColor (material : String) : Point :=
  match material with
  | "Brass" | "Brass C360" => ⟨0.88,0.68,0.32⟩
  | "Copper" => ⟨0.89,0.49,0.34⟩
  | "Steel" | "Stainless 304" => ⟨0.57,0.65,0.73⟩
  | "Delrin" | "Acetal" => ⟨0.77,0.79,0.83⟩
  | _ => ⟨0.73,0.80,0.87⟩

def packColor (p : Point) : Nat :=
  let channel := fun x => (max 0 (min 255 (x*255))).toUInt64.toNat
  channel p.x * 65536 + channel p.y * 256 + channel p.z

/-- A bounded, orthographic three-quarter view of any implicit field.
Cast rays with fixed sampling, then shade finite-difference normals.
No sphere tracing or assumption of true signed distance. -/
def render (f : Field) (size : Float) (material : String) (resolution : Nat)
    : Array (Option Nat) := Id.run do
  if !finite size || !(size > 0) || resolution == 0 || resolution > 512 then
    return #[]
  let direction : Point := ⟨0.577350269,0.577350269,0.577350269⟩
  let right : Point := ⟨0.707106781,-0.707106781,0⟩
  let up : Point := ⟨-0.40824829,-0.40824829,0.81649658⟩
  let light : Point := (Point.mk 0.25 0.55 0.85).normalized
  let base := materialColor material
  let side := size*1.52
  let pixel := side/resolution.toFloat
  let mut output := #[]
  for j in [:resolution] do
    for i in [:resolution] do
      let u := -side/2+(i.toFloat+0.5)*pixel
      let v := side/2-(j.toFloat+0.5)*pixel
      let origin := (right.scale u).add (up.scale v)
      let hit := trace f origin direction (size*0.95) 32
      let color := hit.map fun p =>
        let n := normal f p (size/2000)
        let diffuse := max 0 (n.dot light)
        let halfVector := (light.add direction).normalized
        let spec := max 0 (n.dot halfVector)
        let glossy := spec*spec*spec*spec*spec*spec*spec*spec
        let intensity := 0.22 + 0.70*diffuse
        packColor ((base.scale intensity).add (Point.mk 0.24 0.24 0.24 |>.scale glossy))
      output := output.push color
  return output

structure Setup where
  stockSize : Float
  radius : Float
  stepover : Float
  stepdown : Float
  floor : Float
  allowance : Float
  clearance : Float
  deriving Repr, Inhabited

def Setup.valid (s : Setup) : Bool :=
  [s.stockSize,s.radius,s.stepover,s.stepdown,s.floor,s.allowance,s.clearance].all finite &&
  decide (0 < s.stockSize ∧ s.stockSize ≤ 500 ∧ 0 < s.radius ∧
    s.radius ≤ s.stockSize/2 ∧ 0 < s.stepover ∧ s.stepover ≤ 2*s.radius ∧
    0 < s.stepdown ∧ s.stepdown ≤ s.stockSize ∧
    -s.stockSize/2 ≤ s.floor ∧ s.floor < s.stockSize/2 ∧
    0 ≤ s.allowance ∧ 0 < s.clearance)

structure HeightGrid where
  extent : Float
  intervals : Nat
  spacing : Float
  heights : Array (Option Float)
  deriving Inhabited

def HeightGrid.coordinate (g : HeightGrid) (i : Nat) : Float :=
  -g.extent + g.spacing*i.toFloat

def HeightGrid.get (g : HeightGrid) (i j : Nat) : Option Float :=
  if i ≤ g.intervals && j ≤ g.intervals then
    (g.heights[j*(g.intervals+1)+i]?).join
  else none

/-- Sample the upper visible surface on the stock lattice plus a cutter
margin; the cutter-neighbourhood can therefore extend past the stock. -/
def sampleGridWith (ray : Float → Float → Float → Except String (Option RayEntry))
    (s : Setup) : Except String HeightGrid := do
  if !s.valid then throw "Invalid stock, cutter, step, floor or clearance."
  let extent := s.stockSize/2+s.radius
  let requested := min (s.stepover/2) (s.radius/4)
  let n := (Float.ceil (2*extent/requested)).toUInt64.toNat
  if n == 0 || n > 160 then
    throw "Sampling budget exceeded; choose larger tool/stepover or smaller stock."
  let spacing := 2*extent/n.toFloat
  let mut heights := #[]
  let halfStock := s.stockSize/2
  for j in [:n+1] do
    for i in [:n+1] do
      let x := -extent+spacing*i.toFloat
      let y := -extent+spacing*j.toFloat
      let hit ← ray extent x y
      let height ← match hit with
        | none => pure none
        | some h => do
          if h.insidePoint.z > halfStock+0.000001 || x.abs > halfStock+0.000001 ||
              y.abs > halfStock+0.000001 then
            throw "A sampled point of the target is outside the declared stock."
          let some upper := h.outsidePoint | throw "A sampled ray starts inside the target."
          -- Use the observed outside (higher) bracket end, not the inside
          -- end used by visual pixels, when constructing cutter heights.
          -- Sampling still may miss thin features between rays/samples.
          pure (some upper.z)
      heights := heights.push height
  if !heights.any Option.isSome then throw "No target surface found in the declared stock."
  return ⟨extent,n,spacing,heights⟩

/-- Original reference route: same arithmetic, samples, and bracket checks. -/
def sampleGrid (f : Field) (s : Setup) : Except String HeightGrid :=
  sampleGridWith (fun extent x y => traceChecked f ⟨x,y,0⟩ ⟨0,0,1⟩ extent 96) s

/-- The spherical cap relative to the tip. At a sample horizontally d from
the cutter centre, the tool's bottom lies this far above its tip. -/
def ballCap (radius distanceSquared : Float) : Float :=
  radius - Float.sqrt (max 0 (radius*radius-distanceSquared))

/-- Required tool-tip height at each retained grid sample inside the tool's
footprint; this is a sampled envelope, not the scalar-field value as an
offset. The floor is an independent bound on machining depth. -/
def tipHeight (g : HeightGrid) (s : Setup) (i j : Nat) : Float := Id.run do
  let span := (Float.ceil (s.radius/g.spacing)).toUInt64.toNat
  let mut highest := s.floor
  for y in [j-span:min g.intervals (j+span)+1] do
    for x in [i-span:min g.intervals (i+span)+1] do
      let dx := g.coordinate x - g.coordinate i
      let dy := g.coordinate y - g.coordinate j
      let d2 := dx*dx+dy*dy
      if d2 ≤ s.radius*s.radius then
        if let some h := g.get x y then
          highest := max highest (h+s.allowance-ballCap s.radius d2)
  return highest

abbrev Row := List Point
abbrev PathAnswer := Except String (List Row)

structure Plan where
  safeZ : Float
  stockTop : Float
  rows : List Row
  levels : Nat
  spacing : Float
  deriving Inhabited

/-- Each raster row is a list of tool-tip targets; reverse alternate rows
and keep the grid's actual row spacing no larger than requested. -/
def planFromGrid (grid : Except String HeightGrid) (s : Setup) : Except String Plan := do
  let g ← grid
  let levels := (Float.ceil ((s.stockSize/2-s.floor)/s.stepdown)).toUInt64.toNat
  if levels > 64 then throw "Too many depth levels (maximum 64)."
  let stride := max 1 (s.stepover/g.spacing).toUInt64.toNat
  let first := (Float.floor (s.radius/g.spacing)).toUInt64.toNat
  let last := g.intervals-first
  let mut rows : Array Row := #[]
  let mut backwards := false
  for j in (List.range (last-first+1)).map (·+first) |>.filter (fun j => (j-first)%stride == 0 || j == last) do
    let mut row : Array Point := #[]
    for i in [first:last+1] do
      row := row.push ⟨g.coordinate i,g.coordinate j,tipHeight g s i j⟩
    rows := rows.push (if backwards then row.toList.reverse else row.toList)
    backwards := !backwards
  let clearanceZ := s.stockSize/2+s.clearance
  if !finite clearanceZ || !(clearanceZ > s.stockSize/2) then
    throw "The commanded clearance must be finite and above stock."
  let resultRows := rows.toList
  if !resultRows.all (fun row => row.all (fun p => finite p.z && p.z ≤ clearanceZ)) then
    throw "A sampled cutter target is nonfinite or above the commanded clearance."
  return ⟨clearanceZ,s.stockSize/2,resultRows,levels,g.spacing*stride.toFloat⟩

def plan (f : Field) (s : Setup) (face : Face) : Except String Plan :=
  planFromGrid (sampleGrid (face.field f) s) s

/-- The typed movement vocabulary makes independent Z retraction and XY
traversal explicit. Only feed motions contain three coordinates. -/
inductive Move where
  | rapidZ (z : Float)
  | rapidXY (x y : Float)
  | plunge (z : Float)
  | cut (point : Point)
  deriving Repr, Inhabited, BEq

def rowMoves (safeZ limit : Float) : Row → List Move
  | [] => []
  | p :: ps =>
    let raised := fun p : Point => {p with z := max limit p.z}
    [.rapidZ safeZ, .rapidXY p.x p.y, .plunge (raised p).z] ++
    ps.map (fun p => .cut (raised p)) ++ [.rapidZ safeZ]

/-- Every nonempty row begins with the commanded vertical clearance move,
before horizontal rapid travel. This structural ordering law certifies no
machine-space clearance, and the initial machine position is unknown. -/
theorem row_starts_retracted (safeZ limit : Float) (p : Point) (ps : Row) :
    (rowMoves safeZ limit (p::ps)).take 2 =
      [.rapidZ safeZ, .rapidXY p.x p.y] := rfl

/-- Every nonempty row ends with the configured vertical clearance command.
The ordering law says nothing about obstacles at that height. -/
theorem row_ends_retracted (safeZ limit : Float) (p : Point) (ps : Row) :
    (rowMoves safeZ limit (p::ps)).getLast? = some (.rapidZ safeZ) := by
  simp only [rowMoves, List.cons_append, List.nil_append, List.getLast?_cons, List.getLast?_append]
  rfl

/-- A row consists of three approach instructions, one feed per subsequent
point, and exactly one final retract. -/
theorem row_length (safeZ limit : Float) (p : Point) (ps : Row) :
    (rowMoves safeZ limit (p::ps)).length = ps.length+4 := by
  simp [rowMoves]

/-- Layered stock removal followed by the same finish trace. Each depth
layer is constrained by the sampled target and the independent floor. -/
def Plan.moves (p : Plan) (s : Setup) : List Move :=
  (List.range p.levels).flatMap fun i =>
    let limit := max s.floor (p.stockTop - (i+1).toFloat*s.stepdown)
    p.rows.flatMap (rowMoves p.safeZ limit)

/-- A parametric surface and its normal are ordinary functions. This is
the same contact geometry used by both directional knurl passes. -/
abbrev Surface := Float → Float → Point

structure UV where
  u : Float
  v : Float
  deriving Repr, Inhabited

/-- The two endpoint parameters of an interior diagonal of the unit square.
The two degenerate corner-only diagonals are excluded by the caller. -/
def diagonal (sum : Float) (reflected : Bool) : UV × UV :=
  let lo := max 0 (sum-1)
  let hi := min 1 sum
  let point := fun u => ⟨u, if reflected then 1-(sum-u) else sum-u⟩
  (point lo, point hi)

/-- A finite path generator. A density of n produces 2n−1 interior passes
per direction. The second family crosses the first; each line is independent.
The sample count refers to UV spacing, not certified world-space tolerance. -/
def diagonalUVs (density samples : Nat) : List (List UV) :=
  if density == 0 || samples == 0 then [] else
  [false,true].flatMap fun reflected =>
    (List.range (density*2-1)).map fun i =>
      let (a,b) := diagonal ((i+1).toFloat/density.toFloat) reflected
      (List.range (samples+1)).map fun j =>
        let t := j.toFloat/samples.toFloat
        ⟨a.u+(b.u-a.u)*t, a.v+(b.v-a.v)*t⟩

/-- Both families have exactly the requested number of interior diagonals. -/
theorem diagonal_count (n samples : Nat) (hn : n ≠ 0) (hs : samples ≠ 0) :
    (diagonalUVs n samples).length = 2*(2*n-1) := by
  simp [diagonalUVs, hn, hs]
  omega

/-- Ball-radius compensation is an ordinary transformation of the contact
point. The tool axis is the local setup's +Z; a separate workholding step
maps this local setup to a machine. Engagement offsets the tool into the
surface to cut a groove, not merely paint a texture. -/
def ballTip (contact normal : Point) (radius engagement : Float) : Point :=
  let norm2 := normal.dot normal
  if [contact.x,contact.y,contact.z,normal.x,normal.y,normal.z,radius,engagement,norm2].all finite &&
      norm2 > 0 && radius > 0 && engagement ≥ 0 && engagement < radius then
    (contact.add (normal.normalized.scale (radius-engagement))).add ⟨0,0,-radius⟩
  else
    -- An undefined contact is never replaced by a plausible-looking tool
    -- target. The checked path boundary reports an error.
    ⟨0/0,0/0,0/0⟩

/-- Boundary shared by independently authored path strategies. Rows remain
disconnected; this check ensures finite representation and a bounded
preview budget, not collision freedom. -/
def checkedRows (rows : List Row) : PathAnswer := do
  if rows.length > 10000 || (rows.foldl (fun n r => n+r.length) 0) > 100000 then
    throw "Authored path exceeds the review/preview budget."
  if !rows.all (fun row => row.all (fun p => [p.x,p.y,p.z].all finite)) then
    throw "An authored path has a nonfinite tool target."
  return rows

def invalidRows (message : String) : PathAnswer := .error message

def crosshatch (surface normal : Surface) (density samples : Nat) (radius engagement : Float) :
    Except String (List Row) := do
  if density > 40 || samples == 0 || samples > 400 || !finite radius || !finite engagement ||
      !(0 < radius) || !(0 ≤ engagement) || !(engagement < radius) then
    throw "Invalid crosshatch density, sampling, radius or engagement."
  let paths := (diagonalUVs density samples).map fun row =>
    row.map fun uv => ballTip (surface uv.u uv.v) (normal uv.u uv.v) radius engagement
  checkedRows paths

/-- Distance to the swept ball centre's segment, not to the implicit scalar.
This supports a sampled stock cross-section/height projection of the actual
machining passes. -/
def Point.segmentDistanceSquared (p a b : Point) : Float :=
  let delta := b.add (a.scale (-1))
  let q := p.add (a.scale (-1))
  let denom := delta.dot delta
  let t := if denom > 0 then max 0 (min 1 ((q.dot delta)/denom)) else 0
  let d := q.add (delta.scale (-t))
  d.dot d

/-- One straight tool motion, with no intervening retract or linking move.
The geometric endpoints do not prescribe a cutter, extrusion rate, or feed.
A zero-length segment is an intentional stationary visit. -/
structure Segment where
  start : Point
  stop : Point
  deriving Repr, Inhabited, BEq

/-- The subsequent motions of a path that has already begun. -/
def consecutiveSegments (p : Point) : Row → List Segment
  | [] => []
  | q :: qs => ⟨p,q⟩ :: consecutiveSegments q qs

/-- A row is a disconnected path, not a machine program. Its first point
is visited even if it has no subsequent feed motions. -/
def rowSegments : Row → List Segment
  | [] => []
  | [p] => [⟨p,p⟩]
  | p :: q :: qs => consecutiveSegments p (q :: qs)

def pathSegments (rows : List Row) : List Segment := rows.flatMap rowSegments

/-- Each subsequent path point contributes exactly one feed segment. -/
theorem consecutive_count (p : Point) (ps : Row) :
    (consecutiveSegments p ps).length = ps.length := by
  induction ps generalizing p with
  | nil => rfl
  | cons q qs ih => simp [consecutiveSegments, ih]

/-- Concatenating lists of disconnected paths never invents a connecting
segment between the final point of one path and the first of the next. -/
theorem paths_append (a b : List Row) :
    pathSegments (a ++ b) = pathSegments a ++ pathSegments b := by
  simp [pathSegments, List.flatMap_append]

/-- A ball swept from centre to centre. Its axis is immaterial for this
spherical part alone; callers must account separately for the shank/holder.
The same field can be subtracted for removal or unioned for deposition. -/
structure BallSweep where
  centres : Segment
  radius : Float

def BallSweep.fromTips (s : Segment) (radius : Float) : BallSweep :=
  let axis : Point := ⟨0,0,radius⟩
  ⟨⟨s.start.add axis,s.stop.add axis⟩, radius⟩

/-- Signed distance to an ideal spherical segment sweep (a capsule), modulo
floating-point rounding. This is a geometric field, not a collision check. -/
def BallSweep.field (s : BallSweep) : Field :=
  fun x y z =>
    Float.sqrt ((Point.mk x y z).segmentDistanceSquared s.centres.start s.centres.stop) - s.radius

/-- The lower boundary of an ideal sphere at a given horizontal coordinate. -/
def ballLower (centre : Point) (radius x y : Float) : Option Float :=
  let dx := x-centre.x
  let dy := y-centre.y
  let d2 := dx*dx+dy*dy
  if d2 ≤ radius*radius then
    some (centre.z-Float.sqrt (max 0 (radius*radius-d2)))
  else none

/-- The lower boundary of an entire continuous spherical sweep at a
horizontal coordinate. Project onto the horizontal segment direction;
the perpendicular distance reduces the sphere radius to the circle
cross-section R. In the along-track coordinate s, minimize the convex
function z(s) = z₀ + slope*s - sqrt(R² - (s - along)²) on the overlap of
the segment and that circle. The stationary point, clamped to the overlap,
is along - R*dz/sqrt(horizontalLength²+dz²).
For a vertical (or stationary) segment the lower endpoint alone suffices.

This is an analytic evaluation of each swept ball, not interpolation of
discrete ball stamps, but a sampled heightfield still cannot represent
overhangs, shaft collisions, or fixture removal. -/
def BallSweep.lower (s : BallSweep) (x y : Float) : Option Float := do
  let a := s.centres.start
  let b := s.centres.stop
  let radius := s.radius
  if !finite radius || !(radius > 0) then none
  else
    let dx := b.x-a.x
    let dy := b.y-a.y
    let dz := b.z-a.z
    let length := Float.sqrt (dx*dx+dy*dy)
    if !(length > 0) then
      ballLower { a with z := min a.z b.z } radius x y
    else
      let ux := dx/length
      let uy := dy/length
      let wx := x-a.x
      let wy := y-a.y
      let along := wx*ux+wy*uy
      let perpendicular := wx*uy-wy*ux
      if perpendicular.abs > radius then none
      else
        let sectionRadius := Float.sqrt (max 0 (radius*radius-perpendicular*perpendicular))
        let lo := max 0 (along-sectionRadius)
        let hi := min length (along+sectionRadius)
        if hi < lo then none
        else
          let fullLength := Float.sqrt (length*length+dz*dz)
          let best := max lo (min hi (along-sectionRadius*(dz/fullLength)))
          let off := best-along
          let z := a.z+dz*(best/length)-Float.sqrt (max 0 (sectionRadius*sectionRadius-off*off))
          if finite z then some z else none

/-- The sample at one column of heightfield stock after a continuous set of
ideal spherical sweeps. Keep the all-segments reference separate from the
footprint-accelerated grid implementation for an independent parity check. -/
def stockHeight (initial radius x y : Float) (segments : Array Segment) : Float := Id.run do
  let mut height := initial
  for segment in segments do
    if let some lower := (BallSweep.fromTips segment radius).lower x y then
      height := min height lower
  return height

/-- Exact shared sampling budget. Bad size/radius still returns an empty
stock grid before evaluating the field, as in the original implementation. -/
def stockBaseValid (size : Float) (n : Nat) : Bool :=
  n != 0 && decide (n ≤ 100) && decide (size > 0) && finite size

def stockGridValid (size radius : Float) (n : Nat) : Bool :=
  stockBaseValid size n && decide (radius > 0) && finite radius

/-- The uncut top-face sample grid. Radius, authored paths and material are
not inputs. This is immutable data, not a controller or a machine model. -/
@[noinline] def stockBaseGrid (f : Field) (size : Float) (n : Nat) :
    Array (Option Float) := Id.run do
  if !stockBaseValid size n then return #[]
  let step := size/n.toFloat
  let coord := fun i : Nat => -size/2+(i.toFloat+0.5)*step
  let mut out := #[]
  for j in [:n] do
    for i in [:n] do
      out := out.push (surfaceHeight f (size*0.51) (coord i) (coord j) 24)
  return out

/-- Stamp the actual continuous paths into a supplied immutable base grid.
Array updates are persistent; a reuse of the base does not reuse prior cuts.
The original arithmetic, footprint and row order are unchanged. -/
@[noinline] def stampStockGrid (initial : Array (Option Float)) (size radius : Float)
    (paths : List Row) (n : Nat) : Array (Option Float) := Id.run do
  if !stockGridValid size radius n || initial.size != n*n then return #[]
  let step := size/n.toFloat
  let coord := fun i : Nat => -size/2+(i.toFloat+0.5)*step
  let index := fun x : Float => (max 0 (min (n-1).toFloat ((x+size/2)/step))).toUInt64.toNat
  let mut out := initial
  -- Every continuous segment affects only its expanded XY rectangle.
  -- As with ball stamps, using that conservative bound avoids checking
  -- every segment for every pixel; the exact lower envelope inside the
  -- footprint is evaluated by BallSweep.lower.
  for segment in pathSegments paths do
    let sweep := BallSweep.fromTips segment radius
    let a := segment.start
    let b := segment.stop
    let imin := index (min a.x b.x-radius-step)
    let imax := index (max a.x b.x+radius+step)
    let jmin := index (min a.y b.y-radius-step)
    let jmax := index (max a.y b.y+radius+step)
    for j in [jmin:jmax+1] do
      for i in [imin:imax+1] do
        if let some bottom := sweep.lower (coord i) (coord j) then
          let k := j*n+i
          if let some (some h) := out[k]? then
            out := out.set! k (some (min h bottom))
  return out

/-- Top-face stock after the selected crosshatch, sampled from the actual
continuous polyline path output. The reference path and typed outside
preview share the same sampler and stamp. A heightfield is still an upper
surface approximation, not a volumetric stock or collision simulation. -/
def stockPreview (f : Field) (size radius : Float) (paths : List Row) (n : Nat) :
    Array (Option Float) :=
  if !stockGridValid size radius n then #[]
  else stampStockGrid (stockBaseGrid f size n) size radius paths n

/-- A symmetric six-face stock visualization derived from one sampled
crosshatch pass set. Bilinear height interpolation makes the stock field
continuous inside the sampled lattice. This is strictly for visualization;
the exported cutter coordinates are never recovered from this approximation. -/
structure SymmetricStock where
  size : Float
  n : Nat
  heights : Array (Option Float)

-- Keep construction separate from sampling. Lean eta-expands definitions
-- returning functions, so returning a field directly would recompute the
-- entire stock grid on *every* ray sample.
/-- A concrete immutable stock record, never a function returning a stock
field. Keep this construction separate to avoid eta expansion repeating the
whole path stamp for every ray sample. -/
@[noinline] def symmetricStockFromGrid (size : Float) (n : Nat)
    (heights : Array (Option Float)) : SymmetricStock := ⟨size,n,heights⟩

@[noinline] def symmetricStock (base : Field) (size radius : Float) (paths : List Row)
    (n : Nat := 64) : SymmetricStock :=
  ⟨size,n,stockPreview base size radius paths n⟩

@[noinline] def SymmetricStock.field (stock : SymmetricStock) (x y z : Float) : Float :=
  let ⟨size,n,heights⟩ := stock
  let height := fun x y =>
    if n == 0 || !(size > 0) || Float.abs x ≥ size/2 || Float.abs y ≥ size/2 then -size
    else
      let u := max 0 (min (n-1).toFloat ((x/size+0.5)*n.toFloat-0.5))
      let v := max 0 (min (n-1).toFloat ((y/size+0.5)*n.toFloat-0.5))
      let i := u.toUInt64.toNat
      let j := v.toUInt64.toNat
      let a := u-i.toFloat
      let b := v-j.toFloat
      let at_ := fun i j => (heights[j*n+i]?).join.getD (-size)
      let low := at_ i j*(1-a)+at_ (min (n-1) (i+1)) j*a
      let high := at_ i (min (n-1) (j+1))*(1-a)+at_ (min (n-1) (i+1)) (min (n-1) (j+1))*a
      low*(1-b)+high*b
  max (Float.abs x-height y z)
    (max (Float.abs y-height z x) (Float.abs z-height x y))

structure Cutting where
  feed : Float
  plunge : Float
  rpm : Nat
  deriving Inhabited

def Cutting.valid (c : Cutting) : Bool :=
  finite c.feed && finite c.plunge && decide (0 < c.feed ∧ 0 < c.plunge ∧ 0 < c.rpm)

private def number (v : Float) : String := toString v

def Move.gcode (c : Cutting) : Move → String
  | .rapidZ z => s!"G0 Z{number z}"
  | .rapidXY x y => s!"G0 X{number x} Y{number y}"
  | .plunge z => s!"G1 Z{number z} F{number c.plunge}"
  | .cut p => s!"G1 X{number p.x} Y{number p.y} Z{number p.z} F{number c.feed}"

/-- Finite programmed target points within the declared local numerical
review envelope. The radius margin is intentionally not a collision bound. -/
def checkedTarget (s : Setup) (p : Plan) (q : Point) : Bool :=
  let bound := s.stockSize/2+s.radius
  [q.x,q.y,q.z].all finite &&
    decide (q.x.abs ≤ bound ∧ q.y.abs ≤ bound ∧ s.floor ≤ q.z ∧ q.z ≤ p.safeZ)

def checkedProgram (s : Setup) (c : Cutting) (p : Plan) (finish : List Row) : Bool :=
  s.valid && c.valid && finite p.safeZ &&
    decide (s.stockSize/2 < p.safeZ ∧ 0 < p.levels ∧ p.levels ≤ 64) &&
    p.rows.all (·.all (checkedTarget s p)) &&
    finish.all (·.all (checkedTarget s p))

/-- A structurally generated program for review and simulation, not a
controller-approved program. Declared stock, path point bounds, finite
coordinates and clearance order are checked by construction, but continuous
clearance, collisions, offsets, feeds, controller conventions and fixture
state are intentionally not certified. Its constructor isn't a raw NC
source-string escape hatch. -/
structure ReviewProgram where
  private mk ::
  setup : Setup
  face : Face
  cutting : Cutting
  raster : Plan
  finish : List Row
  checked : checkedProgram setup cutting raster finish = true

instance : Repr ReviewProgram where
  reprPrec p _ :=
    f!"review-only {p.face.name}: {p.raster.levels} raster levels, {p.raster.rows.length} rows, {p.finish.length} diagonal paths"

abbrev ProgramResult := Except String ReviewProgram

/-- Validate the independent authored finishing paths before constructing
the review program. Do not silently clamp an authored groove to the floor:
that would make the preview and commanded path disagree. The bound permits
tool-centre travel beyond the stock by its radius, not arbitrary moves. -/
def checkFinish (s : Setup) (p : Plan) (paths : List Row) : Except String Unit := do
  let bound := s.stockSize/2+s.radius
  for path in paths do
    for q in path do
      if ![q.x,q.y,q.z].all finite then
        throw "A finishing target is nonfinite."
      if q.x.abs > bound || q.y.abs > bound then
        throw "A finishing target is outside the stock-and-cutter review envelope."
      if q.z < s.floor || q.z > p.safeZ then
        throw "A finishing target is below the configured floor or above the commanded clearance."

/-- Construct the typed output consumed by the offline postprocessor. The
two strategies remain independently authored and no cut connects rows.
Validation is deliberately finite/sampled; it is not a safe-motion proof. -/
private def checkedReviewFromPlan (s : Setup) (face : Face) (c : Cutting)
    (p : Plan) (knurlPaths : PathAnswer) : ProgramResult := do
  let finish ← knurlPaths
  checkFinish s p finish
  if h : checkedProgram s c p finish = true then
    return ⟨s,face,c,p,finish,h⟩
  else throw "Program failed declared numerical bounds."

def reviewProgram (f : Field) (s : Setup) (face : Face) (c : Cutting)
    (knurlPaths : PathAnswer := .ok []) : ProgramResult := do
  if !c.valid then throw "Feed, plunge and spindle speed must be positive."
  let p ← plan f s face
  checkedReviewFromPlan s face c p knurlPaths

/-- Every authored finishing target in a constructed review program
satisfies its declared *numerical* bounds. This establishes neither
continuous cutter clearance nor any physical machine-space facts. -/
theorem ReviewProgram.finish_checked (p : ReviewProgram) (r : Row) (q : Point)
    (hr : r ∈ p.finish) (hq : q ∈ r) :
    checkedTarget p.setup p.raster q = true := by
  have h := p.checked
  simp only [checkedProgram, Bool.and_eq_true] at h
  have h' := (List.all_eq_true.mp h.2) r hr
  exact (List.all_eq_true.mp h') q hq

/-- Explicitly postprocess the typed graph result. Only the finite geometric
program is accepted, never an arbitrary document-authored NC string.
Operator review and independent machine-aware simulation are mandatory. -/
def ReviewProgram.gcode (p : ReviewProgram) : String :=
  let header := ["(PROGRED - SAMPLED CAM - REVIEW AND SIMULATE BEFORE USE)",
    s!"(Indexed face {p.face.name}; millimetres; origin at stock centre.)",
    "(NOT A MACHINE-VALIDATED PROGRAM. DO NOT SEND DIRECTLY TO A CONTROLLER.)",
    "(Only sampled geometry and numeric bounds checked; fixtures, holder, offsets,)",
    "(entry and linking clearance, controller state, cutting data not validated.)",
    "(No tool or work offset selection is emitted.)", "G21 G90 G17 G94",
    s!"G0 Z{number p.raster.safeZ}", s!"S{p.cutting.rpm} M3", "(LAYERED BALL-END RASTER)"]
  let cutMoves := p.finish.flatMap (rowMoves p.raster.safeZ p.setup.floor)
  let finishHeader := if p.finish.isEmpty then [] else
    ["(DIAGONAL KNURL: DISCONNECTED CUTS, LOCAL +Z AXIS)"]
  String.intercalate "
" (header ++ (p.raster.moves p.setup).map (Move.gcode p.cutting) ++
    finishHeader ++ cutMoves.map (Move.gcode p.cutting) ++ ["M5", "M30", ""])

/-- Study-only comparator: the candidate is subjected to the same review
constructor/checks and exact postprocessor. Return parity, never a new
exportable program or a machining approval. The ordinary API still plans
from the original checked field. -/
def sampledPlanGcodeParity (original : ReviewProgram) (candidate : Plan) : Except String Bool := do
  let checked ← checkedReviewFromPlan original.setup original.face original.cutting
    candidate (.ok original.finish)
  return checked.gcode == original.gcode

def gcode (f : Field) (s : Setup) (face : Face) (c : Cutting) : Except String String :=
  ReviewProgram.gcode <$> reviewProgram f s face c

/-- Legacy textual projection of the same typed program. It isn't used to
transfer a document-defined program to disk. -/
def gcodeWithKnurl (f : Field) (s : Setup) (face : Face) (c : Cutting)
    (knurlPaths : PathAnswer) : Except String String :=
  ReviewProgram.gcode <$> reviewProgram f s face c knurlPaths


end Progred.CAD
