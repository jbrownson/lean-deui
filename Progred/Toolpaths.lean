import Progred.CAD

/-! Geometry of independent path groups, reusable in subtractive and
additive workflows. The rows are ordinary list values: mapping transforms
their coordinates while preserving the breaks between independent paths.
A group associates world-space tip paths with one fixed cutter direction.
The spherical sweep is independent of machine kinematics and controller
state. -/

namespace Progred.CAD

abbrev Rows := List Row

def mapPaths (f : Point → Point) (rows : Rows) : Rows :=
  rows.map (List.map f)

theorem mapPaths_rows (f : Point → Point) (rows : Rows) :
    (mapPaths f rows).length = rows.length := by simp [mapPaths]

theorem mapPaths_append (f : Point → Point) (a b : Rows) :
    mapPaths f (a ++ b) = mapPaths f a ++ mapPaths f b := by simp [mapPaths]

def Face.inverse : Face → Face
  | .top => .top | .bottom => .bottom
  | .right => .left | .left => .right
  | .front => .back | .back => .front

theorem Face.inverse_inverse (f : Face) : f.inverse.inverse = f := by
  cases f <;> rfl

def Face.localPoint (face : Face) (world : Point) : Point := face.inverse.point world

/-- Numerical unit-vector check. It does not assert exact real arithmetic
or that the spindle can achieve the corresponding orientation. -/
def unitDirection (p : Point) : Bool :=
  [p.x,p.y,p.z].all finite && decide ((p.dot p-1).abs ≤ 1e-12)

structure ToolAxis where
  private mk ::
  direction : Point
  checked : unitDirection direction = true

def ToolAxis.ofDirection (p : Point) : Except String ToolAxis := do
  let n2 := p.dot p
  if !finite n2 || !(n2 > 0) then throw "Invalid cutter direction."
  let d := p.scale (1/Float.sqrt n2)
  if h : unitDirection d = true then
    return ⟨d,h⟩
  else throw "Cutter direction could not be normalized."

/-- A group is a set of disconnected world-space tool-tip rows with a
fixed cutter axis. Keep groups separate across tool changes or setup
changes; never concatenate their endpoints into one continuous cut. -/
structure OrientedPaths where
  axis : ToolAxis
  rows : Rows

def OrientedPaths.ofIndexed (f : Face) (localRows : Rows) : Except String OrientedPaths := do
  let axis ← ToolAxis.ofDirection (f.point ⟨0,0,1⟩)
  let rows ← checkedRows (mapPaths f.point localRows)
  return ⟨axis, rows⟩

/-- A checked authored setup and its spherical cutter radius. The
outer list retains order across tool/setup changes. -/
abbrev SweepGroupAnswer := Except String (OrientedPaths × Float)

def worldSweepGroup (direction : Point) (paths : PathAnswer) (radius : Float) :
    SweepGroupAnswer := do
  let axis ← ToolAxis.ofDirection direction
  let rows ← paths
  let rows ← checkedRows rows
  if !finite radius || !(radius > 0) then throw "Invalid swept ball radius"
  return (⟨axis, rows⟩, radius)

def indexedSweepGroup (face : Nat) (paths : PathAnswer) (radius : Float) :
    SweepGroupAnswer := do
  let some f := Face.ofNat? face | throw "Invalid indexed setup"
  let rows ← paths
  let group ← OrientedPaths.ofIndexed f rows
  if !finite radius || !(radius > 0) then throw "Invalid swept ball radius"
  return (group, radius)

/-- Radius compensation in world coordinates. This extends the local +Z
construction to arbitrary fixed orientations. It is a geometric primitive,
not a machine trajectory or a certified contact calculation. -/
def ballTipAlong (contact normal : Point) (axis : ToolAxis) (radius engagement : Float) :
    Point :=
  -- Reuse the guarded local offset, undo its +Z offset, then offset along
  -- the specified world cutter axis. This preserves rejection of invalid
  -- contact/normal parameters rather than supplying a guessed direction.
  (ballTip contact normal radius engagement).add ⟨0,0,radius⟩ |>.add
    (axis.direction.scale (-radius))

def BallSweep.along (axis : ToolAxis) (s : Segment) (radius : Float) : BallSweep :=
  let offset := axis.direction.scale radius
  ⟨⟨s.start.add offset,s.stop.add offset⟩,radius⟩

def orientedSweeps (axis : ToolAxis) (rows : Rows) (radius : Float) : List BallSweep :=
  (pathSegments rows).map (fun s => BallSweep.along axis s radius)

/-- Preserving group/path breaks is a structural law. Combining rows
doesn't create a swept connector that would cut/deposit unintended
material between rows. -/
theorem orientedSweeps_append (axis : ToolAxis) (a b : Rows) (radius : Float) :
    orientedSweeps axis (a ++ b) radius =
      orientedSweeps axis a radius ++ orientedSweeps axis b radius := by
  simp [orientedSweeps, paths_append]

def OrientedPaths.sweeps (group : OrientedPaths) (radius : Float) : Except String (List BallSweep) := do
  if !finite radius || !(radius > 0) then throw "Invalid swept ball radius."
  let rows ← checkedRows group.rows
  let sweeps := orientedSweeps group.axis rows radius
  let validCenter := fun (p : Point) => [p.x,p.y,p.z].all finite
  if !sweeps.all (fun sweep => validCenter sweep.centres.start && validCenter sweep.centres.stop) then
    throw "Oriented sweep generated a nonfinite ball centre."
  return sweeps

/-- The exact ideal ball-sweep union, up to floating arithmetic. This
reference is intentionally O(number of segments) per field sample. The
accelerated heightfield preview is a more limited but cheaper projection. -/
def sweptVolume (sweeps : List BallSweep) : Field :=
  fun x y z =>
    sweeps.foldl (fun distance sweep => min distance (sweep.field x y z)) (1/0)

def removeSweeps (stock : Field) (sweeps : List BallSweep) : Field :=
  difference stock (sweptVolume sweeps)

def addSweeps (stock : Field) (sweeps : List BallSweep) : Field :=
  union stock (sweptVolume sweeps)

end Progred.CAD
