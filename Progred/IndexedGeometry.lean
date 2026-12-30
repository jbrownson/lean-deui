import Progred.CamReview

/-! Study-only neutral indexed geometry. A finite synthetic pose table and
proper rigid frames transform authored part-space tool tips and fixed axes.
This does not identify a real machine, solve its rotary kinematics, plan a
link/retract, apply controller offsets, or authorize machine motion. The
output is a geometry witness, not NC or a validated motion trace. -/
namespace Progred.IndexedGeometry
open Progred CAD

/-- Current CAD values are in mm. Reject other encodings at this boundary
rather than silently rescaling an authored operation. -/
inductive Units where
  | millimetres | inches
  deriving BEq, DecidableEq

def checkedName (s : String) : Bool := !s.isEmpty && decide (s.length <= 64)

def tolerance : Float := 1e-9

def near (a b : Point) : Bool :=
  [a.x-b.x,a.y-b.y,a.z-b.z].all (fun v => finite v && decide (v.abs <= tolerance))

def cross (a b : Point) : Point :=
  ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩

/-- Basis columns and translation. The source and target coordinate spaces
are supplied by the enclosing Setup and Pose. No controller WCS/G43/MRZP
semantics are implied by this translation. -/
structure Frame where
  x : Point
  y : Point
  z : Point
  origin : Point

def Frame.rotate (f : Frame) (p : Point) : Point :=
  (f.x.scale p.x).add ((f.y.scale p.y).add (f.z.scale p.z))

def Frame.point (f : Frame) (p : Point) : Point := f.origin.add (f.rotate p)

def Frame.unrotate (f : Frame) (p : Point) : Point :=
  ⟨f.x.dot p,f.y.dot p,f.z.dot p⟩

def Frame.unpoint (f : Frame) (p : Point) : Point :=
  f.unrotate (p.add (f.origin.scale (-1)))

/-- Approximate Float proper rigid frame check, including handedness.
The bound limits this study's numeric domain, not machine travel. -/
def Frame.valid (f : Frame) : Bool :=
  CAD.IdealSweep.boundedPoint f.origin &&
    unitDirection f.x && unitDirection f.y && unitDirection f.z &&
    decide ((f.x.dot f.y).abs <= tolerance) &&
    decide ((f.x.dot f.z).abs <= tolerance) &&
    decide ((f.y.dot f.z).abs <= tolerance) &&
    near (cross f.x f.y) f.z

/-- A declared discrete synthetic fixture→indexed-coordinate pose. The
label is an opaque study identity, not a Haas rotary command. -/
structure Pose where
  key : String
  fixtureToIndexed : Frame

structure SyntheticProfile where
  key : String
  poses : List Pose

def uniqueNames : List String → Bool
  | [] => true
  | x::xs => !xs.contains x && uniqueNames xs

def SyntheticProfile.valid (p : SyntheticProfile) : Bool :=
  checkedName p.key && !p.poses.isEmpty && decide (p.poses.length <= 32) &&
    uniqueNames (p.poses.map (·.key)) &&
    p.poses.all (fun pose => checkedName pose.key && pose.fixtureToIndexed.valid)

/-- These are explicit separate entry/retract review references, tied to
one row. They do NOT establish trajectories or safe/verified motion.
A later motion planner must resolve and validate them independently. -/
structure BoundaryIntent where
  entryRef : String
  retractRef : String
  deriving BEq

def BoundaryIntent.valid (b : BoundaryIntent) : Bool :=
  checkedName b.entryRef && checkedName b.retractRef

/-- Exact occurrence path ties setup/tool/boundary data to an authored leaf.
Labels are not identities. Missing a row intent must not imply linking. -/
structure Binding where
  path : List Nat
  toolRef : String
  intents : List (Option BoundaryIntent)

structure Setup where
  key : String
  units : Units
  mountRef : String
  partToFixture : Frame
  tree : CamReview.AuthoredTree
  bindings : List Binding

structure Stroke where
  ordinal : Nat
  boundary : BoundaryIntent
  partTips : Row
  indexedTips : Row

structure Operation where
  path : List Nat
  source : Option Location
  toolRef : String
  radius : Float
  partAxis : ToolAxis
  poseKey : String
  indexedAxis : Point
  strokes : List Stroke

structure SetupWitness where
  key : String
  units : Units
  mountRef : String
  partToFixture : Frame
  operations : List Operation

structure GeometryWitness where
  profile : SyntheticProfile
  setups : List SetupWitness

abbrev ObservedGroup := Producer.Observed CAD.SweepGroupAnswer

mutual
  def leafOccurrences : CamReview.AuthoredTree → List Nat → List (List Nat × ObservedGroup)
    | .leaf _ x, path => [(path,x)]
    | .group _ xs, path => forestOccurrences xs path 0
  def forestOccurrences : List CamReview.AuthoredTree → List Nat → Nat →
      List (List Nat × ObservedGroup)
    | [],_,_ => []
    | t::ts,path,i => leafOccurrences t (path ++ [i]) ++ forestOccurrences ts path (i+1)
end

/-- Pure shape-preserving projection of one detached row. Original tips
are retained exactly, instead of recovering them from ball centers. -/
def projectStroke (f g : Frame) (ordinal : Nat) (intent : BoundaryIntent) (row : Row) :
    Stroke :=
  ⟨ordinal,intent,row,row.map (fun p => g.point (f.point p))⟩

theorem projectStroke_retains (f g : Frame) (n : Nat) (intent : BoundaryIntent)
    (r : Row) :
    (projectStroke f g n intent r).partTips = r ∧
      (projectStroke f g n intent r).ordinal = n ∧
      (projectStroke f g n intent r).boundary = intent := by
  exact ⟨rfl,rfl,rfl⟩

theorem projectStroke_length (f g : Frame) (n : Nat) (intent : BoundaryIntent) (r : Row) :
    (projectStroke f g n intent r).indexedTips.length = r.length := by
  simp [projectStroke]

/-- No interpretation of numerical B/C angles: search the explicitly
declared finite table, reject absent and ambiguous orientations. -/
private def matchingPose (profile : SyntheticProfile) (fixtureAxis : Point) :
    Except String Pose := do
  match profile.poses.filter (fun p =>
      near (p.fixtureToIndexed.rotate fixtureAxis) ⟨0,0,1⟩) with
  | [p] => pure p
  | [] => throw "Axis not reachable in the declared synthetic pose table"
  | _ => throw "Ambiguous axis in the declared synthetic pose table"

private def boundMappedPoint (f g : Frame) (p : Point) : Bool :=
  CAD.IdealSweep.boundedPoint p &&
    CAD.IdealSweep.boundedPoint (f.point p) &&
    CAD.IdealSweep.boundedPoint (g.point (f.point p))

private def projectRows (f g : Frame) : Rows → List (Option BoundaryIntent) → Nat →
    Except String (List Stroke)
  | [], [], _ => pure []
  | row::rows, some intent::intents, n => do
    if !intent.valid then throw "Missing entry/retract review references"
    if row.isEmpty then throw "Empty authored stroke requires explicit removal"
    if !(row.all (boundMappedPoint f g)) then
      throw "Authored or mapped tip is nonfinite or outside the synthetic coordinate bound"
    let rest ← projectRows f g rows intents (n+1)
    pure (projectStroke f g n intent row :: rest)
  | _, _, _ => throw "Every detached row requires one explicit boundary intent"

private def operation (profile : SyntheticProfile) (setup : Setup)
    (occurrence : List Nat × ObservedGroup) (binding : Binding) :
    Except String Operation := do
  let (path,obs) := occurrence
  if path != binding.path then throw "Binding does not match authored leaf occurrence"
  if !checkedName binding.toolRef then throw "Missing explicit tool reference"
  let (group,radius) ← obs.value
  let rows ← checkedRows group.rows
  if rows.isEmpty || binding.intents.length != rows.length then
    throw "Every operation requires explicit nonempty strokes and exact boundary intent count"
  let fixtureAxis := setup.partToFixture.rotate group.axis.direction
  let pose ← matchingPose profile fixtureAxis
  let indexedAxis := pose.fixtureToIndexed.rotate fixtureAxis
  let strokes ← projectRows setup.partToFixture pose.fixtureToIndexed rows binding.intents 0
  pure ⟨path,obs.source,binding.toolRef,radius,group.axis,pose.key,indexedAxis,strokes⟩

private def projectSetup (profile : SyntheticProfile) (s : Setup) :
    Except String SetupWitness := do
  let occurrences := leafOccurrences s.tree []
  if occurrences.isEmpty || occurrences.length != s.bindings.length then
    throw "Every authored leaf requires an exact ordered binding"
  let operations ← (occurrences.zip s.bindings).mapM (fun (o,b) => operation profile s o b)
  pure ⟨s.key,s.units,s.mountRef,s.partToFixture,operations⟩

/-- Whole-batch bounded geometry projection only. No production machine
configuration or automatic path linking is accepted. Failure has no file or
motion side effects; a successful witness is not a machine-use permission. -/
def review (profile : Option SyntheticProfile) (setups : List Setup) :
    Except String GeometryWitness := do
  let some p := profile | throw "Missing explicit synthetic pose profile"
  if !p.valid then throw "Invalid or uncertain synthetic pose profile"
  if setups.isEmpty || setups.length > 8 ||
      !uniqueNames (setups.map (·.key)) then throw "Invalid or ambiguous setup identities"
  let mut budget : CamReview.Budget := {}
  for s in setups do
    if !checkedName s.key || !checkedName s.mountRef then throw "Missing setup/mount identity"
    if s.units != .millimetres then throw "Unsupported authored units; explicit conversion required"
    if !s.partToFixture.valid then throw "Invalid part-to-fixture frame"
    budget ← CamReview.validate 8 s.tree budget
  let projected ← setups.mapM (projectSetup p)
  pure ⟨p,projected⟩

end Progred.IndexedGeometry
