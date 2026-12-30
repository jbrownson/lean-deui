import Progred.IndexedGeometry

/-! Independent synthetic fixed-pose test. No real machine configuration,
G-code, linking/retract trajectory, controller, or clearance claim. -/
namespace Progred.IndexedGeometryChecks
open Progred CAD

def check (p : Bool) (msg : String) : IO Unit :=
  unless p do throw (IO.userError msg)

def unwrap {α : Type} (x : Except String α) : IO α :=
  match x with
  | .ok a => pure a
  | .error e => throw (IO.userError e)

def expectError {α : Type} (x : Except String α) (want : String) : IO Unit :=
  match x with
  | .ok _ => throw (IO.userError s!"Unexpected acceptance; expected {want}")
  | .error e => check (e == want) s!"Expected {want}, got {e}"

abbrev Frame := IndexedGeometry.Frame
abbrev Pose := IndexedGeometry.Pose
abbrev Profile := IndexedGeometry.SyntheticProfile

def near (p q : Point) : Bool :=
  [p.x-q.x,p.y-q.y,p.z-q.z].all (fun v =>
    finite v && decide (v.abs < 1e-10))

def sameFrame (a b : Frame) : Bool :=
  a.x == b.x && a.y == b.y && a.z == b.z && a.origin == b.origin

/-- Independent scalar rotations for numerical expected values. Product
maps using arbitrary checked basis columns; this oracle uses sequential
scalar rotations, explicit inverse order/sign, and explicit offsets. -/
def rz (c s : Float) (p : Point) : Point :=
  ⟨c*p.x-s*p.y,s*p.x+c*p.y,p.z⟩

def ry (c s : Float) (p : Point) : Point :=
  ⟨c*p.x+s*p.z,p.y,-s*p.x+c*p.z⟩

structure SyntheticAngles where
  key : String
  yc : Float
  ys : Float
  zc : Float
  zs : Float
  shift : Point

def anglesA : SyntheticAngles := ⟨"tilt-A",0.8,0.6,0.6,0.8,⟨7,11,-5⟩⟩
def anglesB : SyntheticAngles := ⟨"tilt-B",0.6,-0.8,0.8,-0.6,⟨-8,1,4⟩⟩
def mountShift : Point := ⟨3,-4,2⟩

def mountFrame : Frame :=
  ⟨⟨0.6,0.8,0⟩,⟨-0.8,0.6,0⟩,⟨0,0,1⟩,mountShift⟩

/-- Exact synthetic profile data, not generated from the oracle and not
real B/C commands. Basis columns for the separate fixture frame are
written out using the known mathematical expansion. -/
def poseA : Pose :=
  ⟨"tilt-A",⟨⟨0.48,0.8,-0.36⟩,⟨-0.64,0.6,0.48⟩,
    ⟨0.6,0,0.8⟩,⟨7,11,-5⟩⟩⟩

def poseB : Pose :=
  ⟨"tilt-B",⟨⟨0.48,-0.6,0.64⟩,⟨0.36,0.8,0.48⟩,
    ⟨-0.8,0,0.6⟩,⟨-8,1,4⟩⟩⟩

def profile : Profile := ⟨"synthetic-only",[poseA,poseB]⟩

def expectedIndexedPoint (a : SyntheticAngles) (p : Point) : Point :=
  let mounted := (rz 0.6 0.8 p).add mountShift
  (ry a.yc a.ys (rz a.zc a.zs mounted)).add a.shift

def independentlyReconstructPoint (a : SyntheticAngles) (p : Point) : Point :=
  let fixture := rz a.zc (-a.zs) (ry a.yc (-a.ys) (p.add (a.shift.scale (-1))))
  rz 0.6 (-0.8) (fixture.add (mountShift.scale (-1)))

def independentlyReconstructAxis (a : SyntheticAngles) (axis : Point) : Point :=
  rz 0.6 (-0.8) (rz a.zc (-a.zs) (ry a.yc (-a.ys) axis))

def sourceA : Location := ⟨.cell ⟨71,19⟩,[.key ⟨88,2⟩]⟩
def sourceB : Location := ⟨.cell ⟨71,19⟩,[.key ⟨88,3⟩]⟩

/-- Asymmetric concave contact-line fixture. The same contact sample rows
are used with each fixed tilted direction. Actual CAD ball-tip compensation
is used; they remain tip rows rather than swept sphere centers. -/
def contacts : Rows :=
  [[⟨1.3,-2.4,0⟩,⟨4.2,-1.1,0⟩,⟨4.9,2.8,0⟩],
   [⟨-3.1,1.8,0⟩,⟨-2.2,3.6,0⟩]]

def contactTip (axis : ToolAxis) (q : Point) : Point :=
  let contact := { q with z := 0.05*q.x*q.x+0.03*q.y*q.y }
  ballTipAlong contact ⟨-0.1*q.x,-0.06*q.y,1⟩ axis 1.5 0.15

def authoredGroup (a : SyntheticAngles) (src : Location) :
    Except String (Producer.Observed SweepGroupAnswer × Rows × ToolAxis) := do
  let axis ← ToolAxis.ofDirection (independentlyReconstructAxis a ⟨0,0,1⟩)
  let rows := mapPaths (contactTip axis) contacts
  let group := worldSweepGroup axis.direction (.ok rows) 1.5
  let (checked,radius) ← group
  -- Preserve the actual checked axis carried by the group (the second
  -- numeric normalization is not asserted bit-identical to the first).
  pure (Producer.capture src (.ok (checked,radius)),rows,checked.axis)

def boundary (entry retract : String) : Option IndexedGeometry.BoundaryIntent :=
  some ⟨entry,retract⟩

def bindingA : IndexedGeometry.Binding :=
  ⟨[0,0],"ball-3mm", [boundary "A0-entry" "A0-retract",
    boundary "A1-entry" "A1-retract"]⟩

def bindingB : IndexedGeometry.Binding :=
  ⟨[1],"ball-3mm", [boundary "B0-entry" "B0-retract",
    boundary "B1-entry" "B1-retract"]⟩

def fixtureTree (a b : IndexedGeometry.ObservedGroup) : CamReview.AuthoredTree :=
  .group "contact-line" [
    .group "family" [.leaf "same label" a],
    .leaf "same label" b]

def verifyStroke (a : SyntheticAngles) (pose : Pose)
    (stroke : IndexedGeometry.Stroke) (original : Row)
    (ordinal : Nat) (intent : IndexedGeometry.BoundaryIntent) (axis : ToolAxis) : IO Unit := do
  check (stroke.partTips == original && stroke.ordinal == ordinal &&
      stroke.boundary == intent && stroke.indexedTips.length == original.length)
    "Changed original tips, row identity, boundary intent or point count"
  for (indexPoint,partPoint) in stroke.indexedTips.zip original do
    check (near indexPoint (expectedIndexedPoint a partPoint))
      "Indexed tip differs from independent sequential forward oracle"
    check (near (independentlyReconstructPoint a indexPoint) partPoint)
      "Independent inverse did not reconstruct authored part tip"
    check (near (mountFrame.unpoint (pose.fixtureToIndexed.unpoint indexPoint)) partPoint)
      "Declared frame inverse did not reconstruct authored part tip"
    let sphereCentre := partPoint.add (axis.direction.scale 1.5)
    check (!near indexPoint (expectedIndexedPoint a sphereCentre))
      "Sphere centre replaced tool tip"

def verifyOperation (a : SyntheticAngles) (pose : Pose)
    (actual : IndexedGeometry.Operation) (original : Rows) (axis : ToolAxis)
    (s : Option Location) (b : IndexedGeometry.Binding) : IO Unit := do
  check (actual.path == b.path && decide (actual.source = s) &&
      actual.toolRef == b.toolRef && actual.radius == 1.5 &&
      actual.poseKey == a.key && actual.partAxis.direction == axis.direction)
    "Changed exact authored occurrence, producer, tool, radius, direction or pose"
  check (near actual.indexedAxis ⟨0,0,1⟩ &&
      near (independentlyReconstructAxis a actual.indexedAxis) axis.direction)
    "Independent axis reconstruction did not match fixed authored direction"
  let [r0,r1] := original | throw (IO.userError "Fixture lost detached rows")
  let [s0,s1] := actual.strokes | throw (IO.userError "Rows were merged or reordered")
  let [some i0,some i1] := b.intents | throw (IO.userError "Fixture intent count")
  verifyStroke a pose s0 r0 0 i0 axis
  verifyStroke a pose s1 r1 1 i1 axis

def run : IO Unit := do
  let (a,rowsA,axisA) ← unwrap (authoredGroup anglesA sourceA)
  let (b,rowsB,axisB) ← unwrap (authoredGroup anglesB sourceB)
  check (!near axisA.direction axisB.direction &&
      !near axisA.direction ⟨0,0,1⟩ && !near axisB.direction ⟨0,0,1⟩ &&
      rowsA != rowsB) "Tilted asymmetric fixture lost its differentiating witness"
  let s : IndexedGeometry.Setup :=
    ⟨"fixture-one",.millimetres,"explicit mount one",mountFrame,fixtureTree a b,
      [bindingA,bindingB]⟩
  let answer ← unwrap (IndexedGeometry.review (some profile) [s])
  let [setup] := answer.setups | throw (IO.userError "Setup disappeared")
  let [pA,pB] := answer.profile.poses | throw (IO.userError "Profile pose table changed")
  check (answer.profile.key == profile.key &&
      pA.key == poseA.key && pB.key == poseB.key &&
      sameFrame pA.fixtureToIndexed poseA.fixtureToIndexed &&
      sameFrame pB.fixtureToIndexed poseB.fixtureToIndexed &&
      setup.key == s.key && setup.units == s.units && setup.mountRef == s.mountRef &&
      sameFrame setup.partToFixture s.partToFixture)
    "Setup/profile/units identity or exact transform changed"
  let [oA,oB] := setup.operations | throw (IO.userError "Authored operation order changed")
  verifyOperation anglesA poseA oA rowsA axisA (some sourceA) bindingA
  verifyOperation anglesB poseB oB rowsB axisB (some sourceB) bindingB
  let s2 := { s with key := "fixture-two", mountRef := "explicit mount two" }
  let mounts ← unwrap (IndexedGeometry.review (some profile) [s,s2])
  check (mounts.setups.map (·.mountRef) == [s.mountRef,s2.mountRef] &&
      mounts.setups.map (fun m => m.operations.map (·.path)) ==
        [[[0,0],[1]],[[0,0],[1]]])
    "Separately declared setups were merged or linked"
  IO.println "Synthetic two tilted poses: exact source/row/setup order, independent tip/axis forward and inverse parity, no sphere-centre substitution."

  expectError (IndexedGeometry.review none [s]) "Missing explicit synthetic pose profile"
  expectError (IndexedGeometry.review (some {profile with poses := []}) [s])
    "Invalid or uncertain synthetic pose profile"
  expectError (IndexedGeometry.review (some {profile with poses := List.replicate 33 poseA}) [s])
    "Invalid or uncertain synthetic pose profile"
  expectError (IndexedGeometry.review (some {profile with poses := [poseA,poseA]}) [s])
    "Invalid or uncertain synthetic pose profile"
  expectError (IndexedGeometry.review (some {profile with poses := [poseA,poseB,
      {poseA with key := "same axis other pose"}]}) [s])
    "Ambiguous axis in the declared synthetic pose table"
  expectError (IndexedGeometry.review (some {profile with poses := [poseA]}) [s])
    "Axis not reachable in the declared synthetic pose table"
  let down := Producer.capture sourceB (worldSweepGroup ⟨0,0,-1⟩ (.ok rowsB) 1.5)
  expectError (IndexedGeometry.review (some profile)
    [{s with tree := fixtureTree a down}])
    "Axis not reachable in the declared synthetic pose table"
  let reflected := { mountFrame with x := mountFrame.x.scale (-1) }
  expectError (IndexedGeometry.review (some profile) [{s with partToFixture := reflected}])
    "Invalid part-to-fixture frame"
  let nonfinite := { poseA.fixtureToIndexed with origin := ⟨0/0,0,0⟩ }
  expectError (IndexedGeometry.review (some {profile with poses :=
      [{poseA with fixtureToIndexed := nonfinite},poseB]}) [s])
    "Invalid or uncertain synthetic pose profile"
  let displaced := { poseA.fixtureToIndexed with origin := ⟨1000000,0,0⟩ }
  -- A huge mapped point is not silently clipped. Use exact identity part
  -- frame and a separate calibrated synthetic pose pointing up here.
  let identity : Frame := ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩⟩
  let tooFar := Producer.capture sourceA
    (worldSweepGroup ⟨0,0,1⟩ (.ok [[⟨50,0,0⟩]]) 1.5)
  let translated := { identity with origin := displaced.origin }
  let pFar : Profile := ⟨"translation-only",[⟨"far",translated⟩]⟩
  let farSetup : IndexedGeometry.Setup :=
    ⟨"fixture",.millimetres,"mount",identity,.leaf "edge" tooFar,
      [⟨[],"ball",[boundary "entry" "retract"]⟩]⟩
  expectError (IndexedGeometry.review (some pFar) [farSetup])
    "Authored or mapped tip is nonfinite or outside the synthetic coordinate bound"

  expectError (IndexedGeometry.review (some profile) [{s with units := .inches}])
    "Unsupported authored units; explicit conversion required"
  expectError (IndexedGeometry.review (some profile) [{s with mountRef := ""}])
    "Missing setup/mount identity"
  expectError (IndexedGeometry.review (some profile) [s,s])
    "Invalid or ambiguous setup identities"
  expectError (IndexedGeometry.review (some profile) (List.replicate 9 s))
    "Invalid or ambiguous setup identities"
  expectError (IndexedGeometry.review (some profile) [{s with tree := .group "empty" [], bindings := []}])
    "Every authored leaf requires an exact ordered binding"
  expectError (IndexedGeometry.review (some profile) [{s with bindings := [bindingA]}])
    "Every authored leaf requires an exact ordered binding"
  expectError (IndexedGeometry.review (some profile) [{s with bindings := [bindingB,bindingA]}])
    "Binding does not match authored leaf occurrence"
  expectError (IndexedGeometry.review (some profile) [{s with bindings :=
      [{bindingA with toolRef := ""},bindingB]}]) "Missing explicit tool reference"
  -- Observations are optional source metadata, not geometry authority.
  -- The same unobserved operation must retain its structural path and
  -- exact geometry/intent without inventing a Location.
  let optional ← unwrap (IndexedGeometry.review (some profile)
    [{s with tree := fixtureTree (Producer.unobserved a.value) b}])
  let [optionalSetup] := optional.setups | throw (IO.userError "Missing optional-observation setup")
  let [optA,optB] := optionalSetup.operations | throw (IO.userError "Changed optional-observation order")
  verifyOperation anglesA poseA optA rowsA axisA none bindingA
  verifyOperation anglesB poseB optB rowsB axisB (some sourceB) bindingB
  IO.println "Unobserved geometry retained exact path/tips/axis/intent, no fabricated source location; observed sibling retained."
  expectError (IndexedGeometry.review (some profile) [{s with bindings :=
      [{bindingA with intents := [none,boundary "entry" "retract"]},bindingB]}])
    "Every detached row requires one explicit boundary intent"
  expectError (IndexedGeometry.review (some profile) [{s with bindings :=
      [{bindingA with intents := []},bindingB]}])
    "Every operation requires explicit nonempty strokes and exact boundary intent count"
  expectError (IndexedGeometry.review (some profile) [{s with bindings :=
      [{bindingA with intents := [boundary "" "retract",boundary "entry" "retract"]},bindingB]}])
    "Missing entry/retract review references"
  let invalidPoint := Producer.capture sourceA
    (worldSweepGroup axisA.direction (.ok [[⟨0/0,0,0⟩]]) 1.5)
  expectError (IndexedGeometry.review (some profile)
    [{s with tree := fixtureTree invalidPoint b}])
    "An authored path has a nonfinite tool target."
  let emptyRow := Producer.capture sourceA
    (worldSweepGroup axisA.direction (.ok [[]]) 1.5)
  let emptyBinding := { bindingA with intents := [boundary "entry" "retract"] }
  let emptySetup := { s with tree := fixtureTree emptyRow b, bindings := [emptyBinding,bindingB] }
  expectError (IndexedGeometry.review (some profile) [emptySetup])
    "Empty authored stroke requires explicit removal"
  IO.println "Refused missing/unreachable/ambiguous profile, reflected/nonfinite/out-of-bound transforms, units, mount, ordering, tool/row/intent gaps."

end Progred.IndexedGeometryChecks

def main : IO Unit := Progred.IndexedGeometryChecks.run
