import Progred.MachineKinematics

/-! Independent synthetic forward-kinematics tests, not physical machine
configuration or motion verification. Reference transforms below use
sequential scalar rotations/translation and independent inverse order. -/
namespace Progred.MachineKinematicsChecks
open Progred CAD MachineKinematics

def check (b : Bool) (msg : String) : IO Unit :=
  unless b do throw (IO.userError msg)

def unwrap {α : Type} (x : Except String α) : IO α :=
  match x with
  | .ok a => pure a
  | .error e => throw (IO.userError e)

def expectError {α : Type} (x : Except String α) (want : String) : IO Unit :=
  match x with
  | .ok _ => throw (IO.userError s!"Unexpected acceptance; expected {want}")
  | .error e => check (e == want) s!"Expected {want}, got {e}"

def close (p q : Point) : Bool :=
  [p.x-q.x,p.y-q.y,p.z-q.z].all (fun d => finite d && decide (d.abs < 1e-9))

def exactFrame (a b : Frame) : Bool :=
  a.x == b.x && a.y == b.y && a.z == b.z && a.origin == b.origin

def minus (p q : Point) : Point := p.add (q.scale (-1))

def rx (c s : Float) (p : Point) : Point := ⟨p.x,c*p.y-s*p.z,s*p.y+c*p.z⟩
def ry (c s : Float) (p : Point) : Point := ⟨c*p.x+s*p.z,p.y,-s*p.x+c*p.z⟩
def rz (c s : Float) (p : Point) : Point := ⟨c*p.x-s*p.y,s*p.x+c*p.y,p.z⟩

/-- Compare complete basis/origin to independent point transforms; this
does not call product composition, inversion or Rodrigues. -/
def verifyFrame (f : Frame) (expected : Point → Point) (label : String) : IO Unit := do
  let o := expected ⟨0,0,0⟩
  check (close f.origin o &&
    close f.x (minus (expected ⟨1,0,0⟩) o) &&
    close f.y (minus (expected ⟨0,1,0⟩) o) &&
    close f.z (minus (expected ⟨0,0,1⟩) o) &&
    close (f.point ⟨1.3,-2.4,3.7⟩) (expected ⟨1.3,-2.4,3.7⟩))
    s!"Independent frame mismatch: {label}"

def lid (n : Nat) : LinkId := ⟨⟨1,n.toUInt64⟩⟩
def jid (n : Nat) : JointId := ⟨⟨2,n.toUInt64⟩⟩
def aid (n : Nat) : AttachmentId := ⟨⟨3,n.toUInt64⟩⟩
def fid (n : Nat) : AnchorId := ⟨⟨4,n.toUInt64⟩⟩
def source (n : Nat) : Location := ⟨.cell ⟨5,n.toUInt64⟩,[.key ⟨6,n.toUInt64⟩]⟩

def identity (origin : Point) : Frame :=
  ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,origin⟩

def baseShift : Point := ⟨7,-3,11⟩
def shift1 : Point := ⟨3,4,5⟩
def pivot1 : Point := ⟨1,-2,0.5⟩
def shift2 : Point := ⟨-2,1,4⟩
def pivot2 : Point := ⟨-1,0.5,2⟩
def toolShift : Point := ⟨11,2,-7⟩
def toolAnchorShift : Point := ⟨0.3,-0.9,2.5⟩
def fixtureAnchorShift : Point := ⟨-0.7,1.8,0.4⟩
def partShift : Point := ⟨1.2,-0.7,2.3⟩
def baseAssetShift : Point := ⟨-1.4,0.8,2.2⟩
def plateAssetShift : Point := ⟨1.9,-3.2,0.6⟩

-- Explicit basis data independently compared to scalar formulas below.
def baseFrame : Frame := ⟨⟨0.6,0.8,0⟩,⟨-0.8,0.6,0⟩,⟨0,0,1⟩,baseShift⟩
def frame1 : Frame := ⟨⟨0,1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩,shift1⟩
def frame2 : Frame := ⟨⟨1,0,0⟩,⟨0,0,1⟩,⟨0,-1,0⟩,shift2⟩
def toolFrame : Frame := ⟨⟨0.8,0,-0.6⟩,⟨0,1,0⟩,⟨0.6,0,0.8⟩,toolShift⟩
def toolAnchorFrame : Frame := ⟨⟨1,0,0⟩,⟨0,0,1⟩,⟨0,-1,0⟩,toolAnchorShift⟩
def fixtureAnchorFrame : Frame := ⟨⟨0,1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩,fixtureAnchorShift⟩
def partFrame : Frame := ⟨⟨1,0,0⟩,⟨0,0.6,0.8⟩,⟨0,-0.8,0.6⟩,partShift⟩
def baseAssetFrame : Frame := identity baseAssetShift
def plateAssetFrame : Frame := ⟨⟨0,-1,0⟩,⟨1,0,0⟩,⟨0,0,1⟩,plateAssetShift⟩

def zero1 : Float := 0.2
def zero2 : Float := -0.3
def zeroTool : Float := 5
def edge1 : Edge :=
  ⟨jid 1,"outer synthetic revolute",lid 0,lid 1,frame1,
    .revolute ⟨0,1,0⟩ pivot1 ⟨-1.5,zero1,1.5⟩,some (source 11)⟩
def edge2 : Edge :=
  ⟨jid 2,"inner synthetic revolute",lid 1,lid 2,frame2,
    .revolute ⟨0,0,1⟩ pivot2 ⟨-1.5,zero2,1.5⟩,none⟩
def fixedTool : Edge :=
  ⟨jid 3,"fixed synthetic tool",lid 0,lid 3,toolFrame,.fixed,none⟩
def slideTool : Edge :=
  let kind := JointKind.prismatic ⟨0.6,0.8,0⟩ ⟨0,zeroTool,10⟩
  { fixedTool with name := "synthetic slide", kind := kind, source := some (source 13) }

def siblingRevolute : Edge :=
  {edge1 with kind := .revolute ⟨-0.8,0.6,0⟩ pivot1 ⟨-1.5,zero1,1.5⟩ }

def baseLink : Link := ⟨lid 0,"world base",none⟩
def outerLink : Link := ⟨lid 1,"outer link",some (source 1)⟩
def plateLink : Link := ⟨lid 2,"plate link",none⟩
def toolLink : Link := ⟨lid 3,"independent tool link",some (source 3)⟩
def sharedAsset : AssetId := ⟨"synthetic-mm-mesh"⟩
def baseAsset : Attachment :=
  ⟨aid 1,"base mesh instance",lid 0,sharedAsset,baseAssetFrame,none⟩
def plateAsset : Attachment :=
  ⟨aid 2,"moving mesh instance",lid 2,sharedAsset,plateAssetFrame,some (source 22)⟩
def fixtureAnchor : Anchor :=
  ⟨fid 1,"fixture datum",.fixtureDatum,lid 2,fixtureAnchorFrame,some (source 31)⟩
def toolAnchor : Anchor :=
  ⟨fid 2,"tip datum",.toolTip,lid 3,toolAnchorFrame,none⟩

def modelA : Model :=
  ⟨lid 0,baseFrame,[baseLink,outerLink,plateLink,toolLink],[edge1,edge2,fixedTool],
    [⟨sharedAsset,.millimetres⟩],[baseAsset,plateAsset],[fixtureAnchor,toolAnchor]⟩

def modelB : Model :=
  let attachments := [baseAsset,{plateAsset with link := lid 1}]
  let anchors := [{fixtureAnchor with link := lid 1},toolAnchor]
  { modelA with links := [baseLink,outerLink,toolLink], edges := [siblingRevolute,slideTool], attachments := attachments, anchors := anchors }

def stateA (a b : Float) : List JointValue :=
  [⟨jid 1,.radians a⟩,⟨jid 2,.radians b⟩]
def stateB (a q : Float) : List JointValue :=
  [⟨jid 1,.radians a⟩,⟨jid 3,.millimetres q⟩]

-- Separate direct scalar reference transforms, zero frames, pivots and
-- independent inverse in reverse order; no MachineKinematics helpers.
def worldBase (p : Point) : Point := (rz 0.6 0.8 p).add baseShift
def unWorldBase (p : Point) : Point := rz 0.6 (-0.8) (minus p baseShift)
def local1 (a : Float) (p : Point) : Point :=
  let z := (rz 0 1 p).add shift1
  pivot1.add (ry (Float.cos a) (Float.sin a) (minus z pivot1))
def unLocal1 (a : Float) (p : Point) : Point :=
  let z := pivot1.add (ry (Float.cos a) (-(Float.sin a)) (minus p pivot1))
  rz 0 (-1) (minus z shift1)
def local2 (b : Float) (p : Point) : Point :=
  let z := (rx 0 1 p).add shift2
  pivot2.add (rz (Float.cos b) (Float.sin b) (minus z pivot2))
def unLocal2 (b : Float) (p : Point) : Point :=
  let z := pivot2.add (rz (Float.cos b) (-(Float.sin b)) (minus p pivot2))
  rx 0 (-1) (minus z shift2)
def worldOuter (a : Float) (p : Point) : Point := worldBase (local1 a p)
def worldPlate (a b : Float) (p : Point) : Point := worldOuter a (local2 b p)

def worldTool (distance : Float) (p : Point) : Point :=
  worldBase (((ry 0.8 0.6 p).add toolShift).add ((Point.mk 0.6 0.8 0).scale distance))

def toolTipLocal (p : Point) : Point := (rx 0 1 p).add toolAnchorShift
def fixtureLocal (p : Point) : Point := (rz 0 1 p).add fixtureAnchorShift
def unFixtureLocal (p : Point) : Point := rz 0 (-1) (minus p fixtureAnchorShift)
def mountLocal (p : Point) : Point := (rx 0.6 0.8 p).add partShift
def unMountLocal (p : Point) : Point := rx 0.6 (-0.8) (minus p partShift)
def unPartA (a b : Float) (p : Point) : Point :=
  unMountLocal (unFixtureLocal (unLocal2 b (unLocal1 a (unWorldBase p))))
-- Oblique parent-local revolute axis (-0.8,0.6,0) is Rz(0.6,0.8) Y.
-- Independent reference conjugates scalar Y rotation by that fixed Z rotation.
def aroundSibling (a : Float) (p : Point) : Point :=
  rz 0.6 0.8 (ry (Float.cos a) (Float.sin a) (rz 0.6 (-0.8) p))
def localSibling (a : Float) (p : Point) : Point :=
  let z := (rz 0 1 p).add shift1
  pivot1.add (aroundSibling a (minus z pivot1))
def unLocalSibling (a : Float) (p : Point) : Point :=
  let z := pivot1.add (aroundSibling (-a) (minus p pivot1))
  rz 0 (-1) (minus z shift1)
def worldSibling (a : Float) (p : Point) : Point := worldBase (localSibling a p)
def unPartB (a : Float) (p : Point) : Point :=
  unMountLocal (unFixtureLocal (unLocalSibling a (unWorldBase p)))

def requireLink (p : ModelPose) (id : LinkId) : IO LinkPose :=
  match p.link? id with
  | some l => pure l
  | none => throw (IO.userError "Missing evaluated link")

def requireAnchor (p : ModelPose) (id : AnchorId) : IO AnchorPose :=
  match p.anchor? id with
  | some a => pure a
  | none => throw (IO.userError "Missing evaluated anchor")

def verifyLink (p : ModelPose) (l : Link) (incoming : Option JointId)
    (expected : Point → Point) : IO Unit := do
  let p ← requireLink p l.id
  check (p.link.id == l.id && p.link.name == l.name && decide (p.link.source = l.source) &&
    (p.incoming.map (·.id)) == incoming) "Changed link/joint/source identity"
  verifyFrame p.world expected l.name

def verifyRelative (p : ModelPose) (partWorld partInverse toolWorld : Point → Point) : IO Unit := do
  let r ← unwrap (relativeTool p (fid 1) (fid 2) partFrame)
  check (r.fixture == fid 1 && r.tool == fid 2) "Changed logical anchor identity"
  verifyFrame r.partToWorld partWorld "part→world"
  verifyFrame r.toolToPart (fun q => partInverse (toolWorld q)) "tool-tip→part"
  let expectedTip := partInverse (toolWorld ⟨0,0,0⟩)
  let expectedZ := minus (partInverse (toolWorld ⟨0,0,1⟩)) expectedTip
  check (close r.tip expectedTip && close r.axis expectedZ)
    "Independent tip/axis reconstruction failed"

def verifyAssets (p : ModelPose) (moving : Point → Point) (movingLink : LinkId) : IO Unit := do
  let [a,b] := p.assets | throw (IO.userError "Asset occurrence count changed")
  check (a.attachment.id == aid 1 && b.attachment.id == aid 2 &&
      a.attachment.link == lid 0 && b.attachment.link == movingLink &&
      a.attachment.asset == sharedAsset && b.attachment.asset == sharedAsset &&
      decide (a.attachment.source = none) && decide (b.attachment.source = some (source 22)))
    "Asset instance/link/source identity changed or unobserved source fabricated"
  verifyFrame a.world (fun q => worldBase (q.add baseAssetShift)) "base mesh"
  verifyFrame b.world (fun q => moving ((rz 0 (-1) q).add plateAssetShift)) "moving mesh"

def sameLinkFrame (p q : ModelPose) (id : LinkId) : IO Bool := do
  let a ← requireLink p id
  let b ← requireLink q id
  pure (exactFrame a.world b.world)

def nestedFixtureTest : IO Unit := do
  let prepared ← unwrap (prepare modelA)
  let p ← unwrap (evaluate prepared (stateA 0.7 (-0.9)))
  let a := 0.7-zero1
  let b := (-0.9)-zero2
  check (p.links.size == 4 && p.anchors.length == 2) "Link/anchor count"
  verifyLink p baseLink none worldBase
  verifyLink p outerLink (some (jid 1)) (worldOuter a)
  verifyLink p plateLink (some (jid 2)) (worldPlate a b)
  verifyLink p toolLink (some (jid 3)) (worldTool 0)
  let outer ← requireLink p (lid 1)
  let plate ← requireLink p (lid 2)
  check (decide ((outer.incoming.bind (·.source)) = some (source 11)) &&
      decide ((plate.incoming.bind (·.source)) = none))
    "Changed observed joint source or fabricated absent source"
  let fixture ← requireAnchor p (fid 1)
  let tip ← requireAnchor p (fid 2)
  check (fixture.anchor.link == lid 2 && tip.anchor.link == lid 3 &&
      decide (fixture.anchor.source = some (source 31)) && decide (tip.anchor.source = none))
    "Changed anchor attachment/source"
  verifyFrame fixture.world (fun q => worldPlate a b (fixtureLocal q)) "fixture anchor"
  verifyFrame tip.world (fun q => worldTool 0 (toolTipLocal q)) "tool-tip anchor"
  verifyAssets p (worldPlate a b) (lid 2)
  verifyRelative p (fun q => worldPlate a b (fixtureLocal (mountLocal q)))
    (unPartA a b) (fun q => worldTool 0 (toolTipLocal q))
  let other ← unwrap (evaluate prepared (stateA (-0.4) 0.8))
  for id in [lid 0,lid 3] do
    check (← sameLinkFrame p other id) "Unrelated fixed tool/base changed under rotary edit"
  let samePlate ← sameLinkFrame p other (lid 2)
  check (!samePlate) "Nested rotary edit did not move fixture"
  verifyRelative other
    (fun q => worldPlate ((-0.4)-zero1) (0.8-zero2) (fixtureLocal (mountLocal q)))
    (unPartA ((-0.4)-zero1) (0.8-zero2)) (fun q => worldTool 0 (toolTipLocal q))
  let atZero ← unwrap (evaluate prepared (stateA zero1 zero2))
  let outerZero ← requireLink atZero (lid 1)
  let plateZero ← requireLink atZero (lid 2)
  check (exactFrame outerZero.world (compose baseFrame frame1) &&
      exactFrame plateZero.world (compose (compose baseFrame frame1) frame2))
    "Declared zero state did not retain exact edge reference frames"
  let reorderedModel := {modelA with links := modelA.links.reverse, edges := modelA.edges.reverse}
  let reordered ← unwrap (prepare reorderedModel)
  let same ← unwrap (evaluate reordered (stateA 0.7 (-0.9)).reverse)
  for l in modelA.links do
    check (← sameLinkFrame p same l.id) "Roster ordering changed per-ID world transform"
  IO.println "Nested two-revolute fixture: independent full frames and part-tip/axis reconstruction; fixed sibling, zero, reordered IDs, assets and anchors exact."
  -- Imported assemblies commonly repeat descriptive names. All four
  -- rosters intentionally repeat labels, without changing a single ID.
  let repeatedLinks := modelA.links.map (fun l => {l with name := "same link"})
  let repeatedEdges := modelA.edges.map (fun e => {e with name := "same joint"})
  let repeatedAssets := modelA.attachments.map (fun a => {a with name := "same attachment"})
  let repeatedAnchors := modelA.anchors.map (fun a => {a with name := "same anchor"})
  let repeatedModel := { modelA with links := repeatedLinks, edges := repeatedEdges, attachments := repeatedAssets, anchors := repeatedAnchors }
  let repeatedPrepared ← unwrap (prepare repeatedModel)
  let repeated ← unwrap (evaluate repeatedPrepared (stateA 0.7 (-0.9)))
  for l in modelA.links do
    let original ← requireLink p l.id
    let actual ← requireLink repeated l.id
    check (actual.link.name == "same link" && actual.link.id == l.id &&
        decide (actual.link.source = l.source) &&
        (actual.incoming.map (·.id)) == (original.incoming.map (·.id)) &&
        (actual.incoming.map (·.parent)) == (original.incoming.map (·.parent)) &&
        (actual.incoming.map (·.child)) == (original.incoming.map (·.child)) &&
        decide ((actual.incoming.bind (·.source)) = (original.incoming.bind (·.source))) &&
        exactFrame actual.world original.world)
      "Repeated labels changed exact link/joint identity or frame"
    if let some e := actual.incoming then
      check (e.name == "same joint") "Repeated joint label lost"
  let r1 ← requireLink repeated (lid 1)
  let r2 ← requireLink repeated (lid 2)
  check (!exactFrame r1.world r2.world) "Identical link labels merged distinct frames"
  let [pa,pb] := p.assets | throw (IO.userError "Missing original asset instances")
  let [ra,rb] := repeated.assets | throw (IO.userError "Repeated asset labels merged occurrences")
  check (ra.attachment.id == aid 1 && rb.attachment.id == aid 2 &&
      ra.attachment.link == lid 0 && rb.attachment.link == lid 2 &&
      ra.attachment.name == "same attachment" && rb.attachment.name == "same attachment" &&
      ra.attachment.asset == pa.attachment.asset && rb.attachment.asset == pb.attachment.asset &&
      decide (ra.attachment.source = pa.attachment.source) &&
      decide (rb.attachment.source = pb.attachment.source) &&
      exactFrame ra.world pa.world && exactFrame rb.world pb.world &&
      !exactFrame ra.world rb.world)
    "Repeated attachment labels changed exact identities or distinct frames"
  let rf ← requireAnchor repeated (fid 1)
  let rt ← requireAnchor repeated (fid 2)
  check (rf.anchor.id == fid 1 && rt.anchor.id == fid 2 &&
      rf.anchor.name == "same anchor" && rt.anchor.name == "same anchor" &&
      rf.anchor.link == fixture.anchor.link && rt.anchor.link == tip.anchor.link &&
      rf.anchor.role == .fixtureDatum && rt.anchor.role == .toolTip &&
      decide (rf.anchor.source = fixture.anchor.source) && decide (rt.anchor.source = tip.anchor.source) &&
      exactFrame rf.world fixture.world && exactFrame rt.world tip.world &&
      !exactFrame rf.world rt.world)
    "Repeated anchor labels changed exact logical roles or distinct frames"
  verifyRelative repeated (fun q => worldPlate a b (fixtureLocal (mountLocal q)))
    (unPartA a b) (fun q => worldTool 0 (toolTipLocal q))
  IO.println "Repeated link/joint/attachment/anchor labels kept exact IDs, distinct frames and relative query; no name fallback."


def siblingTest : IO Unit := do
  let prepared ← unwrap (prepare modelB)
  let p ← unwrap (evaluate prepared (stateB 0.7 7.5))
  let a := 0.7-zero1
  let d := 7.5-zeroTool
  verifyLink p outerLink (some (jid 1)) (worldSibling a)
  verifyLink p toolLink (some (jid 3)) (worldTool d)
  verifyRelative p (fun q => worldSibling a (fixtureLocal (mountLocal q)))
    (unPartB a) (fun q => worldTool d (toolTipLocal q))
  verifyAssets p (worldSibling a) (lid 1)
  let toolEdit ← unwrap (evaluate prepared (stateB 0.7 2.0))
  check (← sameLinkFrame p toolEdit (lid 1)) "Tool slide changed independent fixture"
  let sameEditedTool ← sameLinkFrame p toolEdit (lid 3)
  check (!sameEditedTool) "Prismatic tool did not move"
  verifyRelative toolEdit (fun q => worldSibling a (fixtureLocal (mountLocal q)))
    (unPartB a) (fun q => worldTool (2.0-zeroTool) (toolTipLocal q))
  let fixtureEdit ← unwrap (evaluate prepared (stateB (-0.1) 7.5))
  check (← sameLinkFrame p fixtureEdit (lid 3)) "Fixture rotation changed independent tool"
  let sameEditedFixture ← sameLinkFrame p fixtureEdit (lid 1)
  check (!sameEditedFixture) "Rotary fixture did not move"
  verifyRelative fixtureEdit
    (fun q => worldSibling ((-0.1)-zero1) (fixtureLocal (mountLocal q)))
    (unPartB ((-0.1)-zero1)) (fun q => worldTool d (toolTipLocal q))
  for q in [0,zeroTool,10] do
    let state ← unwrap (evaluate prepared (stateB zero1 q))
    verifyLink state toolLink (some (jid 3)) (worldTool (q-zeroTool))
    if q == zeroTool then
      let tool ← requireLink state (lid 3)
      check (exactFrame tool.world (compose baseFrame toolFrame))
        "Declared prismatic zero did not retain reference frame"
  let original ← unwrap (relativeTool p (fid 1) (fid 2) partFrame)
  let newShift := partShift.add ⟨0.5,-1.2,0.3⟩
  let remountFrame := {partFrame with origin := newShift}
  let remount ← unwrap (relativeTool p (fid 1) (fid 2) remountFrame)
  let unMountNew := fun q => rx 0.6 (-0.8) (minus q newShift)
  let unPartNew := fun q => unMountNew (unFixtureLocal (unLocalSibling a (unWorldBase q)))
  verifyFrame remount.toolToPart (fun q => unPartNew (worldTool d (toolTipLocal q)))
    "explicit part remount relative query"
  check (!close original.tip remount.tip) "Explicit part remount did not affect relative tip"
  IO.println "Sibling revolute/prismatic: independent scalar forward/inverse, exact unaffected branch, closed range/zero and explicit remount."

def chain (count : Nat) : Model :=
  let links := (List.range count).map (fun n => (⟨lid n,s!"link {n}",none⟩ : Link))
  let edges := (List.range (count-1)).map (fun n =>
    (⟨jid n,s!"edge {n}",lid n,lid (n+1),identity ⟨0,0,0⟩,.fixed,none⟩ : Edge))
  ⟨lid 0,identity ⟨0,0,0⟩,links,edges,[],[],[]⟩

def negativeTest : IO Unit := do
  let pA ← unwrap (prepare modelA)
  let pB ← unwrap (prepare modelB)
  expectError (prepare (chain 129)) "Kinematic roster exceeds bounds or is empty"
  expectError (prepare {modelA with attachments := List.replicate 257 baseAsset})
    "Kinematic roster exceeds bounds or is empty"
  expectError (prepare (chain 34)) "Kinematic tree exceeds depth bound"
  expectError (prepare { modelA with links := [baseLink,outerLink,outerLink,toolLink] })
    "Duplicate link identity or invalid display name"
  expectError (prepare { modelA with links := [baseLink,outerLink,
    {plateLink with name := ""},toolLink] }) "Duplicate link identity or invalid display name"
  expectError (prepare { modelA with edges := [edge1,{edge2 with id := edge1.id},fixedTool] })
    "Duplicate or ambiguous joint/child identity or invalid display name"
  expectError (prepare { modelA with edges := [edge1,{edge2 with child := edge1.child},fixedTool] })
    "Duplicate or ambiguous joint/child identity or invalid display name"
  expectError (prepare { modelA with root := lid 17 }) "Missing declared root link"
  expectError (prepare { modelA with edges := [edge1,edge2] })
    "Every nonroot link requires one incoming joint"
  expectError (prepare { modelA with edges := [{edge1 with parent := lid 99},edge2,fixedTool] })
    "Invalid joint parent/child relationship"
  expectError (prepare { modelA with edges := [{edge1 with parent := lid 1},edge2,fixedTool] })
    "Invalid joint parent/child relationship"
  expectError (prepare { modelA with edges := [{edge1 with parent := lid 2},edge2,fixedTool] })
    "Disconnected or cyclic kinematic tree"
  let reflected := { frame1 with x := frame1.x.scale (-1) }
  expectError (prepare { modelA with rootToWorld := reflected }) "Invalid root reference frame"
  expectError (prepare { modelA with edges := [{edge1 with zeroFrame := reflected},edge2,fixedTool] })
    "Invalid joint reference frame/axis/pivot/range"
  let invalidAxis := { edge1 with kind := .revolute ⟨0,2,0⟩ pivot1 ⟨-1.5,zero1,1.5⟩ }
  expectError (prepare { modelA with edges := [invalidAxis,edge2,fixedTool] })
    "Invalid joint reference frame/axis/pivot/range"
  let invalidPivot := { edge1 with kind := .revolute ⟨0,1,0⟩ ⟨0/0,0,0⟩ ⟨-1.5,zero1,1.5⟩ }
  expectError (prepare { modelA with edges := [invalidPivot,edge2,fixedTool] })
    "Invalid joint reference frame/axis/pivot/range"
  let inverted := { edge1 with kind := .revolute ⟨0,1,0⟩ pivot1 ⟨1.5,zero1,-1.5⟩ }
  expectError (prepare { modelA with edges := [inverted,edge2,fixedTool] })
    "Invalid joint reference frame/axis/pivot/range"
  let wrongZero := { slideTool with kind := .prismatic ⟨0.6,0.8,0⟩ ⟨0,11,10⟩ }
  expectError (prepare { modelB with edges := [edge1,wrongZero] })
    "Invalid joint reference frame/axis/pivot/range"
  expectError (prepare { modelA with assets := [⟨sharedAsset,.inches⟩] })
    "Invalid/ambiguous asset identity or non-mm asset"
  expectError (prepare { modelA with assets := [⟨sharedAsset,.millimetres⟩,⟨sharedAsset,.millimetres⟩] })
    "Invalid/ambiguous asset identity or non-mm asset"
  expectError (prepare { modelA with attachments := [baseAsset,baseAsset] })
    "Duplicate attachment identity or invalid display name"
  expectError (prepare { modelA with anchors := [fixtureAnchor,fixtureAnchor] })
    "Duplicate anchor identity or invalid display name"
  expectError (prepare { modelA with assets := [] })
    "Unknown asset/link or invalid asset attachment frame"
  expectError (prepare { modelA with attachments := [{baseAsset with link := lid 999}] })
    "Unknown asset/link or invalid asset attachment frame"
  expectError (prepare { modelA with anchors := [{fixtureAnchor with anchorToLink := reflected}] })
    "Unknown anchor link or invalid anchor frame"
  expectError (evaluate pA []) "State requires exactly one coordinate per moving joint"
  expectError (evaluate pA [⟨jid 1,.radians 0⟩,⟨jid 1,.radians 0⟩])
    "State requires exactly one coordinate per moving joint"
  expectError (evaluate pA [⟨jid 1,.radians 0⟩,⟨jid 3,.radians 0⟩])
    "State requires exactly one coordinate per moving joint"
  expectError (evaluate pA [⟨jid 1,.radians 0⟩,⟨jid 99,.radians 0⟩])
    "State requires exactly one coordinate per moving joint"
  expectError (evaluate pB [⟨jid 1,.radians 0⟩,⟨jid 3,.radians 0⟩])
    "Missing or wrong-unit joint coordinate"
  expectError (evaluate pA (stateA (0/0) 0)) "Revolute coordinate nonfinite or outside declared range"
  expectError (evaluate pA (stateA 0 (0.2+6.283185307179586)))
    "Revolute coordinate nonfinite or outside declared range"
  expectError (evaluate pB (stateB 0 11)) "Prismatic coordinate nonfinite or outside declared range"
  expectError (evaluate pB (stateB 0 (0/0))) "Prismatic coordinate nonfinite or outside declared range"
  let farRoot := identity ⟨1000000,0,0⟩
  let farEdge : Edge := ⟨jid 1,"far",lid 0,lid 1,identity ⟨5,0,0⟩,.fixed,none⟩
  let farModel : Model := ⟨lid 0,farRoot,[baseLink,outerLink],[farEdge],[],[],[]⟩
  let farPrepared ← unwrap (prepare farModel)
  expectError (evaluate farPrepared []) "Composed link exceeded rigid numeric domain"
  let farAsset := { baseAsset with assetToLink := identity ⟨5,0,0⟩ }
  let one : Model := ⟨lid 0,farRoot,[baseLink],[],[⟨sharedAsset,.millimetres⟩],[farAsset],[]⟩
  let onePrepared ← unwrap (prepare one)
  expectError (evaluate onePrepared []) "Composed asset exceeded rigid numeric domain"
  let pose ← unwrap (evaluate pA (stateA 0 0))
  expectError (relativeTool pose (fid 7) (fid 2) partFrame) "Missing fixture anchor"
  expectError (relativeTool pose (fid 2) (fid 1) partFrame) "Incorrect fixture/tool anchor roles"
  expectError (relativeTool pose (fid 1) (fid 2) reflected) "Invalid part mount frame"
  IO.println "Rejected invalid tree/identity/depth/budget/frames/axes/pivots/ranges/assets/anchors/state/units/wrap/overflow; no partial pose."

def run : IO Unit := do
  nestedFixtureTest
  siblingTest
  negativeTest

end Progred.MachineKinematicsChecks

def main : IO Unit := Progred.MachineKinematicsChecks.run
