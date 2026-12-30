import Progred.IndexedGeometry

/-! Pure bounded forward kinematics for a mathematical mechanism. Geometry
assets and logical anchors are explicit link-local attachments. This model
does NOT calibrate a real machine, infer joints from meshes, plan motions,
check collisions, or emit controller output. -/
namespace Progred.MachineKinematics
open Progred CAD
abbrev Frame := IndexedGeometry.Frame

structure LinkId where
  cell : CellId
  deriving BEq, DecidableEq
structure JointId where
  cell : CellId
  deriving BEq, DecidableEq
structure AttachmentId where
  cell : CellId
  deriving BEq, DecidableEq
structure AnchorId where
  cell : CellId
  deriving BEq, DecidableEq
structure AssetId where
  key : String
  deriving BEq, DecidableEq

/-- Map B-local coordinates through A into its target frame. Frame always
uses basis columns and translation, with no scaling/reflection. -/
def compose (a b : Frame) : Frame :=
  ⟨a.rotate b.x,a.rotate b.y,a.rotate b.z,a.point b.origin⟩

theorem compose_origin (a b : Frame) : (compose a b).origin = a.point b.origin := rfl

theorem compose_basis (a b : Frame) :
    (compose a b).x = a.rotate b.x ∧ (compose a b).y = a.rotate b.y ∧
      (compose a b).z = a.rotate b.z := ⟨rfl,rfl,rfl⟩

/-- Transpose of a checked near-orthonormal basis. This is an approximate
Float inverse, not a claim of exact real arithmetic. -/
def inverse (f : Frame) : Frame :=
  ⟨⟨f.x.x,f.y.x,f.z.x⟩,⟨f.x.y,f.y.y,f.z.y⟩,⟨f.x.z,f.y.z,f.z.z⟩,
    (f.unrotate f.origin).scale (-1)⟩

structure Range where
  lower : Float
  zero : Float
  upper : Float

def Range.valid (r : Range) (bound : Float) : Bool :=
  [r.lower,r.zero,r.upper].all (fun x => finite x && decide (x.abs <= bound)) &&
    decide (r.lower <= r.zero) && decide (r.zero <= r.upper)

def Range.contains (r : Range) (q : Float) : Bool :=
  finite q && decide (r.lower <= q) && decide (q <= r.upper)

inductive JointKind where
  | fixed
  | prismatic (axis : Point) (rangeMM : Range)
  | revolute (axis pivot : Point) (rangeRad : Range)

def JointKind.movable : JointKind → Bool
  | .fixed => false
  | _ => true

def JointKind.valid : JointKind → Bool
  | .fixed => true
  | .prismatic axis range => unitDirection axis && range.valid CAD.IdealSweep.coordinateLimit
  | .revolute axis pivot range =>
    unitDirection axis && CAD.IdealSweep.boundedPoint pivot && range.valid 1024

inductive Coordinate where
  | millimetres (q : Float)
  | radians (q : Float)

structure JointValue where
  joint : JointId
  coordinate : Coordinate

structure Link where
  id : LinkId
  name : String
  source : Option Location := none

/-- zeroFrame maps CHILD-local to PARENT-local at declared q0. Unit axis
and pivot point are in PARENT-local coordinates. Signed q and right-handed
math convention are explicit model values, not a real controller sign. -/
structure Edge where
  id : JointId
  name : String
  parent : LinkId
  child : LinkId
  zeroFrame : Frame
  kind : JointKind
  source : Option Location := none

structure Asset where
  id : AssetId
  units : IndexedGeometry.Units

structure Attachment where
  id : AttachmentId
  name : String
  link : LinkId
  asset : AssetId
  assetToLink : Frame
  source : Option Location := none

inductive AnchorRole where
  | fixtureDatum | toolTip | other
  deriving BEq, DecidableEq

structure Anchor where
  id : AnchorId
  name : String
  role : AnchorRole
  link : LinkId
  anchorToLink : Frame
  source : Option Location := none

structure Model where
  root : LinkId
  rootToWorld : Frame
  links : List Link
  edges : List Edge
  assets : List Asset
  attachments : List Attachment
  anchors : List Anchor

/-- Bounded preflight compiles parent indices and traversal order once.
Private construction is a checked mathematical model, not a trust or
physical machine authorization boundary. -/
structure Node where
  link : Link
  incoming : Option Edge
  parentIndex : Option Nat
  depth : Nat

structure CheckedModel where
  private mk ::
  model : Model
  nodes : Array Node

private def uniqueKeys [BEq α] : List α → Bool
  | [] => true
  | x::xs => !xs.contains x && uniqueKeys xs

/-- Labels are bounded presentation metadata and may repeat; only typed
IDs and parent/child references identify entities. -/
private def namesValid (xs : List String) : Bool :=
  xs.all IndexedGeometry.checkedName

private def indexOf (id : LinkId) : List Node → Nat → Option Nat
  | [],_ => none
  | node::nodes,n => if node.link.id == id then some n else indexOf id nodes (n+1)

def prepare (m : Model) : Except String CheckedModel := do
  if m.links.isEmpty || m.links.length > 128 || m.edges.length > 127 ||
      m.assets.length > 256 || m.attachments.length > 256 || m.anchors.length > 256 then
    throw "Kinematic roster exceeds bounds or is empty"
  if !m.rootToWorld.valid then throw "Invalid root reference frame"
  if !uniqueKeys (m.links.map (·.id)) || !namesValid (m.links.map (·.name)) then
    throw "Duplicate link identity or invalid display name"
  if !uniqueKeys (m.edges.map (·.id)) || !namesValid (m.edges.map (·.name)) ||
      !uniqueKeys (m.edges.map (·.child)) then
    throw "Duplicate or ambiguous joint/child identity or invalid display name"
  let some root := m.links.find? (fun l => l.id == m.root)
    | throw "Missing declared root link"
  if m.edges.length + 1 != m.links.length then
    throw "Every nonroot link requires one incoming joint"
  let keys := m.links.map (·.id)
  for e in m.edges do
    if e.parent == e.child || e.child == m.root ||
        !keys.contains e.parent || !keys.contains e.child then
      throw "Invalid joint parent/child relationship"
    if !e.zeroFrame.valid || !e.kind.valid then
      throw "Invalid joint reference frame/axis/pivot/range"
  if !uniqueKeys (m.assets.map (·.id)) ||
      !(m.assets.all (fun a => IndexedGeometry.checkedName a.id.key &&
        a.units == .millimetres)) then
    throw "Invalid/ambiguous asset identity or non-mm asset"
  if !uniqueKeys (m.attachments.map (·.id)) || !namesValid (m.attachments.map (·.name)) then
    throw "Duplicate attachment identity or invalid display name"
  if !uniqueKeys (m.anchors.map (·.id)) || !namesValid (m.anchors.map (·.name)) then
    throw "Duplicate anchor identity or invalid display name"
  let assetKeys := m.assets.map (·.id)
  for a in m.attachments do
    if !keys.contains a.link || !assetKeys.contains a.asset || !a.assetToLink.valid then
      throw "Unknown asset/link or invalid asset attachment frame"
  for a in m.anchors do
    if !keys.contains a.link || !a.anchorToLink.valid then
      throw "Unknown anchor link or invalid anchor frame"
  let mut nodes : List Node := [⟨root,none,none,0⟩]
  for _ in [:128] do
    if nodes.length == m.links.length then break
    let before := nodes.length
    for e in m.edges do
      if (indexOf e.child nodes 0).isNone then
        if let some ix := indexOf e.parent nodes 0 then
          let some parentNode := nodes[ix]? | throw "Internal parent index missing"
          if parentNode.depth >= 32 then throw "Kinematic tree exceeds depth bound"
          let some child := m.links.find? (fun l => l.id == e.child)
            | throw "Missing child link"
          nodes := nodes ++ [⟨child,some e,some ix,parentNode.depth+1⟩]
    if nodes.length == before then throw "Disconnected or cyclic kinematic tree"
  if nodes.length != m.links.length then throw "Incomplete kinematic tree"
  pure ⟨m,nodes.toArray⟩

private def identity (o : Point) : Frame := ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,o⟩

/-- Right-handed Rodrigues rotation in parent-local coordinates. -/
private def rotateAbout (axis p : Point) (c s : Float) : Point :=
  (p.scale c).add ((IndexedGeometry.cross axis p).scale s) |>.add
    (axis.scale (axis.dot p * (1-c)))

private def revoluteMotion (axis pivot : Point) (delta : Float) : Frame :=
  let c := Float.cos delta
  let s := Float.sin delta
  let rotate := fun p => rotateAbout axis p c s
  ⟨rotate ⟨1,0,0⟩,rotate ⟨0,1,0⟩,rotate ⟨0,0,1⟩,
    pivot.add ((rotate pivot).scale (-1))⟩

/-- The explicit zero-branch is selected only after unit/range checks;
it retains the declared zero frame exactly, without trig roundoff. -/
def localMotion (zeroFrame : Frame) (kind : JointKind) (atZero : Bool) (delta : Float) :
    Frame :=
  if atZero then zeroFrame else
  match kind with
  | .fixed => zeroFrame
  | .prismatic axis _ => compose (identity (axis.scale delta)) zeroFrame
  | .revolute axis pivot _ => compose (revoluteMotion axis pivot delta) zeroFrame

theorem localMotion_zero (f : Frame) (kind : JointKind) (delta : Float) :
    localMotion f kind true delta = f := rfl

theorem localMotion_fixed (f : Frame) (flag : Bool) (delta : Float) :
    localMotion f .fixed flag delta = f := by cases flag <;> rfl

private def jointLocal (e : Edge) (q : Option Coordinate) : Except String Frame := do
  let result ← match e.kind,q with
    | .fixed,none => pure e.zeroFrame
    | .prismatic _ r,some (.millimetres q) =>
      if r.contains q then pure (localMotion e.zeroFrame e.kind (q == r.zero) (q-r.zero))
      else throw "Prismatic coordinate nonfinite or outside declared range"
    | .revolute _ _ r,some (.radians q) =>
      if r.contains q then pure (localMotion e.zeroFrame e.kind (q == r.zero) (q-r.zero))
      else throw "Revolute coordinate nonfinite or outside declared range"
    | _,_ => throw "Missing or wrong-unit joint coordinate"
  if !result.valid then throw "Joint local frame exceeded rigid numeric domain"
  pure result

structure LinkPose where
  link : Link
  incoming : Option Edge
  world : Frame

structure AssetPose where
  attachment : Attachment
  world : Frame

structure AnchorPose where
  anchor : Anchor
  world : Frame

structure ModelPose where
  private mk ::
  links : Array LinkPose
  assets : List AssetPose
  anchors : List AnchorPose

def projectAsset (world : Frame) (a : Attachment) : AssetPose :=
  ⟨a,compose world a.assetToLink⟩

theorem projectAsset_retains (world : Frame) (a : Attachment) :
    (projectAsset world a).attachment = a := rfl

def projectAnchor (world : Frame) (a : Anchor) : AnchorPose :=
  ⟨a,compose world a.anchorToLink⟩

theorem projectAnchor_retains (world : Frame) (a : Anchor) :
    (projectAnchor world a).anchor = a := rfl

def ModelPose.link? (p : ModelPose) (id : LinkId) : Option LinkPose :=
  p.links.toList.find? (fun l => l.link.id == id)

def ModelPose.anchor? (p : ModelPose) (id : AnchorId) : Option AnchorPose :=
  p.anchors.find? (fun a => a.anchor.id == id)

def evaluate (prepared : CheckedModel) (state : List JointValue) : Except String ModelPose := do
  let m := prepared.model
  let moving := m.edges.filter (fun e => e.kind.movable)
  let expected := moving.map (·.id)
  if state.length != expected.length || !uniqueKeys (state.map (·.joint)) ||
      !(state.all (fun v => expected.contains v.joint)) then
    throw "State requires exactly one coordinate per moving joint"
  let localFrames ← m.edges.mapM (fun e => do
    let q := (state.find? (fun s => s.joint == e.id)).map (·.coordinate)
    let localFrame ← jointLocal e q
    pure (e.id,localFrame))
  let mut links : Array LinkPose := #[]
  for n in prepared.nodes do
    let world ← match n.incoming,n.parentIndex with
      | none,none => pure m.rootToWorld
      | some e,some ix => do
        let some parent := links[ix]? | throw "Internal unresolved parent"
        let some (_,localFrame) := localFrames.find? (fun p => p.1 == e.id)
          | throw "Internal missing joint transform"
        pure (compose parent.world localFrame)
      | _,_ => throw "Internal invalid root/joint plan"
    if !world.valid then throw "Composed link exceeded rigid numeric domain"
    links := links.push ⟨n.link,n.incoming,world⟩
  let linkList := links.toList
  let linkWorld := fun (id : LinkId) => (linkList.find? (fun l => l.link.id == id)).map (·.world)
  let assets ← m.attachments.mapM (fun a => do
    let some world := linkWorld a.link | throw "Unresolved asset attachment link"
    let p := projectAsset world a
    if !p.world.valid then throw "Composed asset exceeded rigid numeric domain"
    pure p)
  let anchors ← m.anchors.mapM (fun a => do
    let some world := linkWorld a.link | throw "Unresolved anchor link"
    let p := projectAnchor world a
    if !p.world.valid then throw "Composed anchor exceeded rigid numeric domain"
    pure p)
  pure ⟨links,assets,anchors⟩

structure RelativeTool where
  fixture : AnchorId
  tool : AnchorId
  partToWorld : Frame
  toolToPart : Frame

def RelativeTool.tip (r : RelativeTool) : Point := r.toolToPart.origin
def RelativeTool.axis (r : RelativeTool) : Point := r.toolToPart.z

/-- Workpiece mount and tool-tip anchor are separate from geometry assets.
This query reconstructs the current mathematical tip/axis in part coordinates;
it is neither inverse kinematics nor a controller-command calculation. -/
def relativeTool (p : ModelPose) (fixture tool : AnchorId) (partToFixture : Frame) :
    Except String RelativeTool := do
  let some f := p.anchor? fixture | throw "Missing fixture anchor"
  let some t := p.anchor? tool | throw "Missing tool-tip anchor"
  if f.anchor.role != .fixtureDatum || t.anchor.role != .toolTip then
    throw "Incorrect fixture/tool anchor roles"
  if !f.world.valid || !t.world.valid then throw "Invalid fixture/tool world frame"
  if !partToFixture.valid then throw "Invalid part mount frame"
  let partToWorld := compose f.world partToFixture
  if !partToWorld.valid then throw "Composed part exceeded rigid numeric domain"
  let toolToPart := compose (inverse partToWorld) t.world
  if !toolToPart.valid then throw "Relative tool exceeded rigid numeric domain"
  pure ⟨fixture,tool,partToWorld,toolToPart⟩

end Progred.MachineKinematics
