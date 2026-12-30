import Progred.IndexedGeometry

/-! Small, pure mesh scene and reference raster study. Shared local geometry
has a separate identity from each occurrence and its rigid placement.
All model points use CAD millimetres and IndexedGeometry.Frame (basis
columns, proper rigid rotation and translation); no new frame convention.
This is a bounded visual reference, NOT a machine model, motion planner,
collision/clearance verifier or performant full-model renderer. No I/O,
file paths, device handles, or runtime routing are part of the scene. -/
namespace Progred.MeshScene
open Progred CAD IndexedGeometry

/-- Both states are visual-only proxies. Partial is a strictly weaker
visual result, never promoted by composing it into another scene. -/
inductive VisualQuality where
  | tessellated | partialMesh
  deriving BEq, DecidableEq, Repr

structure Triangle where
  a : Nat
  b : Nat
  c : Nat
  deriving BEq, Repr

structure MeshInput where
  key : String
  quality : VisualQuality
  points : Array CAD.Point
  triangles : Array Triangle

/-- Definition space geometry is retained exactly once. The constructor
is private; renderers may use the checked values, not unchecked input. -/
structure Definition where
  private mk ::
  geometry : MeshInput

private def checkTriangle (ps : Array CAD.Point) (t : Triangle) : Except String Unit := do
  let some a := ps[t.a]? | throw "Mesh triangle index outside definition"
  let some b := ps[t.b]? | throw "Mesh triangle index outside definition"
  let some c := ps[t.c]? | throw "Mesh triangle index outside definition"
  let n := cross (b.add (a.scale (-1))) (c.add (a.scale (-1)))
  let squared := n.dot n
  if !finite squared then throw "Nonfinite mesh triangle area"
  if squared ≤ 0 then throw "Zero-area mesh triangle"
  pure ()

def checkDefinition (m : MeshInput) : Except String Definition := do
  if !checkedName m.key then throw "Invalid mesh definition identity"
  if m.points.isEmpty || m.points.size > 512 ||
      m.triangles.isEmpty || m.triangles.size > 512 then throw "Mesh definition budget"
  if !(m.points.all CAD.IdealSweep.boundedPoint) then throw "Invalid mesh point"
  for t in m.triangles do checkTriangle m.points t
  pure ⟨m⟩

/-- The occurrence key is an opaque exact source identity, never the
display label or the mesh definition key. A parent must be present earlier
in the explicit topological ordering. The root frame is in scene space.
A group has no mesh; a mesh occurrence is a leaf. -/
structure Occurrence where
  key : String
  label : String
  parent : Option String
  mesh : Option String
  localFrame : IndexedGeometry.Frame
  color : UInt32

structure Placement where
  occurrence : Occurrence
  worldFrame : IndexedGeometry.Frame

/-- Parent-to-world composed with child-to-parent, not the other way round.
Keep the existing Frame type, including its proper rigid validation. -/
private def placedFrame (parent child : IndexedGeometry.Frame) : IndexedGeometry.Frame :=
  ⟨parent.rotate child.x,parent.rotate child.y,parent.rotate child.z,parent.point child.origin⟩

/-- Scene owns unique checked definitions and independent placements.
No world-space copy of a shared definition is stored. The scene and its
render outputs cannot be used to establish machine safety. -/
structure Scene where
  private mk ::
  asset : String
  definitions : Array Definition
  placements : Array Placement
  quality : VisualQuality

private def findDefinition (defs : Array Definition) (key : String) : Option Definition :=
  defs.find? (fun d => d.geometry.key == key)

private def findPlacement (ps : Array Placement) (key : String) : Option Placement :=
  ps.find? (fun p => p.occurrence.key == key)

/-- A scene is a single exact asset identity plus all occurrences. The
small budgets bound this reference (including repeatedly instanced mesh
faces), not the eventual native renderer. Visibility is separately
and explicitly chosen for each render, never inferred from source labels. -/
def checkScene (asset : String) (meshes : Array MeshInput) (occurrences : Array Occurrence) :
    Except String Scene := do
  if !checkedName asset then throw "Missing exact asset identity"
  if meshes.isEmpty || meshes.size > 32 || occurrences.isEmpty || occurrences.size > 64 then
    throw "Scene budget"
  if !uniqueNames (meshes.toList.map (·.key)) then throw "Duplicate mesh definition identity"
  if !uniqueNames (occurrences.toList.map (·.key)) then throw "Duplicate occurrence identity"
  let defs ← meshes.mapM checkDefinition
  let mut ps : Array Placement := #[]
  let mut used : List String := []
  let mut triangleBudget : Nat := 0
  for o in occurrences do
    if !checkedName o.key || o.label.length > 128 || o.color > 0xffffff then
      throw "Invalid occurrence metadata"
    if !o.localFrame.valid then throw "Invalid occurrence rigid frame"
    let w ← match o.parent with
      | none => pure o.localFrame
      | some parent => do
        let some p := findPlacement ps parent | throw "Missing earlier parent"
        if p.occurrence.mesh.isSome then throw "A mesh occurrence cannot be a group"
        pure (placedFrame p.worldFrame o.localFrame)
    if !w.valid then throw "Invalid composed occurrence frame"
    if let some key := o.mesh then
      let some d := findDefinition defs key | throw "Unknown mesh reference"
      if !(d.geometry.points.all (fun p => CAD.IdealSweep.boundedPoint (w.point p))) then
        throw "Invalid placed point"
      triangleBudget := triangleBudget + d.geometry.triangles.size
      if triangleBudget > 512 then throw "Instanced triangle budget"
      used := key :: used
    ps := ps.push ⟨o,w⟩
  if !(defs.all (fun d => used.contains d.geometry.key)) then throw "Unreferenced mesh definition"
  let quality := if defs.any (fun d => d.geometry.quality == .partialMesh) then
      VisualQuality.partialMesh else .tessellated
  pure ⟨asset,defs,ps,quality⟩

/-- View frame columns are screen right, screen up, toward camera.
Its origin is the view target, in scene mm. Greater z is closer, and
screen y is down. Scale is an explicit positive pixels-per-mm value
(the caller may keep it fixed during a pose scrub). -/
structure Camera where
  view : IndexedGeometry.Frame
  pixelsPerMM : Float
  minDepth : Float
  maxDepth : Float
  width : Nat
  height : Nat

private def Camera.check (c : Camera) : Except String Unit := do
  if !c.view.valid then throw "Invalid camera rigid frame"
  if !(finite c.pixelsPerMM && decide (c.pixelsPerMM > 0 ∧ c.pixelsPerMM ≤ 1000)) then
    throw "Invalid camera scale"
  if !(finite c.minDepth && finite c.maxDepth && decide (c.minDepth < c.maxDepth)) then
    throw "Invalid camera depth interval"
  if !(decide (c.width > 0 ∧ c.width ≤ 64 ∧ c.height > 0 ∧ c.height ≤ 64)) then
    throw "Reference image budget"
  pure ()

private structure ScreenPoint where
  x : Float
  y : Float
  depth : Float

private def project (cam : Camera) (p : CAD.Point) : Option ScreenPoint := do
  let v := cam.view.unpoint p
  let x := cam.width.toFloat / 2 + v.x * cam.pixelsPerMM
  let y := cam.height.toFloat / 2 - v.y * cam.pixelsPerMM
  if !([x,y,v.z].all finite) ||
      !(decide (x.abs ≤ 1000000 ∧ y.abs ≤ 1000000 ∧ v.z.abs ≤ 1000000)) then none
  else some ⟨x,y,v.z⟩

private structure ProjectedFace where
  occurrence : String
  color : UInt32
  a : ScreenPoint
  b : ScreenPoint
  c : ScreenPoint

private def edge (a b : ScreenPoint) (x y : Float) : Float :=
  (b.x-a.x)*(y-a.y) - (b.y-a.y)*(x-a.x)

/-- In the screen's y-down convention, a positive-area triangle includes
its top and left edges, excludes its bottom and right edges. Shared-edge
and equal-depth choices do not depend on submitted draw order. -/
private def topLeft (a b : ScreenPoint) : Bool :=
  decide (b.y < a.y) || (a.y == b.y && decide (a.x < b.x))

private def insideEdge (a b : ScreenPoint) (v : Float) : Bool :=
  decide (v > 0) || (v == 0 && topLeft a b)

/-- Stable pick identity is the asset plus its occurrence, not its
shared mesh. A future event adapter must bind this to the exact visible
frame generation before accepting a pick; there is no event API here. -/
structure Pick where
  asset : String
  occurrence : String
  deriving BEq, DecidableEq, Repr

structure Pixel where
  color : UInt32
  pick : Option Pick
  depth : Option Float
  deriving BEq, Repr

private def sampleFace (cam : Camera) (x y : Float) (f : ProjectedFace) : Option Float := do
  let a := f.a
  let area := edge a f.b f.c.x f.c.y
  if !finite area || area == 0 then none else
    let b := if area < 0 then f.c else f.b
    let c := if area < 0 then f.b else f.c
    let area := area.abs
    let ea := edge b c x y
    let eb := edge c a x y
    let ec := edge a b x y
    if !(insideEdge b c ea && insideEdge c a eb && insideEdge a b ec) then none
    else
      -- This is orthographic depth: the same barycentric weights as xy.
      let z := (ea*a.depth + eb*b.depth + ec*c.depth)/area
      if finite z && decide (cam.minDepth ≤ z ∧ z ≤ cam.maxDepth) then
        -- Signed zero has exactly one stored depth representation.
        some (if z == 0 then 0 else z)
      else none

private def projectedFaces (scene : Scene) (selected : List String) (camera : Camera) :
    Except String (Array ProjectedFace) := do
  let mut faces : Array ProjectedFace := #[]
  for p in scene.placements do
    if selected.contains p.occurrence.key then
      let some key := p.occurrence.mesh | throw "Selected group is not a mesh occurrence"
      let some d := findDefinition scene.definitions key | throw "Missing checked definition"
      let some points := d.geometry.points.mapM (fun v => project camera (p.worldFrame.point v))
        | throw "Projection outside reference bounds"
      for tri in d.geometry.triangles do
        let some a := points[tri.a]? | throw "Missing checked vertex"
        let some b := points[tri.b]? | throw "Missing checked vertex"
        let some c := points[tri.c]? | throw "Missing checked vertex"
        faces := faces.push ⟨p.occurrence.key,p.occurrence.color,a,b,c⟩
  pure faces

/-- Equal numeric depth breaks ties by the exact occurrence key, not draw
order. Equal-depth faces of the same occurrence have the same unlit color
and pick. No tolerance is used to merge distinct depths. -/
private def wins (old : Pixel) (id : String) (z : Float) : Bool :=
  match old.depth, old.pick with
  | some prior, some pick => decide (z > prior) || (z == prior && decide (id < pick.occurrence))
  | _,_ => true

structure Image where
  width : Nat
  height : Nat
  quality : VisualQuality
  pixels : Array Pixel

def Image.at? (i : Image) (x y : Nat) : Option Pixel :=
  if x < i.width && y < i.height then i.pixels[x+y*i.width]? else none

/-- Deliberately small reference: project per occurrence only once, then
test each triangle at each pixel center. All instances share the same
depth and pick result. At most 512 faces × 4096 pixels; no suitability
claim for full machine assets, GPU speed or physical visibility. -/
def reference (scene : Scene) (selected : List String) (camera : Camera)
    (background : UInt32 := 0) :
    Except String Image := do
  camera.check
  if background > 0xffffff then throw "Invalid reference background"
  if selected.length > scene.placements.size then throw "Selection budget"
  if !uniqueNames selected then throw "Duplicate selected occurrence"
  for key in selected do
    let some p := findPlacement scene.placements key | throw "Unknown selected occurrence"
    if p.occurrence.mesh.isNone then throw "Selection requires leaf occurrence identity"
  let faces ← projectedFaces scene selected camera
  let mut pixels : Array Pixel := #[]
  for y in [:camera.height] do
    for x in [:camera.width] do
      let mut pixel : Pixel := ⟨background,none,none⟩
      for f in faces do
        if let some z := sampleFace camera (x.toFloat+0.5) (y.toFloat+0.5) f then
          if wins pixel f.occurrence z then
            pixel := ⟨f.color,some ⟨scene.asset,f.occurrence⟩,some z⟩
      pixels := pixels.push pixel
  pure ⟨camera.width,camera.height,scene.quality,pixels⟩

end Progred.MeshScene
