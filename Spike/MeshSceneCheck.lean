import Progred.MeshScene

/-! Focused synthetic visual reference. Expected rectangle masks,
depths and pick IDs independently derived from known rigid frames.
No proprietary geometry, machine configuration, or motion semantics. -/
namespace Progred.MeshSceneChecks
open Progred CAD IndexedGeometry MeshScene

private def check (ok : Bool) (message : String) : IO Unit :=
  if ok then pure () else throw (IO.userError message)

private def demand (x : Except String α) : IO α :=
  match x with
  | .ok a => pure a
  | .error e => throw (IO.userError e)

private def expectError (x : Except String α) (expected : String) : IO Unit :=
  match x with
  | .error actual =>
    check (actual == expected) s!"Expected diagnostic '{expected}', got '{actual}'"
  | .ok _ => throw (IO.userError s!"Expected diagnostic '{expected}', unexpectedly succeeded")

private def identity : IndexedGeometry.Frame :=
  ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩⟩

-- Local 4 × 2 rectangle. Opposite winding on the second face.
private def mesh : MeshInput :=
  ⟨"one-definition",.tessellated,
    #[⟨0,0,0⟩,⟨4,0,0⟩,⟨4,2,0⟩,⟨0,2,0⟩],
    #[⟨0,1,2⟩,⟨3,2,0⟩]⟩

private def root : Occurrence :=
  ⟨"root","Root",none,none,⟨⟨0,1,0⟩,⟨-1,0,0⟩,⟨0,0,1⟩,⟨10,20,0⟩⟩,0⟩

-- Parent +90° around Z and translation. A world origin (1,-2,3),
-- x→+Y, y→−X; world rectangle x[-1,1], y[-2,2], depth 3.
private def insertA : Occurrence :=
  ⟨"alpha","Same display label",some "root",some "one-definition",
    { identity with origin := ⟨-22,9,3⟩ },0xff0000⟩

-- Parent +90° composed with B local half turn: world origin (-1,2,1),
-- x→−Y, y→+X. Same rectangle, depth 1, distinct occurrence identity.
private def insertB : Occurrence :=
  ⟨"beta","Same display label",some "root",some "one-definition",
    ⟨⟨-1,0,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩,⟨-18,11,1⟩⟩,0x0000ff⟩

private def cameraFront : Camera := ⟨identity,1,-8,8,8,8⟩
private def cameraBack : Camera :=
  { cameraFront with view := ⟨⟨-1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩,⟨0,0,0⟩⟩ }

private def sceneOf (occurrences : Array Occurrence) (m : MeshInput := mesh) :
    Except String Scene := checkScene "synthetic-asset" #[m] occurrences

private def background : UInt32 := 0x354321

-- At 1px/mm and 8×8 target centered at zero, the known 2×4 symmetric
-- world rectangle occupies exactly x=3,4 and y=2..5.
private def expectedInside (x y : Nat) : Bool :=
  decide (3 ≤ x ∧ x < 5 ∧ 2 ≤ y ∧ y < 6)

private def checkMask (image : Image) (winner : String) (color : UInt32) (depth : Float) :
    IO Unit := do
  check (image.width == 8 && image.height == 8 && image.pixels.size == 64) "Image dimensions"
  for y in [:8] do
    for x in [:8] do
      let some p := image.at? x y | throw (IO.userError "Missing pixel")
      if expectedInside x y then
        check (p.pick == some ⟨"synthetic-asset",winner⟩ &&
          p.color == color && p.depth == some depth) s!"Unexpected visible sample {x},{y}"
      else
        check (p.pick.isNone && p.depth.isNone && p.color == background)
          s!"Unexpected background sample {x},{y}"
  check (image.at? 8 0).isNone "Out-of-bounds pixel"

private def diagonalPoints : Array CAD.Point :=
  #[⟨-1,-1,0⟩,⟨1,-1,0⟩,⟨1,1,0⟩,⟨-1,1,0⟩]

-- Two independent occurrences share a diagonal. Unlike using a single
-- color across both faces, the tests of each alone detect double coverage
-- as well as dropped pixels. Top-left rule puts the diagonal in face A.
private def checkSharedEdge : IO Unit := do
  let a : MeshInput := ⟨"diag-a",.tessellated,diagonalPoints,#[⟨0,1,2⟩]⟩
  let b : MeshInput := ⟨"diag-b",.tessellated,diagonalPoints,#[⟨0,2,3⟩]⟩
  let oa : Occurrence := ⟨"edge-a","A",none,some "diag-a",identity,0x1265f8⟩
  let ob : Occurrence := ⟨"edge-b","B",none,some "diag-b",identity,0xf86512⟩
  let s ← demand (checkScene "square-asset" #[a,b] #[oa,ob])
  let whole ← demand (reference s ["edge-a","edge-b"] cameraFront background)
  let onlyA ← demand (reference s ["edge-a"] cameraFront background)
  let onlyB ← demand (reference s ["edge-b"] cameraFront background)
  let reverse ← demand (checkScene "square-asset" #[b,a] #[ob,oa])
  let other ← demand (reference reverse ["edge-b","edge-a"] cameraFront background)
  check (whole.pixels == other.pixels) "Shared edge order"
  for y in [:8] do
    for x in [:8] do
      let some p := whole.at? x y | throw (IO.userError "Missing whole pixel")
      let some pa := onlyA.at? x y | throw (IO.userError "Missing A pixel")
      let some pb := onlyB.at? x y | throw (IO.userError "Missing B pixel")
      if 3 ≤ x ∧ x < 5 ∧ 3 ≤ y ∧ y < 5 then
        if x+y ≥ 7 then
          check (p.pick == some ⟨"square-asset","edge-a"⟩ && p.depth == some 0 &&
            p == pa && pb.pick.isNone) "Top-left edge belongs to A"
        else
          check (p.pick == some ⟨"square-asset","edge-b"⟩ && p.depth == some 0 &&
            p == pb && pa.pick.isNone) "Interior B"
      else
        check (p.pick.isNone && p.depth.isNone && p.color == background &&
          pa.pick.isNone && pb.pick.isNone) "Unexpected square exterior"

def run : IO Unit := do
  let s ← demand (sceneOf #[root,insertA,insertB])
  check (s.definitions.size == 1 && s.placements.size == 3) "One shared definition, three occurrences"
  let some d := s.definitions[0]? | throw (IO.userError "Missing mesh definition")
  check (d.geometry.key == "one-definition" && d.geometry.points.size == 4 &&
    d.geometry.triangles.size == 2) "Shared geometry counts"
  let some a := s.placements[1]? | throw (IO.userError "Missing A")
  let some b := s.placements[2]? | throw (IO.userError "Missing B")
  check (a.occurrence.key != b.occurrence.key && a.occurrence.label == b.occurrence.label &&
    a.occurrence.mesh == b.occurrence.mesh) "Occurrence IDs distinct from labels/definition"
  check (a.worldFrame.origin == ⟨1,-2,3⟩ && a.worldFrame.point ⟨4,2,0⟩ == ⟨-1,2,3⟩ &&
    b.worldFrame.origin == ⟨-1,2,1⟩ && b.worldFrame.point ⟨4,2,0⟩ == ⟨1,-2,1⟩)
    "Nontrivial parent composition in mm"
  let front ← demand (reference s ["alpha","beta"] cameraFront background)
  checkMask front "alpha" 0xff0000 3
  let behind ← demand (reference s ["alpha","beta"] cameraBack background)
  checkMask behind "beta" 0x0000ff (-1)
  let selected ← demand (reference s ["beta"] cameraFront background)
  checkMask selected "beta" 0x0000ff 1
  let clipped ← demand (reference s ["alpha","beta"] { cameraFront with maxDepth := 2 } background)
  checkMask clipped "beta" 0x0000ff 1
  let reversed ← demand (sceneOf #[root,insertB,insertA])
  let frontReverse ← demand (reference reversed ["beta","alpha"] cameraFront background)
  check (front.pixels == frontReverse.pixels) "Nearer occurrence independent of draw order"
  let tiedB := { insertB with localFrame := { insertB.localFrame with origin := ⟨-18,11,3⟩ } }
  let tied ← demand (sceneOf #[root,insertA,tiedB])
  let tiedReverse ← demand (sceneOf #[root,tiedB,insertA])
  let tie ← demand (reference tied ["alpha","beta"] cameraFront background)
  let tieReverse ← demand (reference tiedReverse ["beta","alpha"] cameraFront background)
  checkMask tie "alpha" 0xff0000 3
  check (tie.pixels == tieReverse.pixels) "Equal depth tie independent of draw order"
  checkSharedEdge

  let uncertain ← demand (sceneOf #[root,insertA,insertB] { mesh with quality := .partialMesh })
  let uncertainImage ← demand (reference uncertain ["alpha"] cameraFront background)
  check (uncertain.quality == .partialMesh && uncertainImage.quality == .partialMesh)
    "Partial visual-only status survives selection"
  let empty ← demand (reference uncertain [] cameraFront background)
  check (empty.quality == .partialMesh && empty.pixels.all (fun p =>
    p.pick.isNone && p.depth.isNone && p.color == background)) "Empty selection retains partial evidence"
  check (s.quality == .tessellated && front.quality == .tessellated) "Tessellated visual status"

  expectError (reference s ["alpha","alpha"] cameraFront) "Duplicate selected occurrence"
  expectError (reference s ["missing"] cameraFront) "Unknown selected occurrence"
  expectError (reference s ["root"] cameraFront) "Selection requires leaf occurrence identity"
  expectError (reference s ["alpha"] { cameraFront with width := 65 }) "Reference image budget"
  expectError (reference s ["alpha"] { cameraFront with pixelsPerMM := 0 }) "Invalid camera scale"
  expectError (reference s ["alpha"] { cameraFront with minDepth := 10 }) "Invalid camera depth interval"
  expectError (sceneOf #[root,insertA,insertA]) "Duplicate occurrence identity"
  expectError (checkScene "synthetic-asset" #[mesh,mesh] #[root,insertA,insertB]) "Duplicate mesh definition identity"
  expectError (sceneOf #[insertA,root,insertB]) "Missing earlier parent"
  expectError (sceneOf #[root,insertA,{ insertB with parent := some "alpha" }]) "A mesh occurrence cannot be a group"
  expectError (sceneOf #[root,{ insertA with mesh := some "unknown" },insertB]) "Unknown mesh reference"
  expectError (sceneOf #[root,{ insertA with parent := some "alpha" },insertB]) "Missing earlier parent"
  let reflected := { insertA with localFrame := { insertA.localFrame with x := ⟨-1,0,0⟩ } }
  expectError (sceneOf #[root,reflected,insertB]) "Invalid occurrence rigid frame"
  expectError (reference s ["alpha"] { cameraFront with view := reflected.localFrame })
    "Invalid camera rigid frame"
  let scaled := { insertA with localFrame := { insertA.localFrame with x := ⟨2,0,0⟩ } }
  expectError (sceneOf #[root,scaled,insertB]) "Invalid occurrence rigid frame"
  expectError (sceneOf #[root,insertA,insertB] { mesh with triangles := #[⟨0,1,7⟩] }) "Mesh triangle index outside definition"
  expectError (sceneOf #[root,insertA,insertB] { mesh with triangles := #[⟨0,0,1⟩] }) "Zero-area mesh triangle"
  let nan : Float := 0/0
  expectError (sceneOf #[root,insertA,insertB] { mesh with points := #[⟨nan,0,0⟩] }) "Invalid mesh point"
  IO.println "Pure visual mesh reference: shared definition, exact distinct picks, parent placement, depth/order/selection, partial status, strict negatives."

end Progred.MeshSceneChecks

def main : IO Unit := Progred.MeshSceneChecks.run
