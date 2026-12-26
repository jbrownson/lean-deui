import Progred.Slicing
open Progred CAD Additive

def check (b : Bool) (s : String) : IO Unit :=
  unless b do throw (IO.userError s)

def require (x : Except String α) : IO α :=
  match x with | .ok a => pure a | .error e => throw (IO.userError e)

def near (a b : Float) (e : Float := 1e-9) : Bool := (a-b).abs < e

def ring (outer hole : Float) : CAD.Field := fun x y z =>
  let r := Float.sqrt (x*x+y*y)
  max (z.abs-1) (max (r-outer) (hole-r))

def failed (x : Except String α) : Bool :=
  match x with | .error _ => true | _ => false

def main : IO Unit := do
  -- A true sampled junction must not arbitrarily pair incident arms.
  let junction : Crossing := ⟨.vertex 1 1,⟨0,0,0⟩⟩
  let arms : Array Crossing := #[
    ⟨.vertex 0 1,⟨-1,0,0⟩⟩, ⟨.vertex 2 1,⟨1,0,0⟩⟩,
    ⟨.vertex 1 0,⟨0,-1,0⟩⟩, ⟨.vertex 1 2,⟨0,1,0⟩⟩]
  let branch := stitch (arms.map fun a => ⟨junction,a⟩)
  check (branch.branches == 1 && !branch.closed && branch.paths.length == 4 &&
    branch.paths.all (fun p => !p.closed && p.points.length == 2))
      "A four-way sampled branch was arbitrarily joined"
  let f := cuboid 8 6 4
  let grid : PlaneGrid := ⟨-5,5,-5,5,0,80,80⟩
  let samples ← require (samplePlane f grid)
  let edges ← require (contourEdges f samples)
  let s ← require (slice f grid)
  check (s.contours.paths.length == 1 && s.contours.closed &&
    !s.touchesBoundary) "Rectangle contour should close"
  check ((pathSegments s.contours.rows).length == edges.size)
    "Stitching must consume every edge exactly once"
  for p in s.contours.rows.flatten do
    check (p.z == 0 && (near p.x.abs 4 0.0001 || near p.y.abs 3 0.0001))
      "Rectangle contour not on analytic boundary"
  let normalHatch ← require (hatch s ⟨0.5,0,0⟩)
  check (!normalHatch.isEmpty && normalHatch.all (·.length == 2)) "Expected disconnected hatch"
  for r in normalHatch do
    let a := r.head!
    let b := r.getLast!
    check (near a.y b.y && near (a.x-b.x).abs 8 && a.y ≥ -3 && a.y ≤ 3)
      "Rectangle hatch line has wrong span"
    check (near (a.y/0.5) (Float.round (a.y/0.5))) "Hatch is not on declared spacing lattice"
  let diagonal ← require (hatch s ⟨0.4,0.7853981633974483,0.1⟩)
  for r in diagonal do
    let a := r.head!
    let b := r.getLast!
    let across := fun (p : CAD.Point) => (-p.x+p.y)*0.7071067811865476
    let line := (across a-0.1)/0.4
    check (near (across a) (across b) && near line (Float.round line) 1e-7)
      "Rotated/phase-shifted hatch incorrect"
  let round ← require (squareSlice (sphere 4) 5 0 100)
  check (round.contours.paths.length == 1 && round.contours.closed)
    "Circle should be one closed loop"
  for p in round.contours.rows.flatten do
    check (near (Float.sqrt (p.x*p.x+p.y*p.y)) 4 0.02)
      "Interpolated circle exceeded sampled check tolerance"
  let donut ← require (squareSlice (ring 4 2) 5 0 100)
  check (donut.contours.paths.length == 2 && donut.contours.closed)
    "Annulus should have an outer loop and hole"
  let donutHatch ← require (hatch donut ⟨0.5,0,0⟩)
  let middle := donutHatch.filter fun r => near r.head!.y 0
  check (middle.length == 2) "Hole must split a scanline into disconnected intervals"
  for r in donutHatch do
    let a := r.head!
    let b := r.getLast!
    for j in [:21] do
      let p := a.add ((b.add (a.scale (-1))).scale (j.toFloat/20))
      check ((ring 4 2).at p < 0.02) "Hatch crossed an annulus hole or exterior"
  let combined ← require (appendPaths (.ok donut.contours.rows) (.ok donutHatch))
  check ((pathSegments combined).length ==
      (pathSegments donut.contours.rows).length + (pathSegments donutHatch).length)
    "Combining strategies must not invent connectors"
  let clipped ← require (squareSlice (fun x _ _ => x) 4 0 10)
  check (clipped.touchesBoundary && !clipped.contours.closed &&
    failed (hatch clipped ⟨1,0,0⟩)) "Open window must not be silently hatched"
  let occupied ← require (squareSlice (fun _ _ _ => -1) 4 0 10)
  check (occupied.contours.paths.isEmpty && occupied.touchesBoundary &&
    failed (hatch occupied ⟨1,0,0⟩)) "All-inside window is clipped, not empty"
  let empty ← require (squareSlice (fun _ _ _ => 1) 4 0 10)
  check (!empty.touchesBoundary && (← require (hatch empty ⟨1,0,0⟩)).isEmpty)
    "Empty slice should yield no hatch"
  let ambiguous : PlaneGrid := ⟨-1,1,-1,1,0,1,1⟩
  for delta in ([0.1,-0.1,0] : List Float) do
    let saddle : CAD.Field := fun x y _ => x*y+delta
    let sm ← require (samplePlane saddle ambiguous)
    let es ← require (cellEdges saddle sm 0 0)
    check (es.length == 2) "Ambiguous square does not contain two segments"
    let a := es.head!
    check (a.a.id == .horizontal 0 0) "Unexpected saddle starting edge"
    check (a.b.id == if delta > 0 then .vertical 1 0 else .vertical 0 0)
      "Centre-sample ambiguity rule or zero tie changed"
  let badCenter : CAD.Field := fun x y _ => if x == 0 && y == 0 then 0/0 else x*y
  check (failed (slice badCenter ambiguous)) "Nonfinite ambiguous centre accepted"
  check (failed (squareSlice (fun _ _ _ => 0/0) 3 0 4)) "Nonfinite field accepted"
  check (failed (hatch donut ⟨0,0,0⟩) && failed (hatch donut ⟨1,0/0,0⟩))
    "Invalid hatch parameters accepted"
  check (failed (hatch donut ⟨1e-9,0,0⟩)) "Unbounded hatch budget accepted"
  let layers ← require (layerSlabs (-1) 1 0.8)
  check (layers.length == 3 && near layers[0]!.sampleZ (-0.6) &&
    near layers[1]!.lower layers[0]!.upper &&
    near layers[2]!.sampleZ 0.8 && near layers[2]!.upper 1)
    "Layer midpoint/order/truncated final slab incorrect"
  check (failed (layerSlabs 0 1 0) && failed (layerSlabs 0 100 0.001))
    "Invalid layer sequence accepted"
  let disconnected : CAD.Rows := [[⟨-2,0,0⟩,⟨-1,0,0⟩],[⟨1,0,0⟩,⟨2,0,0⟩]]
  check (layerCount (-1) 1 0.8 == 3 && near (layerCenter (-1) 1 0.8 2) 0.8 &&
    (layerCenter (-1) 1 0.8 3).isNaN) "Layer-index projections incorrect"
  let allRows ← require (collectPaths [.ok normalHatch,.ok diagonal,.ok donutHatch])
  check (allRows.length == normalHatch.length+diagonal.length+donutHatch.length)
    "Layer collection flattened row breaks"
  let deposit ← require (depositField disconnected 0.25)
  check (deposit (-1.5) 0 0 < 0 && deposit 0 0 0 > 0 && deposit 0 0 1 > 0)
    "Ideal deposit created a connecting or overextended capsule"
  let paths := disconnected ++ [[⟨-2,-1,0.3⟩,⟨2,1,0.8⟩],[⟨0,0,-0.1⟩]]
  let sweeps ← require (depositedCapsules paths 0.4)
  let heights ← require (depositHeightGrid paths 3 0.4 30)
  for j in [:30] do
    for i in [:30] do
      let x := -3+(i.toFloat+0.5)*6/30
      let y := -3+(j.toFloat+0.5)*6/30
      let reference := depositHeightAt sweeps x y
      let actual := heights[j*30+i]!
      check (match actual,reference with
        | none,none => true | some a,some b => near a b 1e-7 | _,_ => false)
        "Accelerated ideal deposit differs from all-sweep maximum"
  IO.println s!"Rectangle {edges.size} edges, rotated hatch, circle, annulus hole, three ambiguity policies, four-way branch, clipped/empty slices, finite budgets, layer slabs, disconnected ideal deposits and 900 upper-height parity samples checked."
