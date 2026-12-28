import Progred.Slicing
open Progred CAD Additive

/-- info: 'Progred.Additive.validateLayerOrder_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.Additive.validateLayerOrder_exact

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
  -- The explicit policy, rather than the field centre, determines the
  -- pairing in an ambiguous square. Default sampling is unchanged.
  for delta in ([0.1,-0.1,0] : List Float) do
    let saddle : CAD.Field := fun x y _ => x*y+delta
    let sm ← require (samplePlane saddle ambiguous)
    let inside ← require (cellEdgesWith .connectInside saddle sm 0 0)
    let outside ← require (cellEdgesWith .connectOutside saddle sm 0 0)
    let observed ← require (cellEdges saddle sm 0 0)
    let explicit ← require (cellEdgesWith .sampleCenter saddle sm 0 0)
    check (inside != outside && inside[0]!.b.id == .vertical 0 0 &&
      outside[0]!.b.id == .vertical 1 0 && observed == explicit)
      "Explicit saddle pairing or default compatibility failed"
  check (failed (squareSliceWith (sphere 2) 5 0 16 3))
    "Unknown contour selector did not fail"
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
  let review := fun n => (.ok [[⟨0,0,n.toFloat⟩,⟨1,0,n.toFloat⟩]] : CAD.PathAnswer)
  let scheduled ← require (orderedLayerPaths 3 [2,0,2,1] review)
  check ((scheduled.map fun row => row.head!.z) == [2,0,2,1] &&
    (pathSegments scheduled).length == 4)
    "Authored review order, multiplicity or independent path boundary was lost"
  check (failed (orderedLayerPaths 3 [0,3] review) &&
    failed (orderedLayerPaths 3 (List.replicate 17 0) review) &&
    failed (orderedLayerPaths 0 [] review) &&
    (← require (orderedLayerPaths 3 [] review)).isEmpty)
    "Review accepted invalid/cumulative queue or rejected a valid empty queue"
  let excessive := fun _ => (.ok (List.replicate 6000 [⟨0,0,0⟩,⟨1,0,0⟩]) : CAD.PathAnswer)
  check (failed (orderedLayerPaths 3 [0,1] excessive))
    "Combined review row budget was ignored"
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
  let boundaries : List Float := [-3,-2.8,-2,-0.9,0,0.25,1.75,3]
  let custom ← require (layerSlabsFromBoundaries boundaries)
  check (custom.length == 7 && near custom[4]!.sampleZ 0.125 &&
    custom.map (fun s => (s.lower.toBits,s.upper.toBits)) ==
      (boundaries.zip boundaries.tail).map (fun (lo,hi) => (lo.toBits,hi.toBits)))
    "Explicit variable layer boundary sequence was changed"
  check (failed (layerSlabsFromBoundaries [0,1,0]) &&
    failed (layerSlabsFromBoundaries [0,0,1]) &&
    failed (layerSlabsFromBoundaries [0,1/0]) &&
    failed (layerSlabsFromBoundaries [1e16,1e16+2]) &&
    failed (layerSlabsFromBoundaries (List.replicate 514 0)))
    "Invalid or precision-collapsed variable layer sequence accepted"
  let isoLevels : List Float := [0,-0.1,-0.4,-0.1]
  for policy in [:3] do
    let shared ← require (squareSliceLevels (ring 4 2) 5 0 100 policy isoLevels)
    check (shared.map (fun s => s.level.toBits) == isoLevels.map Float.toBits)
      "Field level order or multiplicity changed"
    for (s,l) in shared.zip isoLevels do
      let direct ← require (squareSliceWith (fun x y z => ring 4 2 x y z-l) 5 0 100 policy)
      let bits := fun (r : Slice) => r.contours.paths.map fun c =>
        (c.closed,c.points.map fun p => (p.x.toBits,p.y.toBits,p.z.toBits))
      check (s.sample.touchesBoundary == direct.touchesBoundary &&
        s.sample.contours.branches == direct.contours.branches && bits s.sample == bits direct)
        "Shared level slice differs from separate actual shifted-field samples"
      check (s.sample.contours.paths.length == 2 && s.sample.contours.closed)
        "Shared annulus level lost a contour"
    let all ← require (levelContours (.ok shared))
    check (all.length == 8 && failed (levelSliceAt (.ok shared) 4))
      "Level contour order or selected-index guard failed"
  check (failed (squareSliceLevels (ring 4 2) 5 0 100 0 [0/0]) &&
    failed (squareSliceLevels (ring 4 2) 5 0 100 0 (List.replicate 17 0)) &&
    failed (squareSliceLevels (fun _ _ _ => 1e308) 5 0 10 0 [-1e308]) &&
    failed (sampleScheduledLevels (ring 4 2) 5 100 0 (.ok custom) 7 isoLevels) &&
    (← require (squareSliceLevels (ring 4 2) 5 0 100 0 [])).isEmpty)
    "Invalid or unbounded isovalue sequence accepted"
  let checker : CAD.Field := fun x y _ =>
    if x.round.toInt64.toInt % 2 == y.round.toInt64.toInt % 2 then -1 else 1
  let dense := squareSliceLevels checker 32 0 64 1 (List.replicate 16 0)
  check (match dense with
    | .error message => message.contains "Contour level sequence exceeded"
    | _ => false) "Cumulative contour-level retention budget was ignored"
  let strategy ← require (makeLayerStrategy [0,-0.2,-0.45] 1 0.75 1.1 0.15 96 1)
  check (strategy.levels.map Float.toBits == ([0,-0.2,-0.45] : List Float).map Float.toBits &&
    strategy.hatchIndex == 1 && strategy.hatch.spacing.toBits == (0.75 : Float).toBits &&
    strategy.hatch.angle.toBits == (1.1 : Float).toBits && strategy.hatch.phase.toBits == (0.15 : Float).toBits &&
    strategy.intervals == 96 && strategy.policy == .connectInside)
    "Per-layer strategy changed an authored parameter"
  for result in [makeLayerStrategy [] 0 1 0 0 32 0,
    makeLayerStrategy [0/0] 0 1 0 0 32 0,
    makeLayerStrategy (List.replicate 17 0) 0 1 0 0 32 0,
    makeLayerStrategy [0] 1 1 0 0 32 0,
    makeLayerStrategy [0] 0 0 0 0 32 0,
    makeLayerStrategy [0] 0 1 (1/0) 0 32 0,
    makeLayerStrategy [0] 0 1 0 (0/0) 32 0,
    makeLayerStrategy [0] 0 1 0 0 0 0,
    makeLayerStrategy [0] 0 1 0 0 257 0,
    makeLayerStrategy [0] 0 1 0 0 32 3] do
    check (failed result) "Invalid authored layer strategy accepted"
  check (failed (observeLayer (ring 4 2) 5 (.ok custom) 0 (.ok {strategy with hatchIndex := 3})) &&
    failed (observeLayer (ring 4 2) 5 (.ok custom) 7 (.ok strategy)) &&
    failed (observeLayer (ring 4 2) 5 (.ok [⟨0,1,1⟩]) 0 (.ok strategy)))
    "Invalid direct strategy, layer selection or slab accepted"
  for i in [:2] do
    let s ← require (makeLayerStrategy [0,-0.2,-0.45] 1 (if i == 0 then 1.2 else 0.75)
      (if i == 0 then 0 else 1.1) (if i == 0 then 0.2 else 0.35) 96 1)
    let observation ← require (observeLayer (ring 4 2) 5 (.ok custom) i (.ok s))
    let reference ← s.levels.mapM fun level =>
      require (squareSliceWith (fun x y z => ring 4 2 x y z-level) 5 custom[i]!.sampleZ 96 1)
    let filling ← require (hatch reference[1]! s.hatch)
    let paths ← require (observedLayerPaths (.ok observation))
    let bits := fun (rows : CAD.Rows) => rows.map (List.map fun p => (p.x.toBits,p.y.toBits,p.z.toBits))
    check (bits paths == bits (reference.flatMap (·.contours.rows) ++ filling)
      && observation.slab.sampleZ.toBits == custom[i]!.sampleZ.toBits)
      "Observed layer paths differ from independent contour/hatch and slab reference"
  let clippedObservation ← require (observeLayer (fun x _ _ => x) 5 (.ok custom) 0 (.ok strategy))
  check (!clippedObservation.levels.isEmpty && failed clippedObservation.hatchPaths &&
    failed (observedLayerPaths (.ok clippedObservation)))
    "Open/clipped observation was hidden or manufactured hatch paths"
  check (!(← require (observedContourPaths (.ok clippedObservation))).isEmpty &&
    failed (observedHatchPaths (.ok clippedObservation)))
    "A failed hatch erased independently observed open contours"
  let plane ← require (layerSlabsFromBoundaries [-0.2,0.2])
  let leftLimit : Float := -0.5
  let rightLimit : Float := 0.5
  let regionLevel : Float := -0.1
  let leftStrategy ← require (makeLayerStrategy [0] 0 0.7 0 0.15 96 0)
  let rightStrategy ← require (makeLayerStrategy [0] 0 1.1 1.2 0.25 96 0)
  let rectangleField : CAD.Field := fun x y _ => max (x.abs-3) (y.abs-2)
  for f in [rectangleField,ring 4 2] do
    let outerLevels ← require (squareSliceLevels f 5 0 96 0 [0,-0.1])
    let outer ← require (levelContours (.ok outerLevels))
    let leftField : CAD.Field := fun x y z => max (f x y z-regionLevel) (x-leftLimit)
    let rightField : CAD.Field := fun x y z => max (f x y z-regionLevel) (rightLimit-x)
    let leftObs ← require (observeLayer leftField 5 (.ok plane) 0 (.ok leftStrategy))
    let rightObs ← require (observeLayer rightField 5 (.ok plane) 0 (.ok rightStrategy))
    let leftPaths ← require (observedHatchPaths (.ok leftObs))
    let rightPaths ← require (observedHatchPaths (.ok rightObs))
    let leftRef ← require (squareSliceWith leftField 5 0 96 0)
    let rightRef ← require (squareSliceWith rightField 5 0 96 0)
    let leftHatch ← require (hatch leftRef leftStrategy.hatch)
    let rightHatch ← require (hatch rightRef rightStrategy.hatch)
    let bits := fun (rows : CAD.Rows) => rows.map (List.map fun p => (p.x.toBits,p.y.toBits,p.z.toBits))
    check (!leftPaths.isEmpty && !rightPaths.isEmpty && bits leftPaths == bits leftHatch &&
      bits rightPaths == bits rightHatch)
      "Independent masked region hatch reference differs"
    check (leftPaths.all (fun row => row.all (fun p => p.x ≤ leftLimit+1e-10)) &&
      rightPaths.all (fun row => row.all (fun p => p.x ≥ rightLimit-1e-10)))
      "Masked region hatch crossed the intentional geometric gap"
    let observedLeftContours ← require (observedContourPaths (.ok leftObs))
    check (bits observedLeftContours == bits leftRef.contours.rows &&
      bits (← require (observedLayerPaths (.ok leftObs))) == bits (observedLeftContours ++ leftPaths))
      "Separate observed components or their ordered composition changed rows"
    let groups ← require (checkedPlanarGroups 5 [.ok outer,.ok leftPaths,.ok rightPaths])
    let forward ← require (collectPaths [.ok outer,.ok leftPaths,.ok rightPaths])
    let reverse ← require (collectPaths [.ok outer,.ok rightPaths,.ok leftPaths])
    check (groups.map bits == [outer,leftPaths,rightPaths].map bits &&
      bits forward == bits (outer ++ leftPaths ++ rightPaths) &&
      bits reverse == bits (outer ++ rightPaths ++ leftPaths) &&
      bits forward != bits reverse) "Planar group validation/reordering lost independent row boundaries"
    let a ← require (depositHeightGrid forward 5 0.2 24)
    let b ← require (depositHeightGrid reverse 5 0.2 24)
    check (a.map (Option.map Float.toBits) == b.map (Option.map Float.toBits))
      "Identical grouped path set changed geometric upper-height union"
  let planar : CAD.PathAnswer := .ok [[⟨-1,0,0⟩,⟨1,0,0⟩]]
  let nonplanar : CAD.PathAnswer := .ok [[⟨0,0,0⟩,⟨1,0,1⟩]]
  let outside : CAD.PathAnswer := .ok [[⟨-6,0,0⟩,⟨1,0,0⟩]]
  check (failed (checkedPlanarGroups 5 []) &&
    failed (checkedPlanarGroups 5 (List.replicate 9 planar)) &&
    failed (checkedPlanarGroups 0 [planar]) &&
    failed (checkedPlanarGroups 5 [nonplanar]) &&
    failed (checkedPlanarGroups 5 [outside]) &&
    failed (checkedPlanarGroups 5 [planar,.error "Rejected region"]) &&
    failed (checkedPlanarGroups 5 [excessive 0,excessive 1]))
    "Planar group validation accepted invalid extent, mixed planes, off-window, error or budget"
  let nominalRadius : Float := 4
  let idealB : Float := 0.24
  let clearance : Float := 0.35
  let targetRadius := nominalRadius+clearance
  let centerRadius := targetRadius+idealB
  let sides := 16
  let tangent ← require (tangentCirclePaths centerRadius 0 sides)
  let inscribed ← require (circlePaths centerRadius 0 sides)
  let minSegmentDistance (rows : CAD.Rows) :=
    Float.sqrt ((CAD.pathSegments rows).foldl (fun m segment =>
      min m ((⟨0,0,0⟩ : CAD.Point).segmentDistanceSquared segment.start segment.stop)) (1/0))
  check (near (minSegmentDistance tangent-idealB) targetRadius 1e-10 &&
    minSegmentDistance inscribed-idealB < targetRadius-0.04 &&
    tangent.length == 1 && tangent.head!.length == sides+1 &&
    tangent.head!.head!.x.toBits == tangent.head!.getLast!.x.toBits &&
    tangent.head!.head!.y.toBits == tangent.head!.getLast!.y.toBits)
    "Tangent regular polygon failed analytic ideal void-radius or exact closure reference"
  let tangentEnvelope ← require (depositField tangent idealB)
  let inscribedEnvelope ← require (depositField inscribed idealB)
  let a : Float := 3.141592653589793/sides.toFloat
  let insideVoid := targetRadius-0.04
  let outsideVoid := targetRadius+0.01
  check (tangentEnvelope (insideVoid*Float.cos a) (insideVoid*Float.sin a) 0 > 0 &&
    tangentEnvelope (outsideVoid*Float.cos a) (outsideVoid*Float.sin a) 0 < 0 &&
    inscribedEnvelope (insideVoid*Float.cos a) (insideVoid*Float.sin a) 0 < 0)
    "Independent ideal capsule field failed analytic tangent-vs-inscribed circle negative control"
  check (bandAdjustment 4 6 3 clearance == 0 && bandAdjustment 4 6 4 clearance == clearance &&
    bandAdjustment 4 6 5 clearance == clearance && bandAdjustment 4 6 6 clearance == 0 &&
    bandAdjustment 4 6 1 (0/0) == 0 && near (scheduledCenter (.ok custom) 4) 0.125 &&
    (scheduledCenter (.ok custom) 7).isNaN)
    "Process band or explicit slab selection did not preserve non-target layer"
  let crossing : CAD.Rows := [[⟨-6,0,0⟩,⟨6,0,0⟩],[⟨-6,4,0⟩,⟨6,4,0⟩],
    [⟨-6,5,0⟩,⟨6,5,0⟩],[⟨0,0,0⟩]]
  let separated : CAD.Rows := [[⟨-6,0,0⟩],[⟨6,0,0⟩]]
  check ((← require (circleEnvelopeIntrusions 3 1 (.ok crossing))) == 2 &&
    (← require (circleEnvelopeIntersections 3 1 (.ok crossing))) ==
      CAD.pathSegments [crossing[0]!,crossing[3]!] &&
    (← require (circleEnvelopeIntrusions 3 1 (.ok separated))) == 0 &&
    nestedCircularCenterlines 4.7 4.9 64 && !nestedCircularCenterlines 4.7 4.9 8)
    "Numerical circle intersection lost tangent/inside/stationary/disconnected semantics"
  check (failed (circlePaths 0 0 16) && failed (circlePaths 2 (0/0) 16) &&
    failed (tangentCirclePaths 2 0 7) && failed (tangentCirclePaths 2 0 513) &&
    failed (circleEnvelopeIntrusions 0 1 (.ok crossing)) &&
    failed (circleEnvelopeIntrusions 3 1 (.ok [[⟨0,0,0⟩,⟨1,0,1⟩]])) &&
    failed (circleEnvelopeIntrusions 3 1 (.error "Invalid supplied hatch")))
    "Invalid circular geometry/review input accepted"
  IO.println s!"Analytic ideal void radius {targetRadius}; tangent polygon observed minimum {minSegmentDistance tangent-idealB}; ordinary inscribed {minSegmentDistance inscribed-idealB} (geometric only)."
  IO.println s!"Rectangle {edges.size} edges, rotated hatch, circle, annulus hole, three ambiguity policies, four-way branch, clipped/empty slices, finite budgets, layer slabs, disconnected ideal deposits and 900 upper-height parity samples, variable boundaries and exact shared contour levels checked."
