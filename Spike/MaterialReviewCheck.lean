import Progred.MaterialReview

/-! Focused independent ideal material-composition oracle. This is a
source-level prerequisite; it does not yet assert actual GID or native UI
authoring, nor certified empty space or a machining strategy. -/
namespace Progred.MaterialReviewCheck
open Progred CAD CAD.IdealSweep CAD.MaterialReview

def checked {α : Type} : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError e)

def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

def refuses {α : Type} (answer : Except String α) (message : String) : IO Unit :=
  match answer with
  | .error actual => check (actual == message) s!"Expected {message}; got {actual}"
  | .ok _ => throw (IO.userError s!"Unexpected success: {message}")

def pointBits (p : Point) : UInt64 × UInt64 × UInt64 :=
  (p.x.toBits,p.y.toBits,p.z.toBits)

def rowBits (rows : Rows) : List (List (UInt64 × UInt64 × UInt64)) :=
  rows.map (List.map pointBits)

def initial : Symbolic.Field :=
  Symbolic.reify fun x y z =>
    let abs := Symbolic.Expr.unary .abs
    let d := max (abs (x-Symbolic.Expr.lit 0.5)-Symbolic.Expr.lit 5)
      (max (abs (y+Symbolic.Expr.lit 0.75)-Symbolic.Expr.lit 3)
        (abs (z-Symbolic.Expr.lit 0.25)-Symbolic.Expr.lit 3))
    -- Translated asymmetric non-SDF: membership depends on sign only.
    d*d*d

def roughRows : Rows := [[⟨-2,0,-1.25⟩,⟨0,0,-1.25⟩]]
def candidateRows : Rows :=
  [[⟨-2.5,0,0⟩,⟨-0.5,0,0⟩], -- covered: centre follows the earlier cut
   [⟨3,-1,0⟩,⟨4,-1,0⟩],       -- far side untouched
   [⟨-1.5,0,0⟩,⟨2.5,0,0⟩],  -- partly covered
   [⟨2.5,1,0⟩],              -- independent stationary visit
   []]                        -- empty row retained by explicit all policy

def sourceA : Location := ⟨.cell ⟨0,1⟩,[]⟩
def sourceB : Location := ⟨.cell ⟨0,2⟩,[]⟩
def observedSource : Location := ⟨.cell ⟨0,3⟩,[]⟩

def plain (tree : CamReview.AuthoredTree) : Operation :=
  fun _ => .ok (.plain tree)

def rest (candidates : List Candidate) (policy : Sampling) (selection : Selection)
    (source : Option Location := none) : Operation :=
  fun before => do
    let batch ← observe before candidates policy
    return .witness "Sample-witness rest" ⟨batch,source⟩ selection

/-- Independent point arithmetic and flat CSG over the exact preceding
sweeps. It never invokes the candidate Snapshot or observeRow implementation.
Keep all 0/1 sample outcomes, not only row totals. -/
def referenceRow (field : Field) (previous : List BallSweep) (policy : Sampling)
    (ordinal : Nat) (sweeps : List BallSweep) : IO RowEvidence := do
  let f := removeSweeps field previous
  let mut bits := ByteArray.empty
  let mut count := 0
  let mut first : Option Witness := none
  for (s,i) in sweeps.zipIdx do
    let a := s.centres.start
    let b := s.centres.stop
    for (t,j) in policy.times.zipIdx do
      for (off,k) in policy.offsets.zipIdx do
        let p : Point :=
          ⟨(a.x+(b.x + (-a.x))*t)+off.x*s.radius,
           (a.y+(b.y + (-a.y))*t)+off.y*s.radius,
           (a.z+(b.z + (-a.z))*t)+off.z*s.radius⟩
        check (finite (field.at p) && finite (s.field p.x p.y p.z) &&
          decide (s.field p.x p.y p.z < 0)) "Oracle probe is not finite interior"
        let yes := decide (f.at p ≤ 0)
        bits := bits.push (if yes then 1 else 0)
        if yes then
          count := count+1
          if first.isNone then first := some ⟨i,j,k,p⟩
  return ⟨ordinal,bits,count,first⟩

def sameFirst (a b : Option Witness) : Bool :=
  match a,b with
  | none,none => true
  | some x,some y => x.segmentIndex == y.segmentIndex && x.timeIndex == y.timeIndex &&
      x.offsetIndex == y.offsetIndex && pointBits x.point == pointBits y.point
  | _,_ => false

def compareGroup (field : Field) (previous : List BallSweep) (policy : Sampling)
    (actual : GroupEvidence) (source : Option Location)
    (ordinal : Nat) (group : OrientedPaths) (radius : Float) : IO Rows := do
  check (actual.ordinal == ordinal && actual.source == source &&
    actual.radius.toBits == radius.toBits &&
    rowBits actual.candidate.rows == rowBits group.rows) "Candidate identity or rows changed"
  let world ← checked (prepareWorldRows (rowSweeps group.axis group.rows radius))
  let actualWorld ← checked (prepareWorldRows (rowSweeps actual.candidate.axis actual.candidate.rows actual.radius))
  check (actualWorld.pack.data == world.pack.data && actualWorld.rowCounts == world.rowCounts)
    "Candidate axis or exact world geometry changed"
  let ref ← world.rows.zipIdx.mapM fun (row,i) => referenceRow field previous policy i row
  check (ref.length == actual.rows.length) "Lost candidate row evidence"
  for (a,b) in actual.rows.zip ref do
    check (a.ordinal == b.ordinal && a.tested == b.tested &&
      a.bits.data == b.bits.data && a.witnessed == b.witnessed &&
      sameFirst a.firstWitness b.firstWitness) s!"Independent probe bits differ at row {a.ordinal}"
  -- Independent explicit policy over the original rows and reference.
  let keep := (group.rows.zip ref).filterMap fun (row,e) =>
    if e.witnessed > 0 then some row else none
  check (rowBits (actual.selectedRows .witnessed) == rowBits keep &&
    rowBits (actual.selectedRows .all) == rowBits group.rows)
    "Selection did not preserve whole original disconnected rows"
  return keep

def stageAt (plan : MaterialReview.Plan) (i : Nat) : IO StageTrace := do
  match plan.trace[i]? with
  | some trace => return trace
  | none => throw (IO.userError s!"Missing trace at stage {i}")

def batchAt (plan : MaterialReview.Plan) (i : Nat) : IO RestBatch := do
  let trace ← stageAt plan i
  let some b := trace.batch | throw (IO.userError "Missing observation batch")
  return b.value

def groupAt (batch : RestBatch) (i : Nat) : IO GroupEvidence := do
  match batch.groups[i]? with
  | some g => return g
  | none => throw (IO.userError s!"Missing group evidence at {i}")

def mainFixture : IO Unit := do
  let z ← checked (ToolAxis.ofDirection ⟨0,0,1⟩)
  let x ← checked (ToolAxis.ofDirection ⟨1,0,0⟩)
  let rough : OrientedPaths := ⟨z,roughRows⟩
  let a : OrientedPaths := ⟨x,candidateRows⟩
  let b : OrientedPaths := ⟨z,[[⟨-1,0,-0.25⟩]]⟩
  let roughGroup : CAD.SweepGroupAnswer := .ok (rough,1.25)
  let ag : CAD.SweepGroupAnswer := .ok (a,0.5)
  let bg : CAD.SweepGroupAnswer := .ok (b,0.25)
  let candidates := [Candidate.observed "Rows" (Producer.capture sourceA ag),
    Candidate.observed "Rows" (Producer.capture sourceB bg)]
  let policy := Sampling.standard
  let roughTree := CamReview.leaf "Earlier rough" roughGroup
  let roughOp := plain roughTree
  let restOp := rest candidates policy .witnessed (some observedSource)
  let plan ← checked (compose initial "Review" [roughOp,restOp])
  let before ← checked (prepareOriented [(rough,1.25)])
  let batch ← batchAt plan 1
  let ea ← groupAt batch 0
  let eb ← groupAt batch 1
  let selectedA ← compareGroup initial.run before.sweeps policy ea (some sourceA) 0 a 0.5
  let selectedB ← compareGroup initial.run before.sweeps policy eb (some sourceB) 1 b 0.25
  check (ea.rows.map (·.tested) == [21,21,21,21,0] &&
    eb.rows.map (·.tested) == [21] && batch.probes == 105) "Unexpected exact probe count"
  let counts := ea.rows.map (·.witnessed)
  check (counts[0]? == some 0 && counts[1]? == some 21 &&
    (counts[2]?).any (fun n => decide (0 < n ∧ n < 21)) && counts[3]? == some 21 &&
    counts[4]? == some 0 && eb.rows.map (·.witnessed) == [0])
    "Covered/untouched/partly covered/stationary/empty fixture did not discriminate"
  check (selectedA.length == 3 && selectedB.isEmpty) "Wrong witnessed candidate rows"
  let expected ← checked (prepareOriented
    [(rough,1.25),(⟨x,selectedA⟩,0.5),(⟨z,selectedB⟩,0.25)])
  check (plan.prepared.world.pack.data == expected.pack.data &&
    plan.prepared.world.rowCounts == #[1,1,1,1]) "Actual ordered world or disconnected rows changed"
  let some spans := plan.prepared.spans | throw (IO.userError "Missing hierarchy")
  let trace0 ← stageAt plan 0
  let trace1 ← stageAt plan 1
  check (trace0.ordinal == 0 && trace0.span == ⟨0,1⟩ && trace0.batch.isNone &&
    trace1.ordinal == 1 && trace1.span == ⟨1,3⟩ &&
    trace1.selection == some .witnessed &&
    (spans.at? [1]).any (·.span == ⟨1,3⟩) &&
    (spans.at? [1,0]).any (·.span == ⟨1,3⟩) &&
    (spans.at? [1,1]).any (·.span == ⟨4,0⟩))
    "Wrong cumulative stage/leaf spans"
  check (plan.prepared.producers == [([1,0],observedSource),([1,1],observedSource)])
    "Repeated explicitly observed rest source did not preserve exact Location"
  for n in [:5] do
    check ((plan.prepared.world.prefix n).pack.data == (expected.prefix n).pack.data)
      "Absolute selected prefix lost earlier cuts"
  let rebuilt ← checked (CamReview.prepare (.grouped plan.tree))
  check (rebuilt.world.pack.data == expected.pack.data &&
    rebuilt.world.rowCounts == expected.rowCounts && rebuilt.producers == plan.prepared.producers)
    "Ordinary grouped renderer preparation diverged"

  -- Before any roughing both previously covered candidate groups have
  -- material; after their selected pieces run, every own interior probe
  -- is cut, including the previously covered empty-of-witness parts.
  let noRough ← checked (compose initial "Review" [restOp])
  let initialBatch ← batchAt noRough 0
  let initialA ← groupAt initialBatch 0
  let initialB ← groupAt initialBatch 1
  let initialSelected ← compareGroup initial.run [] policy initialA (some sourceA) 0 a 0.5
  let _ ← compareGroup initial.run [] policy initialB (some sourceB) 1 b 0.25
  check (initialA.rows.map (·.witnessed) == [21,21,21,21,0] &&
    initialB.rows.map (·.witnessed) == [21] && initialSelected.length == 4)
    "Missing positive material before earlier cut"
  let after ← checked (observe plan.finalStock candidates policy)
  let afterA ← groupAt after 0
  let afterB ← groupAt after 1
  let _ ← compareGroup initial.run expected.sweeps policy afterA (some sourceA) 0 a 0.5
  let _ ← compareGroup initial.run expected.sweeps policy afterB (some sourceB) 1 b 0.25
  check (afterA.rows.all (fun r => r.witnessed == 0) &&
    afterB.rows.all (fun r => r.witnessed == 0)) "Repeat exact candidate gained a positive witness"

  -- The explicit all policy is unchanged static concatenation, including
  -- the empty row. Reordering actual strategies need not preserve later
  -- generated paths; earlier static prefix always remains exact.
  let allPlan ← checked (compose initial "Review" [roughOp,rest candidates policy .all])
  let staticTree := CamReview.group "Review" [roughTree,
    CamReview.group "Sample-witness rest" [CamReview.leaf "Rows" ag,CamReview.leaf "Rows" bg]]
  let staticPlan ← checked (CamReview.prepare (.grouped staticTree))
  check (allPlan.prepared.world.pack.data == staticPlan.world.pack.data &&
    allPlan.prepared.world.rowCounts == staticPlan.world.rowCounts &&
    allPlan.prepared.producers.isEmpty) "All policy changed static plain behavior"
  let reordered ← checked (compose initial "Review" [restOp,roughOp])
  let reorderedBatch ← batchAt reordered 0
  let reorderedA ← groupAt reorderedBatch 0
  check (reorderedA.rows.map (·.witnessed) == initialA.rows.map (·.witnessed) &&
    decide (reordered.prepared.world.sweeps.length > plan.prepared.world.sweeps.length))
    "Reordered material-aware strategy did not change generated later candidates"
  let changed ← checked (compose initial "Review" [roughOp,
    rest [Candidate.plain "Future" (.ok (a,0.4))] policy .all])
  check ((changed.prepared.world.prefix 1).pack.data == before.pack.data &&
    changed.prepared.world.pack.data != plan.prepared.world.pack.data)
    "Future-only candidate edit changed the exact earlier prefix"

  -- Reject a batch observed under a different exact before-state, even
  -- when sweep count matches, and when flattened sweeps match but row
  -- boundaries differ. Exact same snapshot is accepted.
  let saved : Operation := fun _ =>
    .ok (.witness "Sample-witness rest" (Producer.capture observedSource batch) .witnessed)
  let replay ← checked (compose initial "Review" [roughOp,saved])
  check (replay.prepared.world.pack.data == plan.prepared.world.pack.data) "Same exact batch refused"
  let mismatch := "Material witness batch belongs to a different preceding stock"
  refuses (compose initial "Review" [saved]) mismatch
  let moved : OrientedPaths := ⟨z,[[⟨-2,1,-1.25⟩,⟨0,1,-1.25⟩]]⟩
  refuses (compose initial "Review" [plain (CamReview.leaf "Moved" (.ok (moved,1.25))),saved]) mismatch
  let emptyRow : OrientedPaths := ⟨z,roughRows ++ [[]]⟩
  refuses (compose initial "Review" [plain (CamReview.leaf "Extra empty row" (.ok (emptyRow,1.25))),saved]) mismatch
  let other := Symbolic.reify fun a b c =>
    max (Symbolic.Expr.unary .abs a-Symbolic.Expr.lit 4)
      (max (Symbolic.Expr.unary .abs b-Symbolic.Expr.lit 4) (Symbolic.Expr.unary .abs c-Symbolic.Expr.lit 4))
  refuses (compose other "Review" [roughOp,saved]) mismatch
  IO.println s!"PASS independent asymmetric non-SDF mixed-axis/radius probes={batch.probes}, covered/untouched/partial/stationary/empty counts={counts}, exact retained rows={selectedA.length}, source and prefix/selection/state identity/reorder/atomic refusal"

def budgets : IO Unit := do
  let z ← checked (ToolAxis.ofDirection ⟨0,0,1⟩)
  let one : OrientedPaths := ⟨z,[[⟨0,0,-1⟩]]⟩
  let candidate := Candidate.plain "One" (.ok (one,1))
  let invalidTimes := "Material witness times must be 1..8 finite samples in [0,1]"
  let invalidOffsets := "Material witness offsets must be 1..16 finite strictly interior unit-ball points"
  let badTimes : List (List Float) := [[],[2],[0/0],List.replicate 9 0]
  for times in badTimes do
    refuses (batchBudget [candidate] ⟨times,[⟨0,0,0⟩]⟩) invalidTimes
  let badOffsets : List (List Point) := [[],[⟨1,0,0⟩],[⟨0/0,0,0⟩],List.replicate 17 ⟨0,0,0⟩]
  for offsets in badOffsets do
    refuses (batchBudget [candidate] ⟨[0],offsets⟩) invalidOffsets
  let sample : Sampling := ⟨[0],List.replicate 16 ⟨0,0,0⟩⟩
  let capRows : Rows := List.replicate 4096 [⟨0,0,-1⟩]
  let cap := Candidate.plain "Cap" (.ok (⟨z,capRows⟩,1))
  let overRows : Rows := (capRows.take 4095) ++ [[⟨0,0,-1⟩,⟨0,0,-1⟩,⟨0,0,-1⟩]]
  let over := Candidate.plain "Over" (.ok (⟨z,overRows⟩,1))
  check ((← checked (batchBudget [cap] sample)) == probeCap) "Exact probe cap changed"
  refuses (observe (Snapshot.start initial) [over] sample) "Material witness batch exceeds probe budget"
  -- Exact fit evaluates all bounded probes on a finite prior-free state.
  let full ← checked (observe (Snapshot.start initial) [cap] sample)
  let fullGroup ← groupAt full 0
  check (full.probes == probeCap && fullGroup.rows.length == 4096 &&
    fullGroup.rows.all (fun r => r.tested == 16 && r.witnessed == 16))
    "Exact-fit probe batch did not evaluate actual observations"
  let invalid := Symbolic.reify fun _ _ _ => .lit (0/0)
  refuses (observe (Snapshot.start invalid) [candidate] Sampling.standard)
    "Nonfinite initial stock at material witness"
  let far := Candidate.plain "Far" (.ok (⟨z,[[⟨2000000,0,0⟩]]⟩,1))
  refuses (observe (Snapshot.start initial) [far] Sampling.standard)
    "Invalid finite world sweep"
  let edge := Candidate.plain "Edge" (.ok (⟨z,[[⟨999999.75,0,-1⟩]]⟩,1))
  refuses (observe (Snapshot.start initial) [edge] Sampling.standard)
    "Material witness is outside finite coordinate bounds"
  let zeroRadius := Candidate.plain "Invalid" (.ok (one,0))
  refuses (observe (Snapshot.start initial) [zeroRadius] Sampling.standard)
    "Invalid sweep review leaf/radius budget"
  refuses (batchBudget (List.replicate 9 candidate) Sampling.standard)
    "Material witness batch exceeds group budget"

  -- Check root/child/depth/cumulative graph limits before constructing
  -- over-budget world geometry. No large BVH required for row/node/leaf
  -- negatives: empty rows/leaves/groups still count.
  let never : Operation := fun _ => .error "Operation ran before root preflight"
  refuses (compose initial "Review" (List.replicate 9 never))
    "Material review exceeds operation budget"
  refuses (compose initial "" [never]) "Invalid sweep review label"
  let leaf := CamReview.leaf "Empty" (.ok (⟨z,[]⟩,1))
  let deep := (List.range 7).foldl (fun t _ => CamReview.group "Depth" [t]) leaf
  refuses (compose initial "Review" [plain deep]) "Sweep review tree exceeds depth budget"
  refuses (compose initial "Review" [plain (CamReview.group "Wide" (List.replicate 9 leaf))])
    "Sweep review group exceeds child budget"
  let emptyRows := plain (CamReview.leaf "Many empty rows" (.ok (⟨z,List.replicate 4096 []⟩,1)))
  refuses (compose initial "Review" [emptyRows,plain (CamReview.leaf "One extra row" (.ok (⟨z,[[]]⟩,1)))])
    "Sweep review exceeds row/segment budget"
  let lotsLeaves := CamReview.group "Many leaves"
    (List.replicate 8 (CamReview.group "Leaves" (List.replicate 8 leaf)))
  refuses (compose initial "Review" [plain lotsLeaves,plain lotsLeaves,plain leaf])
    "Invalid sweep review leaf/radius budget"
  let emptyGroup := CamReview.group "Empty" []
  let lotsNodes := CamReview.group "Many nodes"
    (List.replicate 8 (CamReview.group "Nodes" (List.replicate 8 emptyGroup)))
  refuses (compose initial "Review" (List.replicate 4 (plain lotsNodes)))
    "Sweep review tree exceeds node budget"
  -- Same cumulative validator used by compose, isolate the exact
  -- near-cap segment boundary without spending time building 100k cuts.
  let oneLeaf := CamReview.leaf "One" (.ok (one,1))
  let atCap ← checked (CamReview.validate 7 oneLeaf {nodes := 1,segments := 99999})
  check (atCap.segments == 100000) "Exact cumulative segment boundary refused"
  refuses (CamReview.validate 7 oneLeaf {nodes := 1,segments := 100000})
    "Sweep review exceeds row/segment budget"
  IO.println s!"PASS exact probe cap={probeCap}, bounded candidate/world/source validation, atomic cumulative operation/depth/child/node/leaf/row/segment budgets"

def boundary : IO Unit := do
  let z ← checked (ToolAxis.ofDirection ⟨0,0,1⟩)
  let field := Symbolic.reify fun _ _ _ => .lit (-1)
  let path : OrientedPaths := ⟨z,[[⟨0,0,-1⟩]]⟩
  let plan ← checked (compose field "Boundary"
    [plain (CamReview.leaf "Sphere" (.ok (path,1)))])
  let ref := removeSweeps field.run plan.prepared.world.sweeps
  let probes : List (Point × Bool) := [(⟨0,0,0⟩,false),(⟨1,0,0⟩,true),
    (⟨1.0001,0,0⟩,true),(⟨-0.0,1,0⟩,true)]
  for (p,expected) in probes do
    let inside ← checked (plan.finalStock.contains p)
    check (inside == expected && inside == decide (ref.at p ≤ 0))
      "Existing strict-negative cutter-boundary membership changed"
  IO.println "PASS strict-negative cutter boundary, stationary sphere, signed-zero coordinates"

end Progred.MaterialReviewCheck

def main : IO Unit := do
  Progred.MaterialReviewCheck.mainFixture
  Progred.MaterialReviewCheck.budgets
  Progred.MaterialReviewCheck.boundary
