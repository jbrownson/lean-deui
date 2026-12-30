import Progred.Symbolic
import Progred.CamReview

/-! Pure sequential ideal material review. A strategy sees its immutable
preceding stock, not a view cursor or controller. Finite witness selection
is an explicit sampled candidate policy, never an empty-space certificate. -/
namespace Progred.CAD.MaterialReview
open Progred CAD CAD.IdealSweep

/-- Exact computed identity, including disconnected and empty rows. The
initial expression's existing FIELD1 export retains every literal bit. -/
structure StageKey where
  rowCounts : Array Nat
  sweepBytes : Array UInt8
  deriving BEq

def StageKey.of (world : SweepRows) : StageKey :=
  ⟨world.rowCounts,world.pack.data⟩

structure BeforeKey where
  initial : String
  stages : List StageKey
  deriving BEq

/-- A snapshot contains one immutable checked volume per completed stage.
It is an evaluator value, not persisted graph data or a trust capability. -/
structure Snapshot where
  private mk ::
  initial : Symbolic.Field
  key : BeforeKey
  prior : List Volume
  completed : Nat

def Snapshot.start (initial : Symbolic.Field) : Snapshot :=
  ⟨initial,⟨Symbolic.exportExpr initial.expression,[]⟩,[],0⟩

private def Snapshot.extend (before : Snapshot) (world : SweepRows) : Snapshot :=
  ⟨before.initial,
    {before.key with stages := before.key.stages ++ [StageKey.of world]},
    before.prior ++ [world.build], before.completed + world.sweeps.length⟩

/-- Boolean membership in successive subtractive states. This proves
the algebra of the membership combination, not IEEE geometry correctness. -/
def remaining (inside : Bool) (includes : α → Bool) (stages : List α) : Bool :=
  inside && stages.all includes

theorem remaining_empty (inside : Bool) (includes : α → Bool) :
    remaining inside includes [] = inside := by
  simp [remaining]

theorem remaining_subset (inside : Bool) (includes : α → Bool) (stages : List α)
    (h : remaining inside includes stages = true) : inside = true := by
  cases inside <;> simp [remaining] at *

private theorem all_append_local (f : α → Bool) (a b : List α) :
    (a++b).all f = (a.all f && b.all f) := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [List.all,ih,Bool.and_assoc]

theorem remaining_append (inside : Bool) (includes : α → Bool) (a b : List α) :
    remaining inside includes (a++b) = remaining (remaining inside includes a) includes b := by
  simp [remaining,all_append_local,Bool.and_assoc]

/-- Query only finite bounded points. Each stage's existing strict-negative
cutter predicate is evaluated with constant zero base; the actual initial
field is sampled exactly once. The separate flat removal oracle is tested. -/
def Snapshot.contains (before : Snapshot) (p : Point) : Except String Bool := do
  if !boundedPoint p then throw "Material witness is outside finite coordinate bounds"
  let base := before.initial.run p.x p.y p.z
  if !finite base then throw "Nonfinite initial stock at material witness"
  return remaining (decide (base ≤ 0))
    (fun v => v.contains (fun _ _ _ => 0) p) before.prior

/-- Probe offsets are dimensionless world-space points strictly inside
a unit ball. Lists are ordered and duplicates count as actual samples. -/
structure Sampling where
  times : List Float
  offsets : List Point

def Sampling.standard : Sampling :=
  ⟨[0,0.5,1],[⟨0,0,0⟩,⟨0.875,0,0⟩,⟨-0.875,0,0⟩,
    ⟨0,0.875,0⟩,⟨0,-0.875,0⟩,⟨0,0,0.875⟩,⟨0,0,-0.875⟩]⟩

def Sampling.validate (s : Sampling) : Except String Unit := do
  if s.times.isEmpty || s.times.length > 8 ||
      !s.times.all (fun t => finite t && decide (0 ≤ t ∧ t ≤ 1)) then
    throw "Material witness times must be 1..8 finite samples in [0,1]"
  if s.offsets.isEmpty || s.offsets.length > 16 ||
      !s.offsets.all (fun p => [p.x,p.y,p.z].all finite && decide (p.dot p < 1)) then
    throw "Material witness offsets must be 1..16 finite strictly interior unit-ball points"
  return ()

def probeCap : Nat := 65536

structure Candidate where
  label : String
  paths : Producer.Observed CAD.SweepGroupAnswer

def Candidate.plain (label : String) (paths : CAD.SweepGroupAnswer) : Candidate :=
  ⟨label,Producer.unobserved paths⟩

def Candidate.observed (label : String) (paths : Producer.Observed CAD.SweepGroupAnswer) : Candidate :=
  ⟨label,paths⟩

/-- Read the same existing checked leaf and cumulative limits before
materializing any candidate sweep list or witness. -/
def batchBudget (candidates : List Candidate) (sampling : Sampling) : Except String Nat := do
  sampling.validate
  if candidates.length > 8 then throw "Material witness batch exceeds group budget"
  let tree := CamReview.group "Candidates"
    (candidates.map fun c => CamReview.observedLeaf c.label c.paths)
  let budget ← CamReview.validate 8 tree {}
  let n := budget.segments*sampling.times.length*sampling.offsets.length
  if n > probeCap then throw "Material witness batch exceeds probe budget"
  return n

structure Witness where
  segmentIndex : Nat
  timeIndex : Nat
  offsetIndex : Nat
  point : Point

/-- One actual result byte (0/1) per probe in segment/time/offset order,
so an independent reference can compare every observation, not just totals.
Coordinates of the first positive witness are retained for inspection. -/
structure RowEvidence where
  ordinal : Nat
  bits : ByteArray
  witnessed : Nat
  firstWitness : Option Witness

def RowEvidence.tested (e : RowEvidence) : Nat := e.bits.size

structure GroupEvidence where
  private mk ::
  ordinal : Nat
  label : String
  source : Option Location
  candidate : OrientedPaths
  radius : Float
  rows : List RowEvidence

/-- A batch may be reused only at the same exact before-state. A private
constructor ties its evidence to ordinary validated candidate rows. -/
structure RestBatch where
  private mk ::
  before : BeforeKey
  groups : List GroupEvidence
  probes : Nat

private structure CheckedCandidate where
  label : String
  source : Option Location
  candidate : OrientedPaths
  radius : Float
  world : SweepRows

private def checkedCandidate (c : Candidate) : Except String CheckedCandidate := do
  let (g,r) ← c.paths.value
  let rows ← checkedRows g.rows
  let world ← prepareWorldRows (rowSweeps g.axis rows r)
  return ⟨c.label,c.paths.source,⟨g.axis,rows⟩,r,world⟩

private def probePoint (s : BallSweep) (time : Float) (offset : Point) : Point :=
  let a := s.centres.start
  let delta := s.centres.stop.add (a.scale (-1))
  (a.add (delta.scale time)).add (offset.scale s.radius)

private def probe (before : Snapshot) (s : BallSweep) (p : Point) : Except String Bool := do
  if !boundedPoint p then throw "Material witness is outside finite coordinate bounds"
  let cutter := s.field p.x p.y p.z
  if !finite cutter || !(cutter < 0) then
    throw "Material witness is not strictly inside the represented cutter sweep"
  before.contains p

private def observeRow (before : Snapshot) (samples : Sampling) (ordinal : Nat)
    (sweeps : List BallSweep) : Except String RowEvidence := do
  let mut bits := ByteArray.empty
  let mut count := 0
  let mut first : Option Witness := none
  for (s,i) in sweeps.zipIdx do
    for (t,j) in samples.times.zipIdx do
      for (q,k) in samples.offsets.zipIdx do
        let point := probePoint s t q
        let yes ← probe before s point
        bits := bits.push (if yes then 1 else 0)
        if yes then
          count := count+1
          if first.isNone then first := some ⟨i,j,k,point⟩
  return ⟨ordinal,bits,count,first⟩

private def observeGroup (before : Snapshot) (samples : Sampling) (ordinal : Nat)
    (c : CheckedCandidate) : Except String GroupEvidence := do
  let rows ← c.world.rows.zipIdx.mapM fun (row,i) => observeRow before samples i row
  if rows.length != c.candidate.rows.length then throw "Material witness row count changed"
  return ⟨ordinal,c.label,c.source,c.candidate,c.radius,rows⟩

/-- Positive means a sampled point lies strictly inside a candidate sweep
and remains material at the preceding exact ideal state. No positive
sample is NOT proof that a whole sweep is empty. The fixed cap is a
per-batch work/shape bound, not a general trusted-code execution sandbox. -/
def observe (before : Snapshot) (candidates : List Candidate)
    (samples : Sampling) : Except String RestBatch := do
  let probes ← batchBudget candidates samples
  -- Validate every candidate geometry before probing any of them.
  let checked ← candidates.mapM checkedCandidate
  let groups ← checked.zipIdx.mapM fun (c,i) => observeGroup before samples i c
  let actual := groups.foldl (fun n g =>
    g.rows.foldl (fun m row => m+row.tested) n) 0
  if actual != probes then throw "Material witness probe count changed"
  return ⟨before.key,groups,probes⟩

inductive Selection where
  | all
  | witnessed
  deriving BEq, Repr

def witnessedRows : List (Row × RowEvidence) → Rows
  | [] => []
  | (r,e)::xs => if e.witnessed > 0 then r::witnessedRows xs else witnessedRows xs

theorem witnessedRows_length_le (rows : List (Row × RowEvidence)) :
    (witnessedRows rows).length ≤ rows.length := by
  induction rows with
  | nil => simp [witnessedRows]
  | cons item tail ih =>
    cases item with
    | mk row evidence =>
      simp only [witnessedRows]
      split <;> simp only [List.length_cons] <;> omega

/-- Keep whole original rows; no joining, interpolation or inferred
moves. The all policy preserves even empty rows of the candidate. -/
def GroupEvidence.selectedRows (g : GroupEvidence) (selection : Selection) : Rows :=
  match selection with
  | .all => g.candidate.rows
  | .witnessed => witnessedRows (g.candidate.rows.zip g.rows)

theorem GroupEvidence.all_exact (g : GroupEvidence) :
    g.selectedRows .all = g.candidate.rows := rfl

def GroupEvidence.selectedGroup (g : GroupEvidence) (selection : Selection) : CAD.SweepGroupAnswer :=
  .ok (⟨g.candidate.axis,g.selectedRows selection⟩,g.radius)

inductive Stage where
  | plain (tree : CamReview.AuthoredTree)
  | witness (label : String) (batch : Producer.Observed RestBatch) (selection : Selection)

abbrev StageResult := Except String Stage
abbrev Operation := Snapshot → StageResult

structure StageTrace where
  ordinal : Nat
  span : ReviewTree.Span
  batch : Option (Producer.Observed RestBatch)
  selection : Option Selection

structure Plan where
  private mk ::
  initial : Symbolic.Field
  tree : CamReview.AuthoredTree
  prepared : CamReview.Prepared
  trace : List StageTrace
  finalStock : Snapshot

abbrev Answer := Except String Plan

private def realize (before : Snapshot) (stage : Stage) :
    Except String (CamReview.AuthoredTree × Option (Producer.Observed RestBatch) × Option Selection) := do
  match stage with
  | .plain t => return (t,none,none)
  | .witness label batch selection =>
    if !(batch.value.before == before.key) then
      throw "Material witness batch belongs to a different preceding stock"
    -- Producer metadata is from the explicit observed batch, not inferred
    -- from a row label or emitted ordinal. Keep original candidate source
    -- separately in GroupEvidence for inspection. Detached stays detached.
    let children := batch.value.groups.map fun g =>
      CamReview.observedLeaf g.label (batch.map fun _ => g.selectedGroup selection)
    return (CamReview.group label children,some batch,some selection)

/-- Sequential composition is atomic as an ordinary pure Except. The
root consumes one node/depth and at most eight child operations; each
stage is preflighted against cumulative budgets before preparing rows.
No stage is re-run for flattening or rendering. -/
def compose (initial : Symbolic.Field) (label : String) (operations : List Operation) : Answer := do
  if label.isEmpty || label.length > 32 then throw "Invalid sweep review label"
  if operations.length > 8 then throw "Material review exceeds operation budget"
  let mut used : CamReview.Budget := {nodes := 1}
  let mut before := Snapshot.start initial
  let mut trees : List CamReview.AuthoredTree := []
  let mut worlds : List CamReview.PreparedTree := []
  let mut trace : List StageTrace := []
  for (op,i) in operations.zipIdx do
    let (tree,batch,selection) ← realize before (← op before)
    used ← CamReview.validate 7 tree used
    let sweepTree ← CamReview.sweepTree tree
    let prepared ← CamReview.fromPreparedTree sweepTree
    let count := prepared.world.sweeps.length
    if before.completed+count != used.segments then throw "Material review segment count changed"
    trace := trace ++ [⟨i,⟨before.completed,count⟩,batch,selection⟩]
    before := before.extend prepared.world
    trees := trees ++ [tree]
    worlds := worlds ++ [sweepTree]
  let tree := CamReview.group label trees
  let prepared ← CamReview.fromPreparedTree (.group label worlds)
  return ⟨initial,tree,{prepared with producers := CamReview.producerPaths tree []},trace,before⟩

end Progred.CAD.MaterialReview
