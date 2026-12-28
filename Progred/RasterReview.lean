import Progred.ColumnSpecialization
import Progred.CamReview

/-! Reusable, bounded geometric raster review. The existing sampled planner
is the sole source of raster targets and depth levels. A level's rows are
independent tool-tip paths; approaches, retractions, links, machine timing,
tool-holder geometry and control instructions are deliberately absent. -/
namespace Progred.CAD.RasterReview

def levelLimit (p : CAD.Plan) (s : CAD.Setup) (i : Nat) : Float :=
  max s.floor (p.stockTop-(i+1).toFloat*s.stepdown)

def raisedPoint (limit : Float) (p : CAD.Point) : CAD.Point :=
  {p with z := max limit p.z}

def raisedRow (limit : Float) (row : CAD.Row) : CAD.Row :=
  row.map (raisedPoint limit)

/-- Exactly the existing planner's cut-row targets at one selected depth.
Map each disconnected row independently; never turn two rows into one. -/
def levelRows (p : CAD.Plan) (s : CAD.Setup) (i : Nat) : CAD.Rows :=
  p.rows.map (raisedRow (levelLimit p s i))

theorem levelRows_rowCount (p : CAD.Plan) (s : CAD.Setup) (i : Nat) :
    (levelRows p s i).length = p.rows.length := by simp [levelRows]

theorem raisedPoint_xy (limit : Float) (p : CAD.Point) :
    (raisedPoint limit p).x = p.x ∧ (raisedPoint limit p).y = p.y := ⟨rfl,rfl⟩

theorem raisedPoint_z (limit : Float) (p : CAD.Point) :
    (raisedPoint limit p).z = max limit p.z := rfl

theorem raisedRow_pointCount (limit : Float) (row : CAD.Row) :
    (raisedRow limit row).length = row.length := by simp [raisedRow]

def cutPoint : CAD.Move → Option CAD.Point
  | .cut p => some p
  | _ => none

/-- The existing row constructor's first commanded target is exactly the
first geometric path point's height. Its remaining cut targets match the
geometric row tail. This is correspondence of finite represented points,
NOT a model of approach, linking, clearance, or machine movement. -/
theorem rowMoves_cut_targets (safeZ limit : Float) (p : CAD.Point)
    (ps : CAD.Row) :
    (CAD.rowMoves safeZ limit (p::ps)).filterMap cutPoint = raisedRow limit ps := by
  simp only [CAD.rowMoves,List.cons_append,List.nil_append,List.filterMap_cons,cutPoint,
    List.filterMap_append,List.filterMap_nil,List.append_nil,raisedRow]
  induction ps with
  | nil => rfl
  | cons q qs ih => simpa [cutPoint,raisedPoint] using ih

theorem rowMoves_first_height (safeZ limit : Float) (p : CAD.Point)
    (ps : CAD.Row) :
    (CAD.rowMoves safeZ limit (p::ps))[2]? = some (.plunge (raisedPoint limit p).z) := rfl

/-- A plan is constructed once from the existing checked sampled planner.
Its local face, setup and finite point data retain their common provenance. -/
structure RasterPlan where
  private mk ::
  setup : CAD.Setup
  face : CAD.Face
  data : CAD.Plan

abbrev Answer := Except String RasterPlan

/-- Only existing exact symbolic column sampling and checked planning are
used. The same original numerical planner remains the independent reference.
No cutter compensation is inferred from a field magnitude. -/
def sampledPlan (f : Symbolic.Field)
    (stock radius stepover stepdown floor allowance clearance : Float)
    (faceNumber : Nat) : Answer := do
  let some face := CAD.Face.ofNat? faceNumber | throw "Face must be 0..5"
  let setup : CAD.Setup := ⟨stock,radius,stepover,stepdown,floor,allowance,clearance⟩
  let plan ← CAD.planFromGrid (Symbolic.sampleGridFrozen f setup face) setup
  let _ ← CAD.checkedRows plan.rows
  if plan.levels == 0 || plan.levels > 64 then throw "Raster review requires 1..64 depth levels"
  return ⟨setup,face,plan⟩

def RasterPlan.segmentCount (r : RasterPlan) : Nat :=
  r.data.rows.foldl (fun n row => n+CamReview.rowCount row) 0

/-- Errors remain errors (no default zero level count). The graph may
show the status or compose any explicit, validated level index list. -/
def levelCount (answer : Answer) : Except String Nat :=
  answer.map (·.data.levels)

def describe (answer : Answer) : String :=
  match answer with
  | .error e => e
  | .ok p => s!"{p.face.name} · {p.data.levels} levels · {p.data.rows.length} rows · {p.segmentCount} segments per level"

/-- Preflight the exact authored list before converting its levels to
rows. The list can deliberately repeat or reorder valid indices for
review; no claim about a sensible physical cutting order is made. -/
def checkedSelection (answer : Answer) (indices : List Nat) : Answer := do
  let p ← answer
  if indices.length > 64 || !indices.all (fun i => i < p.data.levels) then
    throw "Raster review index must identify an existing level (maximum 64 selections)"
  if p.data.rows.length*indices.length > 4096 || p.segmentCount*indices.length > 100000 then
    throw "Raster selected levels exceed row/segment review budget"
  return p

/-- An explicitly chosen level, independent of any view state, expressed
by existing checked paths. All indices are zero-based. -/
def levelPaths (answer : Answer) (i : Nat) : CAD.PathAnswer := do
  let p ← answer
  if i ≥ p.data.levels then throw "Raster review index is outside the sampled depth levels"
  CAD.checkedRows (levelRows p.data p.setup i)

theorem checkedRows_exact (rows result : CAD.Rows) (h : CAD.checkedRows rows = .ok result) :
    result = rows := by
  by_cases big : (decide (rows.length > 10000) ||
      decide (rows.foldl (fun n r => n+r.length) 0 > 100000)) = true
  · simp only [CAD.checkedRows,big,ite_true] at h
    change Except.error "Authored path exceeds the review/preview budget." = .ok result at h
    contradiction
  · by_cases bad : (!rows.all (fun row => row.all (fun p =>
        [p.x,p.y,p.z].all CAD.finite))) = true
    · simp only [CAD.checkedRows,big,bad,ite_true] at h
      change Except.error "An authored path has a nonfinite tool target." = .ok result at h
      contradiction
    · simp only [CAD.checkedRows,big,bad] at h
      change Except.ok rows = .ok result at h
      cases h
      rfl

theorem levelPaths_exact (p : RasterPlan) (i : Nat) (rows : CAD.Rows)
    (h : levelPaths (.ok p) i = .ok rows) :
    i < p.data.levels ∧ rows = levelRows p.data p.setup i := by
  unfold levelPaths at h
  dsimp only [bind,Except.bind] at h
  split at h
  · change Except.error "Raster review index is outside the sampled depth levels" = .ok rows at h
    contradiction
  · rename_i valid
    exact ⟨by omega,checkedRows_exact _ _ h⟩

theorem checkedSelection_keeps (p result : RasterPlan) (indices : List Nat)
    (h : checkedSelection (.ok p) indices = .ok result) :
    result = p := by
  unfold checkedSelection at h
  dsimp only [bind,Except.bind] at h
  split at h
  · change Except.error "Raster review index must identify an existing level (maximum 64 selections)" = .ok result at h
    contradiction
  · split at h
    · change Except.error "Raster selected levels exceed row/segment review budget" = .ok result at h
      contradiction
    · change Except.ok p = .ok result at h
      cases h
      rfl

theorem checkedSelection_limits (p result : RasterPlan) (indices : List Nat)
    (h : checkedSelection (.ok p) indices = .ok result) :
    indices.length ≤ 64 ∧ (∀ i ∈ indices, i < p.data.levels) ∧
    p.data.rows.length*indices.length ≤ 4096 ∧
    p.segmentCount*indices.length ≤ 100000 := by
  unfold checkedSelection at h
  dsimp only [bind,Except.bind] at h
  split at h
  · change Except.error "Raster review index must identify an existing level (maximum 64 selections)" = .ok result at h
    contradiction
  · rename_i indicesOk
    split at h
    · change Except.error "Raster selected levels exceed row/segment review budget" = .ok result at h
      contradiction
    · rename_i budgetOk
      simp at indicesOk budgetOk
      exact ⟨indicesOk.1,indicesOk.2,budgetOk.1,budgetOk.2⟩

end Progred.CAD.RasterReview
