import Progred.IdealSweep
import Progred.ReviewTree
import Progred.Producer

/-! Grouping preserves the exact ordered world sweep kernel. A grouped request
changes navigation, not the cutter, material, or physical machine model. -/
namespace Progred.CamReview
open CAD CAD.IdealSweep

abbrev AuthoredTree := ReviewTree.Tree (Producer.Observed CAD.SweepGroupAnswer)
def leaf (name : String) (answer : CAD.SweepGroupAnswer) : AuthoredTree :=
  .leaf name (Producer.unobserved answer)
def observedLeaf (name : String) (answer : Producer.Observed CAD.SweepGroupAnswer) : AuthoredTree :=
  .leaf name answer
def group (name : String) (children : List AuthoredTree) : AuthoredTree := .group name children

inductive Program where
  | flat (groups : List CAD.SweepGroupAnswer)
  | grouped (tree : AuthoredTree)

def Program.groups : Program → List CAD.SweepGroupAnswer
  | .flat groups => groups
  | .grouped tree => ReviewTree.flatten (fun x => [x.value]) tree

structure Budget where
  nodes : Nat := 0
  leaves : Nat := 0
  rows : Nat := 0
  segments : Nat := 0

def rowCount (row : Row) : Nat := if row.isEmpty then 0 else max 1 (row.length-1)

theorem rowCount_exact (row : Row) : rowCount row = (rowSegments row).length := by
  cases row with
  | nil => rfl
  | cons p rest =>
    cases rest with
    | nil => rfl
    | cons q qs => simp [rowCount,rowSegments,consecutive_count]

/-- Check the complete authored tree before building any world sweep list.
The budget is cumulative across all leaves and empty groups count as nodes. -/
def validate : Nat → AuthoredTree → Budget → Except String Budget
  | 0,_,_ => .error "Sweep review tree exceeds depth budget"
  | fuel+1,tree,used => do
    if used.nodes ≥ 256 then throw "Sweep review tree exceeds node budget"
    let label := tree.label
    if label.isEmpty || label.length > 32 then throw "Invalid sweep review label"
    let used := {used with nodes := used.nodes+1}
    match tree with
    | .leaf _ answer =>
      let (g,radius) ← answer.value
      if used.leaves ≥ 128 || !finite radius || !(0 < radius ∧ radius ≤ coordinateLimit) then
        throw "Invalid sweep review leaf/radius budget"
      let checked ← checkedRows g.rows
      let rows := used.rows+checked.length
      let segments := checked.foldl (fun n row => n+rowCount row) used.segments
      if rows > 4096 || segments > 100000 then throw "Sweep review exceeds row/segment budget"
      return {used with leaves := used.leaves+1,rows,segments}
    | .group _ children =>
      if children.length > 8 then throw "Sweep review group exceeds child budget"
      children.foldlM (fun state t => validate fuel t state) used


abbrev PreparedTree := ReviewTree.Tree (List (List BallSweep))

mutual
  def sweepTree : AuthoredTree → Except String PreparedTree
    | .leaf name answer => do
      let (g,radius) ← answer.value
      let rows ← checkedRows g.rows
      return .leaf name (rowSweeps g.axis rows radius)
    | .group name children => return .group name (← sweepForest children)
  def sweepForest : List AuthoredTree → Except String (List PreparedTree)
    | [] => pure []
    | t::ts => return (← sweepTree t)::(← sweepForest ts)
end

mutual
  theorem flatten_segments (t : PreparedTree) :
    (ReviewTree.flatten id t).flatten = ReviewTree.flatten List.flatten t := by
    cases t with
    | leaf => rfl
    | group _ ts => exact forest_segments ts
  theorem forest_segments (ts : List PreparedTree) :
    (ReviewTree.flattenForest id ts).flatten = ReviewTree.flattenForest List.flatten ts := by
    cases ts with
    | nil => rfl
    | cons t ts => simp [ReviewTree.flattenForest,flatten_segments t,forest_segments ts,List.flatten_append]
end

structure Prepared where
  world : SweepRows
  spans : Option ReviewTree.SpanTree := none
  /-- Indexed by the emitted hierarchy only; identity is the carried stored
  graph location, never a label or child ordinal inferred after evaluation. -/
  producers : List (List Nat × Location) := []

mutual
  def producerPaths : AuthoredTree → List Nat → List (List Nat × Location)
    | .leaf _ x, path => (x.source.map fun source => [(path,source)]).getD []
    | .group _ ts, path => producerForest ts path 0
  def producerForest : List AuthoredTree → List Nat → Nat → List (List Nat × Location)
    | [],_,_ => []
    | t::ts,path,i => producerPaths t (path++[i]) ++ producerForest ts path (i+1)
end

def fromPreparedTree (t : PreparedTree) : Except String Prepared := do
  let world ← prepareWorldRows (ReviewTree.flatten id t)
  return ⟨world,some (ReviewTree.annotate List.flatten t 0),[]⟩

def prepare : Program → Except String Prepared
  | .flat groups => do
    if groups.length > 4096 then throw "World swept volume exceeds group budget"
    return ⟨← prepareOriented (← groups.mapM id),none,[]⟩
  | .grouped tree => do
    let _ ← validate 8 tree {}
    let p ← fromPreparedTree (← sweepTree tree)
    return {p with producers := producerPaths tree []}

theorem prepareWorldRows_exact (rows : List (List BallSweep)) (world : SweepRows)
    (h : prepareWorldRows rows = .ok world) :
    world.rows = rows ∧ world.sweeps = rows.flatten := by
  unfold prepareWorldRows at h
  split at h
  · change Except.error "World swept volume exceeds row/segment budget" = .ok world at h
    contradiction
  · dsimp only at h
    split at h
    · change Except.error "Invalid finite world sweep" = .ok world at h
      contradiction
    · change Except.ok _ = .ok world at h
      cases h
      exact ⟨rfl,rfl⟩

theorem fromPreparedTree_world (t : PreparedTree) (p : Prepared)
    (h : fromPreparedTree t = .ok p) :
    p.world.rows = ReviewTree.flatten id t ∧
      p.world.sweeps = ReviewTree.flatten List.flatten t ∧
      p.spans = some (ReviewTree.annotate List.flatten t 0) := by
  unfold fromPreparedTree at h
  cases e : prepareWorldRows (ReviewTree.flatten id t) with
  | error msg => simp [e,Functor.map,Except.map] at h
  | ok world =>
    simp [e,Functor.map,Except.map] at h
    subst p
    obtain ⟨rows,sweeps⟩ := prepareWorldRows_exact _ _ e
    exact ⟨rows,sweeps.trans (flatten_segments t),rfl⟩

theorem fromPreparedTree_focused_prefix (t sub : PreparedTree) (p : Prepared)
    (path : List Nat) (offset n : Nat)
    (h : fromPreparedTree t = .ok p)
    (found : ReviewTree.locate List.flatten t 0 path = some (offset,sub))
    (within : n ≤ (ReviewTree.flatten List.flatten sub).length) :
    ((p.spans.bind (·.at? path)).map ReviewTree.SpanTree.span =
      some ⟨offset,(ReviewTree.flatten List.flatten sub).length⟩) ∧
    ∃ before, before.length = offset ∧
      p.world.sweeps.take (offset+n) = before ++ (ReviewTree.flatten List.flatten sub).take n := by
  obtain ⟨_,world,spans⟩ := fromPreparedTree_world t p h
  constructor
  · rw [spans]
    exact ReviewTree.annotated_span_matches List.flatten t 0 path offset sub found
  · rw [world]
    exact ReviewTree.locate_focused_prefix List.flatten t path offset sub found n within

end Progred.CamReview
