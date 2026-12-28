import Progred.CamExport
import Progred.RasterReview

/-! Independent geometric reference and actual authored GID evaluation of
the sampled raster review. No device commands, approaches or linking paths
are produced or validated. -/
namespace Progred.RasterReviewCheck
open Progred Lean CAD CAD.IdealSweep CAD.RasterReview

def checked {α : Type} : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError e)

def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

def isError : Except String α → Bool
  | .error _ => true
  | .ok _ => false

def bits (rows : Rows) : List (List (UInt64 × UInt64 × UInt64)) :=
  rows.map fun row => row.map fun p => (p.x.toBits,p.y.toBits,p.z.toBits)

-- Independent explicit geometric interpretation of the existing sampled
-- plan, not using RasterReview.levelRows or its selector implementation.
def referenceRows (p : Plan) (s : Setup) (i : Nat) : Rows :=
  let z := max s.floor (p.stockTop-(i+1).toFloat*s.stepdown)
  p.rows.map fun row => row.map fun q => ⟨q.x,q.y,max z q.z⟩

def comparePlan (p : RasterPlan) (reference : Plan) : IO Unit := do
  check (p.data.levels == reference.levels && p.data.spacing.toBits == reference.spacing.toBits &&
      p.data.safeZ.toBits == reference.safeZ.toBits && bits p.data.rows == bits reference.rows)
    "Actual sampled plan diverges from independent original planner"
  let indices := List.range reference.levels
  let selected ← checked (checkedSelection (.ok p) indices)
  for i in indices do
    let actual ← checked (levelPaths (.ok selected) i)
    let expected := referenceRows reference p.setup i
    check (bits actual == bits expected) s!"Raw local row/point/z mismatch at level {i}"
    check (actual.length == reference.rows.length) "Level changed disconnected row count"
  check (isError (levelPaths (.ok p) reference.levels)) "Outside index accepted"
  check (isError (checkedSelection (.ok p) [reference.levels])) "Invalid selection accepted"
  check (isError (checkedSelection (.ok p) (List.replicate 65 0))) "Oversize list accepted"
  let shuffled ← checked (checkedSelection (.ok p) [0,0])
  check (bits (← checked (levelPaths (.ok shuffled) 0)) == bits (referenceRows reference p.setup 0))
    "Repeated explicit level altered geometry"

def independent : IO Unit := do
  let f := Symbolic.reify fun a b c =>
    let ab := Symbolic.Expr.unary .abs
    max (ab (a+Symbolic.Expr.lit 0.6)-Symbolic.Expr.lit 2.8)
      (max (ab (b-Symbolic.Expr.lit 0.4)-Symbolic.Expr.lit 1.8) (ab (c+Symbolic.Expr.lit 0.6)-Symbolic.Expr.lit 2.1))
  let p ← checked (sampledPlan f 9 1.2 1.3 1.6 (-2.0) 0.15 2 2)
  let ref ← checked (CAD.plan f.run p.setup p.face)
  comparePlan p ref
  let indices := [2,0,1]
  let selected ← checked (checkedSelection (.ok p) indices)
  let paths ← indices.mapM (fun i => checked (levelPaths (.ok selected) i))
  let groups ← paths.mapM (fun row => checked (indexedSweepGroup 2 (.ok row) p.setup.radius))
  let actual ← checked (CamReview.prepare (.grouped (CamReview.group "Asymmetric review"
    (groups.zipIdx.map (fun (g,i) => CamReview.leaf s!"Level {indices[i]!}" (.ok g))))))
  let referenceGroups ← indices.mapM fun i =>
    checked (OrientedPaths.ofIndexed (.right) (referenceRows ref p.setup i))
  let reference ← checked (prepareOriented (referenceGroups.map (·,p.setup.radius)))
  check (actual.world.pack.data == reference.pack.data && actual.world.rowCounts == reference.rowCounts)
    "Asymmetric world ordered sweep reference mismatch"
  let some spans := actual.spans | throw (IO.userError "Missing review hierarchy")
  let mut first := 0
  for i in [:indices.length] do
    let count := (paths[i]!).foldl (fun n row => n+CamReview.rowCount row) 0
    check ((spans.at? [i]).any (fun s => s.span == ⟨first,count⟩)) "Wrong explicit reordering span"
    for localCount in [0,count/2,count] do
      check ((actual.world.prefix (first+localCount)).pack.data ==
          (reference.prefix (first+localCount)).pack.data)
        "Selected scope discarded preceding cuts"
    first := first+count
  IO.println s!"PASS independent asymmetric indexed field: {describe (.ok p)}, selected reordering {indices}, total sweeps {actual.world.sweeps.length}"

def replaceControl (d : Document) (name : String) (value : Value) : IO Document := do
  let (id,v) ← checked (CamExport.uniqueNamedCell d name)
  let .record fields := v | throw (IO.userError "Expected named graph value")
  let replaced := Value.ofKind Kinds.valueWrapper (((fields.toList.filter fun (k,_) => k != Kinds.isa && k != Kinds.value)) ++ [(Kinds.value,value)])
  return {d with cells := d.cells.insert id replaced}

unsafe def actualPlan (rt : Run.Runtime) (doc : Document) : IO Answer :=
  CamExport.eval rt doc "topRasterPlan" [] Answer (mkConst ``Answer)

unsafe def actualTree (rt : Run.Runtime) (doc : Document) : IO CamReview.AuthoredTree :=
  CamExport.eval rt doc "topSetupReview" [] CamReview.AuthoredTree (mkConst ``CamReview.AuthoredTree)

unsafe def actualNominal (rt : Run.Runtime) (doc : Document) : IO Symbolic.Field :=
  CamExport.eval rt doc "nominalField" [] Symbolic.Field (mkConst ``Symbolic.Field)

unsafe def graph (rt : Run.Runtime) (doc : Document) : IO Unit := do
  let p ← checked (← actualPlan rt doc)
  let f ← actualNominal rt doc
  let ref ← checked (CAD.plan f.run p.setup p.face)
  comparePlan p ref
  let t ← actualTree rt doc
  let actual ← checked (CamReview.prepare (.grouped t))
  let indices := [0,1,2,3]
  let paths ← checked (← CamExport.eval rt doc "knurling paths" [] CAD.PathAnswer (mkConst ``CAD.PathAnswer))
  let rough ← indices.mapM (fun i => checked (OrientedPaths.ofIndexed .top (referenceRows ref p.setup i)))
  let a ← checked (OrientedPaths.ofIndexed .top (paths.take 9))
  let b ← checked (OrientedPaths.ofIndexed .top (paths.drop 9))
  let reference ← checked (prepareOriented ((rough.map (·,p.setup.radius))++[(a,1.5),(b,1.5)]))
  check (actual.world.pack.data == reference.pack.data && actual.world.rowCounts == reference.rowCounts)
    "Actual GID grouped raster+finish differs from independent exact rows/reference"
  let some spans := actual.spans | throw (IO.userError "Missing actual authored operation groups")
  let roughCount := p.segmentCount*indices.length
  check ((spans.at? [0]).any (·.span == ⟨0,roughCount⟩) &&
    (spans.at? [1]).any (·.span == ⟨roughCount,1296⟩))
    "Actual authored top setup boundaries invalid"
  check ((actual.world.prefix roughCount).pack.data == (reference.prefix roughCount).pack.data)
    "At finish start, earlier rough review was not retained"
  for (name,value) in [("material",Value.text "Brass C360"),("knurl density",Value.u64 8)] do
    let changed ← replaceControl doc name value
    let p' ← checked (← actualPlan rt changed)
    let t' ← actualTree rt changed
    let world' ← checked (CamReview.prepare (.grouped t'))
    check (bits p'.data.rows == bits p.data.rows && p'.data.levels == p.data.levels &&
      (world'.world.prefix roughCount).pack.data == (actual.world.prefix roughCount).pack.data)
      s!"Unrelated {name} changed sampled geometric plan or prior raster"
    if name == "material" then check (world'.world.pack.data == actual.world.pack.data) "Material altered cuts"
    else check (world'.world.sweeps.length == roughCount+2160) "Density failed to change only shared finishing strategy"
  let changed ← replaceControl doc "raster review layer height · mm" (Value.f64 8)
  let p' ← checked (← actualPlan rt changed)
  check (p'.data.levels == 2 && bits p'.data.rows == bits p.data.rows) "Depth selection did not preserve independent target rows"
  check (isError (CamReview.prepare (.grouped (← actualTree rt changed)))) "Explicit now-invalid authored indices silently truncated"
  let changed ← replaceControl doc "independent blank · mm" (Value.f64 34)
  let p' ← checked (← actualPlan rt changed)
  check (p'.data.levels == 5 && bits p'.data.rows != bits p.data.rows) "Changed stock did not regenerate plan"
  check (Symbolic.exportExpr (← actualNominal rt changed).expression == Symbolic.exportExpr f.expression)
    "Changed initial blank changed nominal field"
  let large ← checked (sampledPlan f 32 1.5 0.8 2 0 0.05 5 0)
  check (isError (checkedSelection (.ok large) (List.replicate 64 0))) "Cumulative segment preflight exceeded quietly"
  IO.println s!"PASS actual GID top setup: {describe (.ok p)}; rough {roughCount}, finish1296, total{actual.world.sweeps.length}; parity, explicit index invalidation, material/density independence and blank edits"

end Progred.RasterReviewCheck

open Lean in
unsafe def main (args : List String) : IO Unit := do
  Progred.RasterReviewCheck.independent
  let rt ← if args.contains "--interpret" then do
    enableInitializersExecution
    initSearchPath (← findSysroot) [".lake/build/lib/lean"]
    pure (⟨← importModules #[{module := `Init},{module := `Progred.Prelude}] {} (loadExts := true),true⟩ : Progred.Run.Runtime)
  else Progred.Run.Runtime.load
  let doc ← Progred.CamExport.readDoc "examples/fidget-cube-ideal-timeline.gid"
  Progred.RasterReviewCheck.graph rt doc
