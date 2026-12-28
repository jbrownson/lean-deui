import Progred.IdealLocality
import Progred.CamExport
import Lean

namespace Progred.IdealLocalityCheck
open Progred Lean CAD CAD.IdealSweep

def check (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

def checked {α : Type} : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError e)

unsafe def requestFor (rt : Run.Runtime) (path : String) : IO Prelude.IdealTimelineRequest := do
  let doc ← CamExport.readDoc path
  match ← CamExport.eval rt doc "ideal knurled surface preview" [] Prelude.LayerOutput
      (mkConst ``Prelude.LayerOutput) with
  | .idealTimeline r => pure r
  | _ => throw (IO.userError "Missing actual authored ideal timeline")
def asymmetric : IO Prelude.IdealTimelineRequest := do
  let a ← checked (ToolAxis.ofDirection ⟨1,0,1⟩)
  let b ← checked (ToolAxis.ofDirection ⟨0,1,0.7⟩)
  let long : Row := (List.range 18).map fun i => ⟨-3+0.35*i.toFloat,-1,1+0.1*i.toFloat⟩
  let rowA : Rows := [long,[],[⟨3,0,1⟩,⟨2,1,2.2⟩],[⟨-2,1,2⟩]]
  let rowB : Rows := [[⟨1,-3,-1⟩,⟨1,-1,-1⟩,⟨2,-0.5,0.5⟩],[⟨-1,1,0⟩,⟨-1,2.2,0⟩]]
  -- Asymmetric algebraic field: offset cuboid union a quadratic sphere.
  -- Its sign is a sphere but the scalar is deliberately not an SDF.
  let base := Symbolic.reify fun x y z =>
    let lit := Symbolic.Expr.lit
    let a := max (Symbolic.Expr.unary .abs (x+lit 0.4)-4)
      (max (Symbolic.Expr.unary .abs (y-lit 0.2)-lit 2.5) (Symbolic.Expr.unary .abs (z-lit 0.8)-lit 3.5))
    let b := (x-lit 2.5)*(x-lit 2.5)+(y+lit 1.7)*(y+lit 1.7)+(z+lit 0.6)*(z+lit 0.6)-9
    min a b
  return ⟨base,12,"Brass C360",.flat [.ok (⟨a,rowA⟩,1.1),.ok (⟨b,rowB⟩,0.65)],24⟩

def sameBits (a b : FloatArray) : Bool :=
  a.size == b.size && (List.range a.size).all (fun i => a[i]!.toBits == b[i]!.toBits)

def sameMesh (a b : Option OrbitSurface.Surface) : Bool :=
  match a,b with
  | none,none => true
  | some a,some b => a.mesh == b.mesh
  | _,_ => false

/-- The direct reference constructs the independently selected world BVH
once; it is not the chronological incremental algorithm or its samples. -/
def direct (r : Prelude.IdealTimelineRequest) (world : SweepRows) (w k : Nat) :
    IO OrbitSurface.Lattice := do
  let ref ← IO.mkRef ((world.prefix k).build)
  let volume ← ref.get
  let some lattice ← OrbitSurface.samplePrepared (IdealLocality.keyOf r world k)
    (volume.field r.field.run) r.size w (pure true) | throw (IO.userError "Independent ideal selected volume")
  return lattice

def exercise (r : Prelude.IdealTimelineRequest) (w : Nat) (queries : List Nat) : IO Unit := do
  let world ← checked (IdealTimeline.prepare r)
  let scene ← checked (IdealTimeline.compile world.rows)
  let base := (← NativeExactField.prepare r.field).getD r.field.run
  let first ← direct r world w (queries.headD 0)
  let some start := IdealLocality.Frame.ofLattice first r.size (queries.headD 0) |
    throw (IO.userError "Missing first locality frame")
  let mut frame := start
  let mut localCount := 0
  let mut fallbackCount := 0
  for k in queries.drop 1 do
    let clock ← IO.monoNanosNow
    let changed ← IdealLocality.refresh r world scene base k frame (pure true)
    let elapsed := ((← IO.monoNanosNow)-clock)/1000
    let expected ← direct r world w k
    if max k frame.atTime-min k frame.atTime > IdealLocality.maxChangedSweeps then
      check changed.isNone "Distant seek tried an unbounded certificate"
      let some fresh := IdealLocality.Frame.ofLattice expected r.size k | throw (IO.userError "Missing exact fallback")
      frame := fresh
      fallbackCount := fallbackCount+1
    else
      let some (updated,counts) := changed | throw (IO.userError "Selected local refresh unexpectedly failed")
      check (sameBits updated.lattice.values expected.values &&
        updated.lattice.reused == w^3-counts.dirty) "Local selected direct world scalar raw bits differ"
      let a ← OrbitSurface.mesh updated.lattice (pure true)
      let b ← OrbitSurface.mesh expected (pure true)
      check (sameMesh a b) "Local selected direct indexed mesh differs"
      IO.println s!"LOCAL selected={frame.atTime}->{k} w={w} dirty={counts.dirty} changed={counts.changed} retained={updated.lattice.reused} us={elapsed}"
      frame := updated
      localCount := localCount+1
  let canceled ← IdealLocality.refresh r world scene base 0 frame (pure false)
  check canceled.isNone "Obsolete locality query escaped"
  let wrongSize ← IdealLocality.refresh {r with size := r.size+1} world scene base frame.atTime frame (pure true)
  check wrongSize.isNone "Another authored geometry reused old selected lattice"
  let wrongScene ← checked (IdealTimeline.compile world.rows.reverse)
  if wrongScene.rows.map (·.key) != scene.rows.map (·.key) then
    let rejected ← IdealLocality.refresh r world wrongScene base frame.atTime frame (pure true)
    check rejected.isNone "A scene with reordered world rows reused old selected lattice"
  IO.println s!"PASS sweeps={scene.count} rows={scene.rows.size} local_queries={localCount} distant_fallback={fallbackCount}"

end Progred.IdealLocalityCheck

open Progred.IdealLocalityCheck in
unsafe def main : IO Unit := do
  let rt ← Progred.Run.Runtime.load
  let cube ← requestFor rt "examples/fidget-cube-ideal-timeline.gid"
  let world ← checked (Progred.IdealTimeline.prepare cube)
  let k := world.sweeps.length/2
  exercise cube 33 [k,k+1,k,k+72,k-72,0,world.sweeps.length,k,k+1]
  let authored ← requestFor rt "tests/fixtures/asymmetric-ideal.gid"
  let world ← checked (Progred.IdealTimeline.prepare authored)
  let n := world.sweeps.length
  exercise authored 17 ((List.range (n+1)) ++ (List.range (n+1)).reverse)
  let a ← asymmetric
  let world ← checked (Progred.IdealTimeline.prepare a)
  let n := world.sweeps.length
  exercise a 33 ((List.range (n+1)) ++ (List.range (n+1)).reverse ++ [n/2,n,0])
