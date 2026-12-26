import Progred.CAD

/-! Numerical checks of the actual continuous spherical sweep kernel.
The path-boundary law is stated and proved in CAD.lean; the geometric
identities below use floating-point arithmetic and numerical tolerances.
This does not test the shank, fixture, machine, or arbitrary NC moves. -/

open Progred.CAD

private def check (p : Bool) (label : String) : IO Unit :=
  unless p do throw (IO.userError label)

private def near (a b : Float) (tol : Float := 0.000001) : Bool :=
  (a-b).abs < tol

private def someNear (a : Option Float) (b : Float) (tol : Float := 0.000001) : Bool :=
  match a with
  | some x => near x b tol
  | none => false

def swept (a b : Point) (r : Float) : BallSweep :=
  BallSweep.fromTips ⟨a,b⟩ r

private def minimum? (a b : Option Float) : Option Float :=
  match a,b with
  | some a,some b => some (min a b)
  | some a,none | none,some a => some a
  | none,none => none

/-- Numerical reference: union a large number of densely placed balls.
It is independent of the analytic minimizer, and intentionally conservative
about tangencies between the discrete sample positions. -/
def denseLower (s : BallSweep) (x y : Float) (samples : Nat) : Option Float := Id.run do
  let mut result := none
  let a := s.centres.start
  let b := s.centres.stop
  for i in [:samples+1] do
    let t := i.toFloat/samples.toFloat
    let centre := a.scale (1-t) |>.add (b.scale t)
    result := minimum? result (ballLower centre s.radius x y)
  return result

def main : IO Unit := do
  let horizontal := swept ⟨-1,0,2⟩ ⟨1,0,2⟩ 0.25
  check (someNear (horizontal.lower 0 0) 2) "Continuous sweep covers space between disjoint endpoint balls"
  check (someNear (horizontal.lower 0 0.125) (2.25-Float.sqrt (0.25*0.25-0.125*0.125)))
    "Horizontal cross-section lower hemisphere"
  check ((horizontal.lower 0 0.26).isNone) "Outside transverse footprint"
  check ((horizontal.lower 1.26 0).isNone) "Outside endpoint footprint"
  check (someNear (horizontal.lower 1.125 0) (2.25-Float.sqrt (0.25*0.25-0.125*0.125)))
    "Endpoint spherical cap"
  let sloped := swept ⟨0,0,0⟩ ⟨2,0,2⟩ 0.5
  check (someNear (sloped.lower 1 0) (1.5-0.5*Float.sqrt 2)) "Interior stationary point on sloped segment"
  let vertical := swept ⟨1,2,8⟩ ⟨1,2,3⟩ 1
  check (someNear (vertical.lower 1 2) 3) "Vertical sweep minimum at lower endpoint"
  let stationary := swept ⟨1,2,3⟩ ⟨1,2,3⟩ 1
  check (someNear (stationary.lower 1 2) 3) "Stationary sweep"
  let rows : List Progred.CAD.Row := [[⟨-1,0,0⟩], [⟨1,0,0⟩]]
  let segments := (pathSegments rows).toArray
  check (near (stockHeight 5 0.2 0 0 segments) 5) "Separate rows never have a phantom linking cut"
  let mut tested := 0
  let mut capsuleBoundary := 0
  let mut compared := 0
  for (start, stop) in ([(⟨-1,-0.5,0.3⟩,⟨1,1,1.7⟩),
      (⟨0.2,-1,2⟩,⟨0.1,1,-0.5⟩),(⟨-1,0.2,2⟩,⟨-1,0.2,-1⟩),
      (⟨0.5,0.5,1.5⟩,⟨0.5,0.5,1.5⟩)] : List (Point × Point)) do
    let sweep := swept start stop 0.8
    let mid := start.scale 0.5 |>.add (stop.scale 0.5)
    let first := swept start mid 0.8
    let second := swept mid stop 0.8
    let reversed := swept stop start 0.8
    for ix in [:11] do
      for iy in [:11] do
        let x := -1.8+ix.toFloat*0.36
        let y := -1.8+iy.toFloat*0.36
        let result := sweep.lower x y
        let split := minimum? (first.lower x y) (second.lower x y)
        check (match result,split with
          | none,none => true
          | some a,some b => near a b
          | _,_ => false) s!"Subdivision changes the sweep: {x}, {y}"
        check (match result,reversed.lower x y with
          | none,none => true
          | some a,some b => near a b
          | _,_ => false) s!"Reversal changes the sweep: {x}, {y}"
        if let some z := result then
          check (near (sweep.field x y z) 0 0.00001)
            s!"Height is not on capsule boundary: {x}, {y}, {z}"
          check (sweep.field x y (z-0.0001) > 0)
            s!"Point below lower envelope is inside capsule: {x}, {y}, {z}"
          capsuleBoundary := capsuleBoundary+1
        let dense := denseLower sweep x y 1024
        if let some reference := dense then
          check (result.any fun z => z ≤ reference+0.000001 && reference-z ≤ 0.006)
            s!"Analytic sweep differs from dense reference at {x}, {y}: {result}, {reference}"
          compared := compared+1
        tested := tested+1
  IO.println s!"Sweep checks: {tested} reversal/subdivision, {capsuleBoundary} 3D boundary, {compared} dense references; no phantom links."
