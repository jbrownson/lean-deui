import Progred.CAD
open Progred CAD

def checkReview (b : Bool) (label : String) : IO Unit :=
  unless b do throw (IO.userError label)

def setup : Setup := ⟨10,1,1,4,-4,0.02,2⟩
def cutting : Cutting := ⟨120,20,5000⟩

def expectFailure (label : String) (s : Setup := setup) (f : Field := cuboid 8 8 8)
    (finish : PathAnswer := .ok []) (c : Cutting := cutting) : IO Unit := do
  match reviewProgram f s .top c finish with
  | .ok _ => throw (IO.userError s!"Accepted invalid program: {label}")
  | .error _ => pure ()

def main : IO Unit := do
  let f := cuboid 8 8 8
  let result := reviewProgram f setup .top cutting (.ok [[⟨0,0,4⟩,⟨1,1,4⟩]])
  let .ok program := result | throw (IO.userError "Failed valid program")
  checkReview (program.finish.length == 1)
    "Valid program was not stored as typed rows"
  expectFailure "NaN field" setup (fun _ _ _ => 0/0)
  expectFailure "Infinity field" setup (fun _ _ _ => 1/0)
  expectFailure "Clipped inside start" setup (cuboid 50 50 50)
  expectFailure "Out of stock" setup (cuboid 8 8 11)
  expectFailure "Empty sampled target" setup (fun _ _ _ => 1)
  expectFailure "Below floor" setup f (.ok [[⟨0,0,-4.01⟩]])
  expectFailure "XY outside envelope" setup f (.ok [[⟨6.01,0,0⟩]])
  expectFailure "Above clearance" setup f (.ok [[⟨0,0,7.01⟩]])
  expectFailure "Nonfinite finishing target" setup f (.ok [[⟨0/0,0,0⟩]])
  expectFailure "Invalid authored paths" setup f (.error "Invalid input")
  expectFailure "Invalid cutting feed" setup f (.ok []) ⟨0,40,5000⟩
  expectFailure "Allowance exceeds clearance" {setup with allowance := 8}
  expectFailure "Invalid radius" {setup with radius := 0}
  let .ok (some entry) := traceChecked f ⟨0,0,0⟩ ⟨0,0,1⟩ 6
    | throw (IO.userError "Missing ray bracket")
  let some upper := entry.outsidePoint | throw (IO.userError "Missing outside end")
  checkReview (entry.insidePoint.z ≤ 4 && upper.z > 4 && upper.z-entry.insidePoint.z < 0.001)
    "Observed bracket crosses actual upper surface"
  let .ok (some clipped) := traceChecked f ⟨0,0,0⟩ ⟨0,0,1⟩ 2
    | throw (IO.userError "Missing clipped hit")
  checkReview clipped.outsidePoint.isNone "Clipped hit incorrectly manufactured outside end"
  IO.println "Typed review program: valid program, 13 rejected inputs, sampled ray bracket and clipped hit checked."
