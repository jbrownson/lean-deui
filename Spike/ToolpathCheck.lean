import Progred.Toolpaths
open Progred.CAD

def verifyPath (b : Bool) (s : String) : IO Unit :=
  unless b do throw (IO.userError s)

def nearPoint (p q : Point) : Bool :=
  (p.x-q.x).abs < 1e-10 && (p.y-q.y).abs < 1e-10 && (p.z-q.z).abs < 1e-10

def main : IO Unit := do
  let row1 : Row := [⟨-4,0,0⟩,⟨-2,0,0⟩]
  let row2 : Row := [⟨2,0,0⟩,⟨4,0,0⟩]
  let paths := [row1,row2]
  for face in [Face.top,.bottom,.right,.left,.front,.back] do
    let .ok grouped := OrientedPaths.ofIndexed face paths
      | throw (IO.userError "Indexed orientation rejected")
    let .ok sweeps := grouped.sweeps 0.5
      | throw (IO.userError "Sweeps rejected")
    verifyPath (sweeps.length == 2) "A connector was added between rows"
    for p in paths.flatten do
      let world := face.point p
      verifyPath (nearPoint (face.localPoint world) p) "World/local frame mismatch"
      let centre := face.point (p.add ⟨0,0,0.5⟩)
      verifyPath ((sweptVolume sweeps).at centre ≤ -0.49999) "Swept ball centre uses wrong axis"
    let between := face.point ⟨0,0,0.5⟩
    verifyPath ((sweptVolume sweeps).at between > 0) "Gap between rows erased"
    let cutter := face.point ⟨-3,0,0.5⟩
    verifyPath ((removeSweeps (cuboid 10 10 10) sweeps).at cutter > 0) "Removal did not remove swept centre"
    verifyPath ((addSweeps (fun _ _ _ => 1) sweeps).at cutter < 0) "Deposition did not add swept centre"
  let .ok tilted := ToolAxis.ofDirection ⟨1,0,1⟩
    | throw (IO.userError "45-degree direction rejected")
  let contact : Point := ⟨0,0,0⟩
  let tip := ballTipAlong contact ⟨0,0,1⟩ tilted 1 0.2
  let sweep := BallSweep.along tilted ⟨tip,tip⟩ 1
  verifyPath (nearPoint sweep.centres.start ⟨0,0,0.8⟩)
    "Tilted ball centre doesn't match compensated contact"
  verifyPath (match ToolAxis.ofDirection ⟨0,0,0⟩ with | .error _ => true | _ => false) "Zero axis accepted"
  verifyPath (match ToolAxis.ofDirection ⟨0,0,0/0⟩ with | .error _ => true | _ => false) "Nonfinite axis accepted"
  IO.println "Six indexed frames, disconnected path groups, tilted ball sweep, additive/removal field composition checked."
