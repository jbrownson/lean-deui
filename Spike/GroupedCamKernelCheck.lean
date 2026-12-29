import Progred.CamReview

/-! Independent numerical reference and negative budgets for general ordered
world sweeps. No machine path interpolation or physical behavior inferred. -/
namespace Progred.GroupedCamKernelCheck
open CAD CAD.IdealSweep

def checked {α : Type} : Except String α → IO α
  | .ok x => pure x
  | .error e => throw (IO.userError e)

def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

def isError : Except String α → Bool
  | .error _ => true
  | .ok _ => false

def run : IO Unit := do
  let a ← checked (ToolAxis.ofDirection ⟨1,0,1⟩)
  let b ← checked (ToolAxis.ofDirection ⟨0,1,0.7⟩)
  let rowsA : Rows := [[⟨-3,-1,1⟩,⟨-1,-1,1.1⟩],[],[⟨1,2,0.5⟩]]
  let rowsB : Rows := [[⟨3,-3,-1⟩,⟨3,-2,-1⟩,⟨4,-2,0.5⟩],[⟨-2,3,0⟩,⟨-2,4,0⟩]]
  let ga : CAD.SweepGroupAnswer := .ok (⟨a,rowsA⟩,1.1)
  let gb : CAD.SweepGroupAnswer := .ok (⟨b,rowsB⟩,0.65)
  let tree := CamReview.group "All" [
    CamReview.group "Earlier" [CamReview.leaf "A" ga,CamReview.group "Empty" []],
    CamReview.group "Later" [CamReview.leaf "B" gb]]
  let p ← checked (CamReview.prepare (.grouped tree))
  let reference ← checked (prepareOriented [(⟨a,rowsA⟩,1.1),(⟨b,rowsB⟩,0.65)])
  check (p.world.pack.data == reference.pack.data && p.world.rowCounts == #[1,0,1,2,1])
    "Grouped world differs from independently ordered world/disconnected row reference"
  let some spans := p.spans | throw (IO.userError "Missing bounded group spans")
  for (path,first,count) in [([],0,5),([0],0,2),([0,0],0,2),([0,1],2,0),([1],2,3),([1,0],2,3)] do
    check (((spans.at? path).map (·.span)) == some ⟨first,count⟩) s!"Wrong scope {path}"
    for partCount in List.range (count+1) do
      check ((p.world.prefix (first+partCount)).pack.data == (reference.prefix (first+partCount)).pack.data)
        s!"Absolute prefix lost prior cuts: scope {path} local {partCount}"
  check ((spans.at? [1,2]).isNone) "Unknown child returned a span"
  check p.producers.isEmpty "Unobserved authored leaves unexpectedly gained sources"
  let source : Location := ⟨.cell (cell! "90b99b4aa07e9b8c52520f0ed87b78dd"),[]⟩
  let observed := CamReview.group "All" [
    CamReview.observedLeaf "One" (Producer.capture source ga),
    CamReview.observedLeaf "Two" (Producer.capture source gb)]
  let observedResult ← checked (CamReview.prepare (.grouped observed))
  check (observedResult.producers == [([0],source),([1],source)] &&
    observedResult.world.pack.data == reference.pack.data)
    "Two execution positions must retain one source without changing geometric order"
  let flat ← checked (CamReview.prepare (.flat [ga,gb]))
  check (flat.spans.isNone && flat.world.pack.data == p.world.pack.data) "Flat compatibility changed"
  let invalid := CamReview.leaf "Invalid" (.error "bad")
  check (isError (CamReview.prepare (.grouped (CamReview.group "All" [tree,invalid]))))
    "Invalid leaf was partially accepted"
  let deep := (List.range 9).foldl (fun t _ => CamReview.group "Depth" [t]) tree
  check (isError (CamReview.prepare (.grouped deep))) "Deep tree accepted"
  check (isError (CamReview.prepare (.grouped (CamReview.group "Wide" (List.replicate 9 tree)))))
    "Too many children accepted"
  let manyRows : CAD.SweepGroupAnswer := .ok (⟨a,List.replicate 4096 [⟨1,0,0⟩]⟩,1.0)
  check (isError (CamReview.prepare (.grouped (CamReview.group "Over" [CamReview.leaf "Max" manyRows,CamReview.leaf "A" ga]))))
    "Cumulative row budget ignored"
  let badRadius : CAD.SweepGroupAnswer := .ok (⟨a,rowsA⟩,0.0)
  check (isError (CamReview.prepare (.grouped (CamReview.leaf "zero radius" badRadius))))
    "Invalid radius accepted"
  IO.println "PASS asymmetric mixed-axis/radius disconnected groups, all absolute scopes/prefixes, flat compatibility, depth/child/row/radius/leaf rejection."

end Progred.GroupedCamKernelCheck

def main : IO Unit := Progred.GroupedCamKernelCheck.run
