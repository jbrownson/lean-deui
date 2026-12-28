import Progred.IdealTimeline

namespace Progred.IdealTimeline.CoreCheck
open Progred.CAD Progred.CAD.IdealSweep Progred.IdealTimeline
def rayFilm (scene : Scene) (base : Field) (o : Point) (size : Float) (initial : Nat) :
    Except String (Array AnchoredRay) := do
  let (_,a) ← ensure scene base o size initial #[]
  let mut v := a
  for k in [:scene.count+1] do
    let (_,next) ← ensure scene base o size k v
    v := next
  return v

def samePoint (a b : Point) : Bool :=
  [a.x.toBits,a.y.toBits,a.z.toBits] == [b.x.toBits,b.y.toBits,b.z.toBits]

def sameHit : Option RayEntry → Option RayEntry → Bool
  | none,none => true
  | some a,some b => samePoint a.insidePoint b.insidePoint &&
    match a.outsidePoint,b.outsidePoint with
    | none,none => true
    | some x,some y => samePoint x y
    | _,_ => false
  | _,_ => false

def checked {α : Type} : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError e)

def check (b : Bool) (m : String) : IO Unit := unless b do throw (IO.userError m)

def test : IO Unit := do
  let base : Field := union (translate (cuboid 8 5 7) (-0.4) 0.2 0.8)
    (translate (sphere 3) 2.5 (-1.7) (-0.6))
  let a ← checked (ToolAxis.ofDirection ⟨1,0,1⟩)
  let b ← checked (ToolAxis.ofDirection ⟨0,1,0.7⟩)
  -- This row intentionally has 17 segments, forcing several tree
  -- levels; arbitrary index offsets must never double-count local IDs.
  let long : Row := (List.range 18).map fun i => ⟨-3+0.35*i.toFloat,-1,1+0.1*i.toFloat⟩
  let rowA : Rows := [long,[],[⟨3,0,1⟩,⟨2,1,2.2⟩],[⟨-2,1,2⟩]]
  let rowB : Rows := [[⟨1,-3,-1⟩,⟨1,-1,-1⟩,⟨2,-0.5,0.5⟩],[⟨-1,1,0⟩,⟨-1,2.2,0⟩]]
  let world := rowSweeps a rowA 1.1 ++ rowSweeps b rowB 0.65
  let generic ← checked (prepareOriented [(⟨a,rowA⟩,1.1),(⟨b,rowB⟩,0.65)])
  check (rowKey generic.sweeps == rowKey world.flatten) "World preparation orphaned a row or altered centre bits"
  for k in [:generic.sweeps.length+1] do
    check (rowKey (generic.prefix k).sweeps == rowKey (generic.sweeps.take k)) "Exact world prefix seam failed"
  let scene ← checked (compile world)
  let sweeps := scene.flat
  let size : Float := 12
  let res := 16
  let mut films := #[]
  let mut n := 0
  for j in [:res] do
    for i in [:res] do
      let o := origin size res i j
      let film ← checked (rayFilm scene base o size (scene.count/2))
      films := films.push film
      n := n+film.size
      for k in [:scene.count+1] do
        let f := removeSweeps base (sweeps.take k)
        let r := (available film k).get!
        let ref := (traceChecked f o direction (size*0.95) 32).toOption.join
        check (sameHit r.certificate.hit ref) s!"Trace bits failed ({i},{j}) K={k}"
        let selected ← checked (selectedAnchor scene base o direction (size*0.95) k)
        check (sameHit selected.hit ref) "Selected-prefix trace bits differ"
        let lit ← checked (selectedLighting scene base selected size k)
        match lit,directLighting r k with
        | some x,some y => check (sameLighting x y) "Selected-prefix normal light bits differ"
        | none,none => pure ()
        | _,_ => throw (IO.userError "Selected-prefix hit/light mismatch")
  for k in [:scene.count+1] do
    for material in ["Aluminum 6061","Brass C360"] do
      let reference := render (removeSweeps base (sweeps.take k)) size material res
      let pixels := films.map (fun f => shade (available f k).get! material k)
      check (pixels == reference) s!"Full asymmetric pixel parity failed K={k}"
      let direct := films.map (fun f => directShade (available f k).get! material k)
      check (pixels == direct) "Lighting event compilation differs from six direct scalar streams"
  let edited ← checked (compile world.reverse scene.rows)
  check (edited.reused == world.length) "Exact unchanged row summary lost"
  for j in [:9] do
    for i in [:9] do
      for l in [:9] do
        let p : Point := ⟨i.toFloat-4,j.toFloat-4,l.toFloat-4⟩
        for s in [scene,edited] do
          let film := s.scalar (base.at p) p
          let life ← checked (s.life base p)
          for k in [:s.count+1] do
            let f := removeSweeps base (s.flat.take k)
            check ((film.at k).toBits == (f.at p).toBits) "Scalar record bits differ"
            check ((s.selectedScalar (base.at p) p k).toBits == (f.at p).toBits) "Selected-prefix scalar bits differ"
            check ((life.classify k ⟨0,s.count+1⟩).1 == decide (f.at p ≤ 0)) "First removal membership differs"
  IO.println s!"GENERAL ideal {scene.count} segments, {scene.rows.size} rows, {res*res} exact rays, {n} anchored intervals; all prefixes and two materials exact; row reorder retained {edited.reused}"
  let zero : Field := fun _ _ _ => Float.ofBits 0x8000000000000000
  let tiny : BallSweep := ⟨⟨⟨0,0,0⟩,⟨0,0,0⟩⟩,1⟩
  let tangent ← checked (compile [[tiny,tiny]])
  for p in [⟨1,0,0⟩,⟨0,0,0⟩,⟨1.1,0,0⟩] do
    let h := tangent.scalar (zero.at p) p
    for k in [:tangent.count+1] do
      check ((h.at k).toBits == ((removeSweeps zero (tangent.flat.take k)).at p).toBits &&
        (tangent.selectedScalar (zero.at p) p k).toBits == (h.at k).toBits)
        "Signed zero/tangent scalar parity failed"
  check ((compile (List.replicate 4097 [])).isOk == false) "Row budget not enforced"
  IO.println "Tangent, zero, stationary/repeated and row-budget checks passed."


end Progred.IdealTimeline.CoreCheck

def main : IO Unit := Progred.IdealTimeline.CoreCheck.test
