import Progred.CamExport
import Progred.ColumnSpecialization
import Lean.Data.Json

#print axioms Progred.Symbolic.Expr.freezeCoords_correct
#print axioms Progred.Symbolic.Expr.freezeInterpret_correct

/-! Actual authored fields and typed review program; no duplicated geometry.
The isolated candidate differs only in per-column exact symbolic staging. -/
open Lean Progred
namespace Progred.ColumnCheck

def checkColumn (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

def namedValue (doc : Document) (name : String) : IO Value := do
  let some (_,v) := CamExport.namedCell doc name | throw (IO.userError s!"Missing {name}")
  let some value := v.field? Kinds.value | throw (IO.userError "Not a control")
  return value

def replaceControl (doc : Document) (name : String) (value : Value) : IO Document := do
  let some (id,v) := CamExport.namedCell doc name | throw (IO.userError s!"Missing {name}")
  let .record fields := v | throw (IO.userError "Not a control")
  let changed := Value.ofKind Kinds.valueWrapper
    ((fields.toList.filter fun (k,_) => k != Kinds.isa && k != Kinds.value) ++ [(Kinds.value,value)])
  return {doc with cells := doc.cells.insert id changed}

unsafe def fieldFor (rt : Run.Runtime) (doc : Document) : IO Symbolic.Field := do
  let args ← ["size · mm","chamfer · mm","control point depth · mm"].mapM (namedValue doc)
  CamExport.eval rt doc "fidget cube" args Symbolic.Field (mkConst ``Symbolic.Field)

unsafe def programFor (rt : Run.Runtime) (doc : Document) : IO CAD.ReviewProgram := do
  let p ← CamExport.eval rt doc "machining program" [Value.u64 0]
    CAD.ProgramResult (mkConst ``CAD.ProgramResult)
  match p with
  | .ok result => pure result
  | .error msg => throw (IO.userError msg)

def pointBits (p : CAD.Point) : UInt64 × UInt64 × UInt64 :=
  (p.x.toBits,p.y.toBits,p.z.toBits)

def entryBits (p : CAD.RayEntry) : (UInt64 × UInt64 × UInt64) × Option (UInt64 × UInt64 × UInt64) :=
  (pointBits p.insidePoint,p.outsidePoint.map pointBits)

def sameRay (a b : Except String (Option CAD.RayEntry)) : Bool :=
  match a,b with
  | .error x,.error y => x == y
  | .ok x,.ok y => (x.map entryBits) == (y.map entryBits)
  | _,_ => false

def sameGrid (a b : CAD.HeightGrid) : Bool :=
  a.extent.toBits == b.extent.toBits &&
  a.intervals == b.intervals && a.spacing.toBits == b.spacing.toBits &&
  (a.heights.map (Option.map Float.toBits)) == (b.heights.map (Option.map Float.toBits))

def sameGridResult (a b : Except String CAD.HeightGrid) : Bool :=
  match a,b with
  | .error x,.error y => x == y
  | .ok x,.ok y => sameGrid x y
  | _,_ => false

def samePlan (a b : CAD.Plan) : Bool :=
  a.safeZ.toBits == b.safeZ.toBits && a.stockTop.toBits == b.stockTop.toBits &&
  a.levels == b.levels && a.spacing.toBits == b.spacing.toBits &&
  (a.rows.map (List.map pointBits)) == (b.rows.map (List.map pointBits))

def getOK {α : Type} : Except String α → IO α
  | .ok x => pure x
  | .error e => throw (IO.userError e)

def localRayPoint (x y t : Float) : CAD.Point :=
  (CAD.Point.mk x y 0).add ((CAD.Point.mk 0 0 1).scale t)

/-- Compare exact field bits (NaN payload not needed for checked errors),
both entry points, and actual error classification. Every indexed face,
signed zero, ±extent, errors and clipped starts are covered. -/
def rayParity (actual : Symbolic.Field) : IO Nat := do
  let pz := Float.ofBits 0
  let nz := Float.ofBits 0x8000000000000000
  let fields : List Symbolic.Field := [
    actual,
    Symbolic.reify (fun x y z => x+y*z),
    Symbolic.reify (fun x _ _ => (1 : Symbolic.Expr) / x),
    Symbolic.reify (fun _ _ z => z),
    Symbolic.reify (fun _ _ _ => Symbolic.Expr.lit (0/0)),
    Symbolic.reify (fun _ _ _ => Symbolic.Expr.lit (1/0)),
    Symbolic.reify (fun _ _ _ => Symbolic.Expr.lit (-1)),
    Symbolic.reify (fun _ _ _ => Symbolic.Expr.lit 1)]
  let faces : List CAD.Face := [.top,.bottom,.right,.left,.front,.back]
  let xy : List (Float × Float) := [(nz,pz),(pz,nz),(0,0),(1,2),(-13.5,13.5),(17.5,17.5)]
  let mut n := 0
  let mut mismatchedFixed := 0
  for field in fields do
    for face in faces do
      for (x,y) in xy do
        let extent := 17.5
        let kernel := Symbolic.makeColumn field face x y extent
        for t in ([extent,12,1,pz,nz,-1,-12,-extent] : List Float) do
          let p := localRayPoint x y t
          let world := face.point p
          let a := field.run.at world
          let b := kernel.field p.x p.y p.z
          checkColumn (a.toBits == b.toBits || (a.isNaN && b.isNaN))
            "Per-column field changed a sampled value"
          if !(kernel.fixed.matches world) then mismatchedFixed := mismatchedFixed+1
        let ref := CAD.traceChecked (face.field field.run) ⟨x,y,0⟩ ⟨0,0,1⟩ extent 96
        let got := Symbolic.traceColumnChecked field face extent x y 96
        checkColumn (sameRay ref got) "Ray entry, outside bracket or error differs"
        n := n+1
      -- Invalid ray arguments (same checks and ordering in both).
      for (steps,extent) in ([(0,17.5),(96,0),(96,0/0),(96,1/0)] : List (Nat × Float)) do
        let ref := CAD.traceChecked (face.field field.run) ⟨0,0,0⟩ ⟨0,0,1⟩ extent steps
        let got := Symbolic.traceColumnChecked field face extent 0 0 steps
        checkColumn (sameRay ref got) "Invalid ray diagnostic differs"
        n := n+1
  -- On IEEE signed zero, a negative t gives -0 for x=-0; first positive
  -- t gets +0. The guard must fall back when the actual fixed bits differ.
  let probe := Symbolic.makeColumn (Symbolic.reify (fun x _ _ => x)) .top nz pz 1
  let negative := localRayPoint nz pz (-1)
  checkColumn (!probe.fixed.matches negative) "Signed-zero fallback not exercised"
  checkColumn ((probe.field negative.x negative.y negative.z).toBits == negative.x.toBits)
    "Signed-zero fallback did not preserve returned bits"
  checkColumn (mismatchedFixed > 0) "Expected transformed signed-zero fallback coverage"
  return n

/-- Deliberately bad stock fields exercise errors through the same checked
sampleGrid loop (outside stock, no surface, nonfinite, invalid setup). -/
def badGridParity : IO Nat := do
  let s : CAD.Setup := ⟨8,1,1,1,0,0,1⟩
  let faces : List CAD.Face := [.top,.bottom,.right,.left,.front,.back]
  let fields : List Symbolic.Field := [
    Symbolic.reify (fun _ _ _ => Symbolic.Expr.lit (-1)),
    Symbolic.reify (fun _ _ _ => Symbolic.Expr.lit 1),
    Symbolic.reify (fun _ _ _ => Symbolic.Expr.lit (0/0)),
    Symbolic.reify (fun x y z => x*x+y*y+z*z-1000)]
  let mut n := 0
  for f in fields do
    for face in faces do
      for setup in [s,{s with radius := 0}] do
        let a := CAD.sampleGrid (face.field f.run) setup
        let b := Symbolic.sampleGridFrozen f setup face
        checkColumn (sameGridResult a b) "Bad grid error differs"
        n := n+1
  return n

/-- Time a complete pure checked grid, forcing the computed array before
the clock. Do not include comparison, postprocessing or user event time. -/
def timedGrid (f : Unit → Except String CAD.HeightGrid) : IO (CAD.HeightGrid × Nat) := do
  let begin ← IO.monoMsNow
  let grid ← getOK (f ())
  let count := grid.heights.size
  checkColumn (count == (grid.intervals+1)*(grid.intervals+1)) "Incorrect grid dimensions"
  let elapsed := (← IO.monoMsNow)-begin
  return (grid,elapsed)

unsafe def benchDocument (rt : Run.Runtime) (doc : Document) (size : Nat) : IO Json := do
  let field ← fieldFor rt doc
  let review ← programFor rt doc
  let s := review.setup
  let face := review.face
  let mut originalMs : Array Nat := #[]
  let mut frozenMs : Array Nat := #[]
  let mut reference : Option CAD.HeightGrid := none
  let mut candidate : Option CAD.HeightGrid := none
  -- Two repetitions, opposite order, on the same actual field/stock.
  for backward in [false,true] do
    let (orig,ot,fast,ft) ← if backward then do
        let (f,ft) ← timedGrid (fun _ => Symbolic.sampleGridFrozen field s face)
        let (o,ot) ← timedGrid (fun _ => CAD.sampleGrid (face.field field.run) s)
        pure (o,ot,f,ft)
      else do
        let (o,ot) ← timedGrid (fun _ => CAD.sampleGrid (face.field field.run) s)
        let (f,ft) ← timedGrid (fun _ => Symbolic.sampleGridFrozen field s face)
        pure (o,ot,f,ft)
    checkColumn (sameGrid orig fast) "Actual grid differs bitwise"
    if let some prior := reference then checkColumn (sameGrid prior orig) "Original grid unstable"
    if let some prior := candidate then checkColumn (sameGrid prior fast) "Frozen grid unstable"
    originalMs := originalMs.push ot
    frozenMs := frozenMs.push ft
    reference := some orig
    candidate := some fast
    IO.println s!"COLUMN size={size} grid={orig.intervals+1} orig={ot}ms frozen={ft}ms"
  let some orig := reference | throw (IO.userError "No reference")
  let some fast := candidate | throw (IO.userError "No candidate")
  let origPlan ← getOK (CAD.planFromGrid (.ok orig) s)
  let fastPlan ← getOK (CAD.planFromGrid (.ok fast) s)
  checkColumn (samePlan origPlan fastPlan && samePlan origPlan review.raster)
    "Actual plan target rows/levels/checks differ bitwise"
  checkColumn (← getOK (CAD.sampledPlanGcodeParity review fastPlan))
    "Checked typed review postprocessor differs byte-for-byte"
  return Json.mkObj [("size",toJson size),("gridSamples",toJson orig.heights.size),
    ("rowCount",toJson origPlan.rows.length),("originalMs",toJson originalMs),
    ("specializedMs",toJson frozenMs),("gridBitwise",toJson true),
    ("planBitwise",toJson true),("reviewGcodeIdentical",toJson true)]

unsafe def run (rt : Run.Runtime) (doc : Document) : IO Json := do
  let field ← fieldFor rt doc
  let tested ← rayParity field
  let bad ← badGridParity
  let size30 ← benchDocument rt doc 30
  let larger ← replaceControl doc "size · mm" (.f64 36)
  let tested36 ← rayParity (← fieldFor rt larger)
  let size36 ← benchDocument rt larger 36
  return Json.mkObj [("verified",toJson true),("raysChecked",toJson (tested+tested36)),
    ("badGridsChecked",toJson bad),("cases",toJson #[size30,size36]),
    ("backend",toJson "exact Lean Float column specialization")]

end Progred.ColumnCheck

open Progred
unsafe def main (args : List String) : IO Unit := do
  let doc ← CamExport.readDoc (args.head?.getD "examples/fidget-cube.gid")
  let rt ← Run.Runtime.load
  let result ← ColumnCheck.run rt doc
  IO.println result.compress
