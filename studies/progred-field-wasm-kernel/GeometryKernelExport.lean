import Progred.CamExport
import Progred.Symbolic

/-! Isolated native study. Only the actual editor's authored field is exported.
The orthographic sampling grid matches CAD.render; the brackets come directly
from CAD.traceChecked, not a second analytic cube or a JS implementation. -/
open Lean Progred

namespace GeometryKernelExport

def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

def namedValue (doc : Document) (name : String) : IO Value := do
  let some (_, v) := CamExport.namedCell doc name | throw (IO.userError s!"Missing {name}")
  let some value := v.field? Kinds.value | throw (IO.userError s!"Missing value {name}")
  return value

def replaceControl (doc : Document) (name : String) (value : Value) : IO Document := do
  let some (id,v) := CamExport.namedCell doc name | throw (IO.userError s!"Missing {name}")
  let .record fields := v | throw (IO.userError "Not a control")
  let changed := Value.ofKind Kinds.valueWrapper
    ((fields.toList.filter fun (k,_) => k != Kinds.isa && k != Kinds.value) ++ [(Kinds.value,value)])
  return {doc with cells := doc.cells.insert id changed}

unsafe def fieldFor (rt : Run.Runtime) (doc : Document)
    (size chamfer depth : Float) : IO Symbolic.Field := do
  let args ← ["size · mm","chamfer · mm","control point depth · mm"].mapM (namedValue doc)
  check (decide (args = [Value.f64 size, Value.f64 chamfer, Value.f64 depth]))
    "Actual fixture controls differ from the pinned study case"
  CamExport.eval rt doc "fidget cube" args Symbolic.Field (mkConst ``Symbolic.Field)

def resolution : Nat := 96
def steps : Nat := 32
def direction : CAD.Point := ⟨0.577350269,0.577350269,0.577350269⟩
def right : CAD.Point := ⟨0.707106781,-0.707106781,0⟩
def up : CAD.Point := ⟨-0.40824829,-0.40824829,0.81649658⟩

-- Same camera and operation order as CAD.render.
def originAt (size : Float) (i j : Nat) : CAD.Point :=
  let side := size*1.52
  let pixel := side/resolution.toFloat
  let u := -side/2+(i.toFloat+0.5)*pixel
  let v := side/2-(j.toFloat+0.5)*pixel
  (right.scale u).add (up.scale v)

def sampleAt (origin : CAD.Point) (extent : Float) (k : Nat) : CAD.Point :=
  let t := if k == 0 then extent else extent-(2*extent)*k.toFloat/steps.toFloat
  origin.add (direction.scale t)

def pushBits (b : ByteArray) (v : UInt64) : ByteArray := Id.run do
  let mut out := b
  for n in [:8] do
    out := out.push ((v >>> (8*n).toUInt64).toNat.toUInt8)
  return out

def pushFloat (b : ByteArray) (v : Float) : ByteArray :=
  pushBits b v.toBits

def pushPoint (b : ByteArray) (p : CAD.Point) : ByteArray :=
  pushFloat (pushFloat (pushFloat b p.x) p.y) p.z

def writeEntry (b : ByteArray) (entry : Option CAD.RayEntry) : ByteArray :=
  match entry with
  | none => pushPoint (pushPoint (b.push 0) ⟨0,0,0⟩) ⟨0,0,0⟩
  | some hit =>
    match hit.outsidePoint with
    | none => pushPoint (pushPoint (b.push 1) hit.insidePoint) ⟨0,0,0⟩
    | some outside => pushPoint (pushPoint (b.push 2) hit.insidePoint) outside

/-- The actual production packed CAD.render Option Nat and actual projected
RGBA bytes. This tests full analytic shading, not just traced brackets.
The reserved 0x1000000 value is outside the 24-bit packed color range. -/
def exportRaster (field : Symbolic.Field) (size : Float) (folder : System.FilePath)
    (tag material : String) : IO Unit := do
  let pixels := CAD.render field.run size material resolution
  check (pixels.size == resolution*resolution && pixels.any Option.isSome &&
    pixels.any Option.isNone) "Expected shaded and background reference pixels"
  let mut raw := ByteArray.empty
  for p in pixels do
    raw := pushBits raw (p.getD 0x1000000).toUInt64
  IO.FS.writeBinFile (folder / (tag ++ "-pixels.bin")) raw
  let some rgba := Prelude.implicitRGBA field.run size material resolution
    | throw (IO.userError "Actual implicitRGBA returned none")
  check (rgba.size == resolution*resolution*4) "Unexpected RGBA byte count"
  IO.FS.writeBinFile (folder / (tag ++ "-rgba.bin")) rgba

unsafe def exportCase (rt : Run.Runtime) (doc : Document) (out : System.FilePath)
    (name : String) (size chamfer depth : Float) : IO Unit := do
  let field ← fieldFor rt doc size chamfer depth
  let folder := out / name
  IO.FS.createDirAll folder
  IO.FS.writeFile (folder / "field.txt") (Symbolic.exportExpr field.expression)
  let extent := size*0.95
  let begin ← IO.monoMsNow
  let mut samples := ByteArray.empty
  let mut brackets := ByteArray.empty
  let mut hits := 0
  for j in [:resolution] do
    for i in [:resolution] do
      let origin := originAt size i j
      for k in [:steps+1] do
        let p := sampleAt origin extent k
        let value := field.run.at p
        check (CAD.finite value) "Unexpected nonfinite reference sample"
        samples := pushFloat (pushPoint samples p) value
      let entry ← match CAD.traceChecked field.run origin direction extent steps with
        | .ok e => pure e
        | .error e => throw (IO.userError e)
      if entry.isSome then hits := hits+1
      brackets := writeEntry brackets entry
  check (samples.size == resolution*resolution*(steps+1)*32) "Bad sample byte count"
  check (brackets.size == resolution*resolution*49) "Bad bracket byte count"
  check (hits > 0 && hits < resolution*resolution) "Expected hits and misses"
  IO.FS.writeBinFile (folder / "samples.bin") samples
  IO.FS.writeBinFile (folder / "brackets.bin") brackets
  exportRaster field size folder "aluminum" "Aluminum 6061"
  exportRaster field size folder "brass" "Brass C360"
  IO.println s!"KERNEL EXPORT {name}: {resolution*resolution*(steps+1)} exact samples, {hits} rays hit, {(← IO.monoMsNow)-begin}ms export (not benchmark)"

end GeometryKernelExport

open GeometryKernelExport
unsafe def main (args : List String) : IO Unit := do
  let doc ← CamExport.readDoc (args.head?.getD "examples/fidget-cube.gid")
  let out : System.FilePath := System.FilePath.mk (args[1]?.getD "kernel-evidence")
  let rt ← Run.Runtime.load
  exportCase rt doc out "default" 30 3 12
  let depth ← replaceControl doc "control point depth · mm" (Value.f64 16)
  exportCase rt depth out "depth16" 30 3 16
  let larger ← replaceControl doc "size · mm" (Value.f64 36)
  let wider ← replaceControl larger "chamfer · mm" (Value.f64 4)
  let shallower ← replaceControl wider "control point depth · mm" (Value.f64 8)
  exportCase rt shallower out "size36" 36 4 8
