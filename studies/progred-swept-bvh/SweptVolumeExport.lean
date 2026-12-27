import Progred.CamExport
import Progred.Toolpaths

/-! Isolated native study. The actual editor's typed analytic base and independent authored rows are exported.
The orthographic sampling grid matches CAD.render; the brackets come directly
from CAD.traceChecked, not a second analytic cube or a JS implementation. -/
open Lean Progred

namespace SweptVolumeExport

def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

def replaceControl (doc : Document) (name : String) (value : Value) : IO Document := do
  let some (id,v) := CamExport.namedCell doc name | throw (IO.userError s!"Missing {name}")
  let .record fields := v | throw (IO.userError "Not a control")
  let changed := Value.ofKind Kinds.valueWrapper
    ((fields.toList.filter fun (k,_) => k != Kinds.isa && k != Kinds.value) ++ [(Kinds.value,value)])
  return {doc with cells := doc.cells.insert id changed}

def resolution : Nat := 16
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

/-- Export the existing checked ideal *spherical* removal primitive, not
the approximate six-face height lattice or actual roughing/shaft motion. -/
unsafe def requestFor (rt : Run.Runtime) (doc : Document) :
    IO Prelude.StockPreviewRequest := do
  match ← CamExport.eval rt doc "machined cube preview" [] Prelude.LayerOutput
      (mkConst ``Prelude.LayerOutput) with
  | .stock r => pure r
  | _ => throw (IO.userError "Expected genuine typed stock preview")

def unwrap {α : Type} (answer : Except String α) : IO α :=
  match answer with
  | .ok value => pure value
  | .error e => throw (IO.userError e)

def faces : List CAD.Face := [.top,.bottom,.right,.left,.front,.back]

def pushSweep (raw : ByteArray) (s : CAD.BallSweep) : ByteArray :=
  pushFloat (pushPoint (pushPoint raw s.centres.start) s.centres.stop) s.radius

def pointSamples (size : Float) (sweeps : Array CAD.BallSweep) : Array CAD.Point := Id.run do
  let mut pts : Array CAD.Point := #[⟨0,0,0⟩,⟨Float.ofBits 0x8000000000000000,0,0⟩]
  for i in [:9] do
    for j in [:9] do
      for k in [:9] do
        let coord := fun n : Nat => size*((n.toFloat/8)-0.5)*1.6
        pts := pts.push ⟨coord i,coord j,coord k⟩
  -- Near individual capsule surfaces, including both ends and each axis.
  -- Overlaps can hide these surfaces in the full swept union.
  for i in [:32] do
    if let some s := sweeps[i*sweeps.size/32]? then
      let a := s.centres.start
      let b := s.centres.stop
      let mid := (a.add b).scale 0.5
      pts := pts.push a |>.push b |>.push mid
      for axis in ([⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩] : List CAD.Point) do
        for sign in ([1,-1] : List Float) do
          for d in ([-1e-11,0,1e-11] : List Float) do
            pts := pts.push (mid.add (axis.scale (sign*(s.radius+d))))
  return pts

unsafe def exportCase (rt : Run.Runtime) (doc : Document) (out : System.FilePath)
    (name : String) (expectedRows : Nat) : IO Unit := do
  let r ← requestFor rt doc
  let paths ← unwrap r.paths
  check (paths.length == expectedRows && paths.all (fun row => row.length == 73))
    "Actual authored paths unexpectedly changed"
  let folder := out / name
  IO.FS.createDirAll folder
  IO.FS.writeFile (folder / "field.txt") (Symbolic.exportExpr r.field.expression)
  let mut sweeps : List CAD.BallSweep := []
  let mut rowCounts : Array Nat := #[]
  let mut raw := ByteArray.empty
  for face in faces do
    let g ← unwrap (CAD.OrientedPaths.ofIndexed face paths)
    let actual ← unwrap (g.sweeps r.radius)
    let byRow := g.rows.map (fun row => CAD.orientedSweeps g.axis [row] r.radius)
    check (byRow.flatten.length == actual.length) "Broken path partition"
    -- Compare exact serialized centre/radius bits, not geometric epsilon.
    let flattened := actual.foldl pushSweep ByteArray.empty
    let rowsRaw := byRow.flatten.foldl pushSweep ByteArray.empty
    check (flattened.data == rowsRaw.data) "Row grouping changed actual checked sweep sequence"
    sweeps := sweeps ++ actual
    raw := actual.foldl pushSweep raw
    rowCounts := rowCounts ++ byRow.toArray.map List.length
  check (sweeps.length == expectedRows*72*6 && rowCounts.size == expectedRows*6 &&
    raw.size == sweeps.length*56) "Invalid checked sweep export"
  IO.FS.writeBinFile (folder / "sweeps.bin") raw
  let base := r.field.run
  let swept := CAD.sweptVolume sweeps
  let machined := CAD.removeSweeps base sweeps
  let points := pointSamples r.size sweeps.toArray
  let start ← IO.monoMsNow
  let mut samples := ByteArray.empty
  for i in [:points.size] do
    let p := points[i]!
    let b := base.at p
    let s := swept.at p
    let result := max b (-s)
    check ([b,s,result].all CAD.finite) "Invalid actual flat reference"
    if i % 32 == 0 then
      check ((machined.at p).toBits == result.toBits) "Actual removeSweeps changed"
    samples := pushFloat (pushFloat (pushFloat (pushPoint samples p) b) s) result
  IO.FS.writeBinFile (folder / "samples.bin") samples
  IO.println s!"SWEEP {name}: {points.size} flat point references, {(← IO.monoMsNow)-start}ms"
  let start ← IO.monoMsNow
  let mut brackets := ByteArray.empty
  let mut hits := 0
  for j in [:resolution] do
    for i in [:resolution] do
      let origin := originAt r.size i j
      let entry ← unwrap (CAD.traceChecked machined origin direction (r.size*0.95) steps)
      if entry.isSome then hits := hits+1
      brackets := writeEntry brackets entry
  check (hits>0 && hits<resolution*resolution) "Expected nonempty machined volume and background"
  IO.FS.writeBinFile (folder / "brackets.bin") brackets
  IO.println s!"SWEEP {name}: exact flat ray brackets, {(← IO.monoMsNow)-start}ms"
  let start ← IO.monoMsNow
  let pixels := CAD.render machined r.size r.material resolution
  check (pixels.size == resolution*resolution) "Invalid actual CAD.render output"
  let mut packed := ByteArray.empty
  for p in pixels do packed := pushBits packed (p.getD 0x1000000).toUInt64
  IO.FS.writeBinFile (folder / "pixels.bin") packed
  IO.FS.writeBinFile (folder / "color.bin") (pushPoint ByteArray.empty (CAD.materialColor r.material))
  IO.FS.writeFile (folder / "meta.json") (Json.mkObj [
    ("sizeBits", toJson (toString r.size.toBits)),
    ("radiusBits", toJson (toString r.radius.toBits)),
    ("material", toJson r.material),
    ("rowCounts", toJson rowCounts),
    ("segments", toJson sweeps.length),
    ("points", toJson points.size),
    ("resolution", toJson resolution),
    ("hits", toJson hits)]).compress
  IO.println s!"SWEEP {name}: flat CAD.render {resolution}×{resolution}, {(← IO.monoMsNow)-start}ms"

end SweptVolumeExport

open SweptVolumeExport
unsafe def main (args : List String) : IO Unit := do
  let doc ← CamExport.readDoc (args.head?.getD "examples/fidget-cube.gid")
  let out : System.FilePath := System.FilePath.mk (args[1]?.getD "sweep-evidence")
  let rt ← Run.Runtime.load
  exportCase rt doc out "default" 18
  let dense ← replaceControl doc "knurl density" (.u64 10)
  exportCase rt dense out "density10" 38
  let depth ← replaceControl doc "control point depth · mm" (.f64 16)
  exportCase rt depth out "depth16" 18
