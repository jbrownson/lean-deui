import Progred.CamExport
import Progred.Outside

/-! Actual typed GID and outside projection path; independent native flat
reference at 16², byte parity against prior verified JS/Chromium 96/160. -/
namespace Progred.IdealSweepChecks
open Progred Lean Deui

def check (condition : Bool) (msg : String) : IO Unit :=
  unless condition do throw (IO.userError msg)

def unwrap {α : Type} (x : Except String α) : IO α :=
  match x with
  | .ok a => pure a
  | .error e => throw (IO.userError e)

def replaceControl (doc : Document) (name : String) (value : Value) : IO Document := do
  let some (id,v) := CamExport.namedCell doc name | throw (IO.userError s!"Missing {name}")
  let .record fields := v | throw (IO.userError "Expected control wrapper")
  let changed := Value.ofKind Kinds.valueWrapper
    ((fields.toList.filter fun (k,_) => k != Kinds.isa && k != Kinds.value) ++ [(Kinds.value,value)])
  return {doc with cells := doc.cells.insert id changed}

def syntaxFor (doc : Document) (name : String) : IO Evaluation.Request := do
  let value ← unwrap (CamExport.namedCall doc name [])
  match Skinny.layer doc Builtin.library value with
  | .ok (commands,term) => return ⟨commands,term⟩
  | .error e => throw (IO.userError e.message)

unsafe def requestFor (rt : Run.Runtime) (doc : Document) : IO Prelude.IdealSweepRequest := do
  match ← CamExport.eval rt doc "ideal knurled surface preview" [] Prelude.LayerOutput
      (mkConst ``Prelude.LayerOutput) with
  | .idealSweep r => pure r
  | _ => throw (IO.userError "Expected actual typed ideal swept-surface request")

unsafe def stockFor (rt : Run.Runtime) (doc : Document) : IO Prelude.StockPreviewRequest := do
  match ← CamExport.eval rt doc "machined cube preview" [] Prelude.LayerOutput
      (mkConst ``Prelude.LayerOutput) with
  | .stock r => pure r
  | _ => throw (IO.userError "Original sampled stock request was replaced")

def graphics (answer : Outside.LayerAnswer) : IO (List Graphic) :=
  match answer with
  | .ok gs => pure gs
  | .error _ => throw (IO.userError "Actual outside layer evaluation error")

def imageBytes (shapes : List Graphic) (res : Nat) : IO ByteArray := do
  let [.raster _ _ _ _ image _] := shapes | throw (IO.userError "Expected only final ideal raster")
  check (image.columns == res && image.rows == res && image.rgba.size == res*res*4)
    "Wrong requested image dimensions"
  return image.rgba

def samplePoints (size : Float) (sweeps : List CAD.BallSweep) : Array CAD.Point := Id.run do
  let mut ps : Array CAD.Point := #[⟨0,0,0⟩,⟨Float.ofBits 0x8000000000000000,0,0⟩]
  for i in [:9] do
    for j in [:9] do
      for k in [:9] do
        let coord := fun n : Nat => size*(n.toFloat/8-0.5)*1.6
        ps := ps.push ⟨coord i,coord j,coord k⟩
  let a := sweeps.toArray
  for i in [:32] do
    if let some s := a[i*a.size/32]? then
      let mid := (s.centres.start.add s.centres.stop).scale 0.5
      ps := ps.push s.centres.start |>.push s.centres.stop |>.push mid
      for axis in ([⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩] : List CAD.Point) do
        for sign in ([1,-1] : List Float) do
          for d in ([-1e-11,0,1e-11] : List Float) do
            ps := ps.push (mid.add (axis.scale (sign*(s.radius+d))))
  return ps

def checkRaw (r : Prelude.IdealSweepRequest) (v : CAD.IdealSweep.Volume) : IO Unit := do
  let flat := CAD.sweptVolume v.sweeps
  let final := CAD.removeSweeps r.field.run v.sweeps
  let points := samplePoints r.size v.sweeps
  for p in points do
    let a := flat.at p
    let b := final.at p
    check ((v.raw p).toBits == a.toBits) "Exact raw sweep bit parity"
    check ((v.at r.field.run p).toBits == b.toBits) "Exact CSG bit parity"
    check (v.contains r.field.run p == decide (b ≤ 0)) "Exact membership parity"
  IO.println s!"IDEAL verified {points.size} actual point references"

def checkPrepared (r : Prelude.IdealSweepRequest) (stock : Prelude.StockPreviewRequest)
    (rows : CAD.IdealSweep.SweepRows) (n : Nat) : IO Unit := do
  check (r.size.toBits == stock.size.toBits && r.radius.toBits == stock.radius.toBits &&
    r.material == stock.material &&
    Symbolic.exportExpr r.field.expression == Symbolic.exportExpr stock.field.expression)
    "New view differs from original authored field/setup"
  let localRows ← unwrap stock.paths
  let mut reference := ByteArray.empty
  for face in CAD.IdealSweep.faces do
    let group ← unwrap (CAD.OrientedPaths.ofIndexed face localRows)
    let all ← unwrap (group.sweeps stock.radius)
    for s in all do
      reference := CAD.IdealSweep.pushBits
        (CAD.IdealSweep.pushPoint (CAD.IdealSweep.pushPoint reference s.centres.start) s.centres.stop)
        s.radius.toBits
  let payload := IdealField.payload r rows
  check (payload.version == "SWEEP1" && payload.resolution == r.resolution &&
    payload.sizeBits == r.size.toBits && payload.radiusBits == r.radius.toBits && payload.rowCounts.size == n*6 &&
    payload.sweeps.size == n*72*6*56 && payload.sweeps.data == reference.data)
    "Actual ordered binary payload differs from existing checked swept volume"

unsafe def verifyCase (rt : Run.Runtime) (cache : IO.Ref Outside.Projections) (doc : Document)
    (expectedRows : Nat) (tag : String) (out : System.FilePath) : IO (List Graphic × Prelude.IdealSweepRequest) := do
  let r ← requestFor rt doc
  check (r.resolution == 256) "Unexpected authored ideal fixture resolution"
  let stock ← stockFor rt doc
  let rows ← unwrap (IdealField.prepare r)
  checkPrepared r stock rows expectedRows
  -- Time the complete forced exact reference check. Pure lets may be
  -- hoisted/sunk by Lean, so per-let wall times are not meaningful.
  let begin ← IO.monoMsNow
  let v := rows.build
  checkRaw r v
  let low := {r with resolution := 16}
  let fast := Prelude.implicitPreviewCompact (v.field low.field.run) low.size low.material 16
  let flat := Prelude.implicitPreviewCompact (CAD.removeSweeps low.field.run v.sweeps) low.size low.material 16
  check (decide (fast = flat)) "Actual native low raster differs from independent flat reference"
  IO.println s!"IDEAL {tag} {v.sweeps.length} segments: build, exact points and both 16² rasters together {(← IO.monoMsNow)-begin}ms"
  let t ← IO.monoMsNow
  let shapes ← graphics (← Outside.runLayerCached rt cache (← syntaxFor doc "ideal knurled surface preview"))
  let rgba ← imageBytes shapes r.resolution
  IO.FS.writeBinFile (out / (tag ++ s!"-{r.resolution}.rgba")) rgba
  let legacy ← IdealField.fulfill {r with resolution := 96}
  IO.FS.writeBinFile (out / (tag ++ "-96.rgba")) (← imageBytes legacy 96)
  IO.println s!"IDEAL {tag} actual typed outside {r.resolution}² + RGBA export total {(← IO.monoMsNow)-t}ms"
  if tag == "default" || tag == "density10" then
    let t ← IO.monoMsNow
    let high ← IdealField.fulfill {r with resolution := 160}
    IO.FS.writeBinFile (out / (tag ++ "-160.rgba")) (← imageBytes high 160)
    IO.println s!"IDEAL {tag} native 160² + RGBA export total {(← IO.monoMsNow)-t}ms"
  return (shapes,r)

def checkProgress (r : Prelude.IdealSweepRequest) : IO Unit := do
  let r := {r with resolution := 16}
  let stages ← IO.mkRef (#[] : Array Nat)
  let p : NativeField.Progress := ⟨9,pure true,fun n _ _ => stages.modify (fun xs => xs.push n)⟩
  let result ← IdealField.fulfillProgressive r p
  let reference ← IdealField.fulfill r
  check (decide (result.map (·.take 1) = some reference) && (← stages.get) == #[4,16,64])
    "Ideal progressive final or exact final-pixel stages differ"
  let current ← IO.mkRef true
  let p : NativeField.Progress := ⟨10,current.get,fun _ _ _ => current.set false⟩
  check ((← IdealField.fulfillProgressive r p).isNone) "Superseded ideal raster became an answer"

def checkInvalid (r : Prelude.IdealSweepRequest) : IO Unit := do
  for bad in [{r with radius := 0},{r with resolution := 0},{r with resolution := 513},
    {r with paths := .error "Authored paths unavailable"}] do
    match IdealField.prepare bad with
    | .error _ => pure ()
    | .ok _ => throw (IO.userError "Invalid ideal request accepted")
  let empty ← IdealField.fulfill {r with paths := .ok [], resolution := 16}
  check (decide (empty = Prelude.implicitPreviewCompact r.field.run r.size r.material 16))
    "Empty ideal sweep must return original field, not sampled stock"

unsafe def run (rt : Run.Runtime) (doc : Document) (out : System.FilePath) : IO Unit := do
  IO.FS.createDirAll out
  let cache ← IO.mkRef ({} : Outside.Projections)
  let (initial,r) ← verifyCase rt cache doc 18 "default" out
  checkProgress r
  checkInvalid r
  let dense ← replaceControl doc "knurl density" (.u64 10)
  let (d,_) ← verifyCase rt cache dense 38 "density10" out
  check (decide (d ≠ initial)) "Density edit failed to change ideal surface"
  let depth ← replaceControl doc "control point depth · mm" (.f64 16)
  let (e,_) ← verifyCase rt cache depth 18 "depth16" out
  check (decide (e ≠ initial)) "Depth edit failed to change ideal surface"
  let brass ← replaceControl doc "material" (Value.text "Brass C360")
  let b ← requestFor rt brass
  let color ← graphics (← Outside.runLayerCached rt cache (← syntaxFor brass "ideal knurled surface preview"))
  check (b.material == "Brass C360" && decide (color ≠ initial)) "Material edit failed"
  let bad ← replaceControl doc "knurl density" (.u64 41)
  let badShapes ← graphics (← Outside.runLayerCached rt cache (← syntaxFor bad "ideal knurled surface preview"))
  check (decide (badShapes = [Graphic.label (10*16) (25*16) "Invalid dimensions" 15 0xde5746]))
    "Original authored invalid dimensions guard not preserved"
  let undo ← graphics (← Outside.runLayerCached rt cache (← syntaxFor doc "ideal knurled surface preview"))
  check (decide (undo = initial)) "Exact authored edit restoration failed"
  let memo := (← cache.get).stock
  check (memo.entries.isEmpty && memo.hits == 0 && memo.misses == 0)
    "Ideal projection contaminated sampled stock memo"
  IO.println "Actual typed ideal surface, independent stock, variant paths, exact raster/progressive/edit restoration verified."

end Progred.IdealSweepChecks

#print axioms Progred.CAD.IdealSweep.Prepared.at_of
#print axioms Progred.CAD.IdealSweep.rowSweeps_flatten

open Progred
unsafe def main (args : List String) : IO Unit := do
  let doc ← CamExport.readDoc (args.head?.getD "examples/fidget-cube-ideal.gid")
  let rt ← Run.Runtime.load
  IdealSweepChecks.run rt doc (System.FilePath.mk (args[1]?.getD "ideal-evidence"))
