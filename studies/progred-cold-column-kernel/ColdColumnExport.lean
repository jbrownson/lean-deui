import Progred.CamExport
import Progred.ColumnSpecialization
import Progred.StockRender
import Lean.Data.Json

/-! Isolated native oracle for exact F64 bulk vertical columns. The actual
fidget field, setup and paths come from the GID; the existing Lean sampler,
plan and review remain authoritative. No production changes. -/
open Lean Progred
namespace ColdColumns

def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

def ok {α : Type} : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError e)

def changeSize (doc : Document) (size : Float) : IO Document := do
  let some (id, v) := CamExport.namedCell doc "size · mm" | throw (IO.userError "No size")
  let .record fields := v | throw (IO.userError "No size wrapper")
  return {doc with cells := doc.cells.insert id (Value.ofKind Kinds.valueWrapper
    ((fields.toList.filter fun (k,_) => k != Kinds.isa && k != Kinds.value) ++
      [(Kinds.value,Value.f64 size)]))}

def pointBits (p : CAD.Point) : UInt64 × UInt64 × UInt64 :=
  (p.x.toBits,p.y.toBits,p.z.toBits)
def entryBits (p : CAD.RayEntry) := (pointBits p.insidePoint,p.outsidePoint.map pointBits)
def sameGrid (a b : CAD.HeightGrid) : Bool :=
  a.extent.toBits == b.extent.toBits && a.spacing.toBits == b.spacing.toBits &&
  a.intervals == b.intervals &&
  a.heights.map (Option.map Float.toBits) == b.heights.map (Option.map Float.toBits)
def sameHeights (a b : Array (Option Float)) : Bool :=
  a.map (Option.map Float.toBits) == b.map (Option.map Float.toBits)
def samePlan (a b : CAD.Plan) : Bool :=
  a.safeZ.toBits == b.safeZ.toBits && a.stockTop.toBits == b.stockTop.toBits &&
  a.levels == b.levels && a.spacing.toBits == b.spacing.toBits &&
  (a.rows.map (List.map pointBits)) == (b.rows.map (List.map pointBits))

def pushBits (b : ByteArray) (v : UInt64) : ByteArray := Id.run do
  let mut out := b
  for n in [:8] do out := out.push ((v >>> (8*n).toUInt64).toNat.toUInt8)
  return out
def pushFloat (b : ByteArray) (v : Float) := pushBits b v.toBits
def pushPoint (b : ByteArray) (p : CAD.Point) :=
  pushFloat (pushFloat (pushFloat b p.x) p.y) p.z
def writeEntry (b : ByteArray) (entry : Option CAD.RayEntry) : ByteArray :=
  match entry with
  | none => pushPoint (pushPoint (b.push 0) ⟨0,0,0⟩) ⟨0,0,0⟩
  | some e =>
    match e.outsidePoint with
    | none => pushPoint (pushPoint (b.push 1) e.insidePoint) ⟨0,0,0⟩
    | some outside => pushPoint (pushPoint (b.push 2) e.insidePoint) outside

def readBits (b : ByteArray) (at_ : Nat) : UInt64 := Id.run do
  let mut v : UInt64 := 0
  for n in [:8] do v := v ||| ((b[at_+n]!.toNat.toUInt64) <<< (8*n).toUInt64)
  return v

def timed {α : Type} (action : Unit → α) : IO (α × Nat) := do
  let task ← IO.mkRef action
  let start ← IO.monoMsNow
  let f ← task.get
  let result ← IO.mkRef (f ())
  let stop ← IO.monoMsNow
  return (← result.get,stop-start)

def direction : CAD.Point := ⟨0,0,1⟩
def sampleAt (origin : CAD.Point) (t : Float) : CAD.Point :=
  origin.add (direction.scale t)
def faceId : CAD.Face → Nat
  | .top => 0 | .bottom => 1 | .right => 2 | .left => 3 | .front => 4 | .back => 5

structure Spec where
  name : String
  face : CAD.Face
  extent : Float
  steps : Nat
  origins : Array CAD.Point

def lattice (n : Nat) (coord : Nat → Float) : Array CAD.Point := Id.run do
  let mut out := Array.emptyWithCapacity (n*n)
  for j in [:n] do
    for i in [:n] do out := out.push ⟨coord i,coord j,0⟩
  return out

def stockSpec (size : Float) (n : Nat) : Spec :=
  let step := size/n.toFloat
  ⟨s!"stock{n}",.top,size*0.51,24,lattice n (fun i => -size/2+(i.toFloat+0.5)*step)⟩

/-- Coordinates exactly as the original sampleGridWith, only for preparing
the study's immutable transport batch. The consumer still uses that same
function for grid validation rather than a new planner. -/
def camSpec (s : CAD.Setup) (face : CAD.Face) : Except String Spec := do
  if !s.valid then throw "Invalid stock, cutter, step, floor or clearance."
  let extent := s.stockSize/2+s.radius
  let requested := min (s.stepover/2) (s.radius/4)
  let n := (Float.ceil (2*extent/requested)).toUInt64.toNat
  if n == 0 || n > 160 then
    throw "Sampling budget exceeded; choose larger tool/stepover or smaller stock."
  let spacing := 2*extent/n.toFloat
  return ⟨"cam",face,extent,96,lattice (n+1) (fun i => -extent+spacing*i.toFloat)⟩

def reference (field : Symbolic.Field) (s : Spec) : Except String (Array (Option CAD.RayEntry)) := do
  let mut out := Array.emptyWithCapacity s.origins.size
  for p in s.origins do
    let q ← CAD.traceChecked (s.face.field field.run) p direction s.extent s.steps
    out := out.push q
  return out

def exportSpec (folder : System.FilePath) (field : Symbolic.Field) (s : Spec)
    (nativeFrozenMs nativeOriginalMs : Nat) : IO Unit := do
  let folder := folder / s.name
  IO.FS.createDirAll folder
  IO.FS.writeFile (folder / "field.txt") (Symbolic.exportExpr field.expression)
  let (rays,tracedMs) ← timed (fun _ => reference field s)
  let rays ← ok rays
  check (rays.size == s.origins.size) "Wrong reference ray count"
  let origins := s.origins.foldl pushPoint ByteArray.empty
  let brackets := rays.foldl writeEntry ByteArray.empty
  IO.FS.writeBinFile (folder / "origins.bin") origins
  IO.FS.writeBinFile (folder / "brackets.bin") brackets
  let mut sampleBits := ByteArray.empty
  let pz := Float.ofBits 0
  let nz := Float.ofBits 0x8000000000000000
  let sampleOrigins := #[s.origins[0]!,s.origins[s.origins.size/2]!,
    s.origins[s.origins.size-1]!,⟨nz,pz,0⟩,⟨pz,nz,0⟩]
  for p in sampleOrigins do
    for t in [s.extent,12,1,pz,nz,-1,-12,-s.extent] do
      let world := s.face.point (sampleAt p t)
      let value := field.run.at world
      check (CAD.finite value) "Nonfinite expected field sample"
      sampleBits := pushFloat (pushPoint sampleBits world) value
  IO.FS.writeBinFile (folder / "samples.bin") sampleBits
  IO.FS.writeFile (folder / "meta.json") (Json.mkObj [
    ("face",toJson (faceId s.face)),("extentBits",toJson (toString s.extent.toBits.toNat)),
    ("steps",toJson s.steps),("count",toJson rays.size),("nativeFrozenMs",toJson nativeFrozenMs),
    ("nativeOriginalMs",toJson nativeOriginalMs),("nativeTracedMs",toJson tracedMs)]).compress
  IO.println s!"EXPORT {s.name} rays={rays.size} original-grid={nativeOriginalMs}ms frozen-grid={nativeFrozenMs}ms original-ray-batch={tracedMs}ms"

def decode (s : Spec) (b : ByteArray) : Except String (Array (Option CAD.RayEntry)) := do
  if b.size != s.origins.size*24 then throw "Wrong column batch byte count"
  let mut out := Array.emptyWithCapacity s.origins.size
  for i in [:s.origins.size] do
    let at_ := i*24
    let tag := readBits b at_
    let lo := Float.ofBits (readBits b (at_+8))
    let hi := Float.ofBits (readBits b (at_+16))
    let origin := s.origins[i]!
    if tag == 0 then
      if lo.toBits != 0 || hi.toBits != 0 then throw "Nonempty miss payload"
      out := out.push none
    else if tag == 1 then
      if lo.toBits != s.extent.toBits || hi.toBits != 0 then throw "Bad clipped start"
      out := out.push (some ⟨sampleAt origin lo,none⟩)
    else if tag == 2 then
      if !CAD.finite lo || !CAD.finite hi || !(lo ≤ hi) then throw "Bad nonfinite/reversed bracket"
      out := out.push (some ⟨sampleAt origin lo,some (sampleAt origin hi)⟩)
    else throw "Unknown tag or nonzero padding"
  return out

def decodedGrid (s : CAD.Setup) (spec : Spec) (rays : Array (Option CAD.RayEntry)) :
    Except String CAD.HeightGrid := do
  if rays.size != spec.origins.size then throw "Wrong ordered ray count"
  let mut byPoint : Std.HashMap (UInt64 × UInt64) (Option CAD.RayEntry) := {}
  for i in [:rays.size] do
    let p := spec.origins[i]!
    byPoint := byPoint.insert (p.x.toBits,p.y.toBits) rays[i]!
  if byPoint.size != spec.origins.size then throw "Repeated lattice coordinate bits"
  CAD.sampleGridWith (fun extent x y =>
    if extent.toBits != spec.extent.toBits then .error "Wrong lattice extent"
    else match byPoint[(x.toBits,y.toBits)]? with
      | some result => .ok result
      | none => .error "Wrong lattice coordinate") s

unsafe def requests (rt : Run.Runtime) (doc : Document) :
    IO (Prelude.StockPreviewRequest × Prelude.MachiningPreviewRequest × Nat × Nat) := do
  let start ← IO.monoMsNow
  let stock ← CamExport.eval rt doc "machined cube preview" [] Prelude.LayerOutput (mkConst ``Prelude.LayerOutput)
  let stockMs := (← IO.monoMsNow)-start
  let start ← IO.monoMsNow
  let cam ← CamExport.eval rt doc "CAM preview" [] Prelude.LayerOutput (mkConst ``Prelude.LayerOutput)
  let camMs := (← IO.monoMsNow)-start
  let .stock stock := stock | throw (IO.userError "Missing actual stock request")
  let .machining cam := cam | throw (IO.userError "Missing actual CAM request")
  check (Symbolic.exportExpr stock.field.expression == Symbolic.exportExpr cam.field.expression)
    "Different authored stock/CAM field"
  return (stock,cam,stockMs,camMs)

unsafe def exportCase (rt : Run.Runtime) (doc : Document) (folder : System.FilePath) : IO Unit := do
  let (stock,cam,stockMs,camMs) ← requests rt doc
  let some face := CAD.Face.ofNat? cam.faceNumber | throw (IO.userError "Invalid CAM face")
  let rows ← ok stock.paths
  IO.FS.createDirAll folder
  IO.println s!"REQUEST stock typed={stockMs}ms CAM typed={camMs}ms"
  for n in [36,64] do
    let (original,ot) ← timed (fun _ => CAD.stockBaseGrid stock.field.run stock.size n)
    let (frozen,ft) ← timed (fun _ => StockRender.baseFrozen stock.field stock.size n)
    check (sameHeights original frozen) "Original/frozen actual stock differs"
    exportSpec folder stock.field (stockSpec stock.size n) ft ot
    let (cut,stampMs) ← timed (fun _ => StockRender.stampPrepared frozen stock.size stock.radius rows n)
    check (cut.size == n*n) "Bad stamped grid"
    if n == 64 then
      let packed := StockRender.PackedStock.of (CAD.symmetricStockFromGrid stock.size n cut)
      let (illum,lightMs) ← timed (fun _ => StockRender.lightGrid packed.field stock.size 96)
      check (illum.size == 96*96) "Bad illumination"
      IO.println s!"RESIDUAL stock64 stamp={stampMs}ms light={lightMs}ms"
    else IO.println s!"RESIDUAL stock36 stamp={stampMs}ms"
  let spec ← ok (camSpec cam.setup face)
  let (original,ot) ← timed (fun _ => CAD.sampleGrid (face.field cam.field.run) cam.setup)
  let (frozen,ft) ← timed (fun _ => Symbolic.sampleGridFrozen cam.field cam.setup face)
  let original ← ok original
  let frozen ← ok frozen
  check (sameGrid original frozen) "Original/frozen actual CAM grid differs"
  exportSpec folder cam.field spec ft ot
  let (plan,planMs) ← timed (fun _ => CAD.planFromGrid (.ok frozen) cam.setup)
  let plan ← ok plan
  IO.println s!"RESIDUAL actual CAM plan={planMs}ms rows={plan.rows.length}"

def verifyEntries (s : Spec) (field : Symbolic.Field) (folder : System.FilePath) :
    IO (Array (Option CAD.RayEntry)) := do
  let raw ← IO.FS.readBinFile (folder / s.name / "candidate.bin")
  let rays ← ok (decode s raw)
  let expected ← ok (reference field s)
  check (rays.map (Option.map entryBits) == expected.map (Option.map entryBits))
    s!"Exact decoded Lean ray entry/point bits differ: {s.name}"
  return rays

unsafe def verifyCase (rt : Run.Runtime) (doc : Document) (folder : System.FilePath) : IO Unit := do
  let (stock,cam,_,_) ← requests rt doc
  let some face := CAD.Face.ofNat? cam.faceNumber | throw (IO.userError "Invalid CAM face")
  let rows ← ok stock.paths
  for n in [36,64] do
    let spec := stockSpec stock.size n
    let rays ← verifyEntries spec stock.field folder
    let grid := rays.map (Option.map (·.insidePoint.z))
    let base := CAD.stockBaseGrid stock.field.run stock.size n
    check (sameHeights base grid && sameHeights (StockRender.baseFrozen stock.field stock.size n) grid)
      "Decoded actual stock grid bits differ"
    check (sameHeights (CAD.stampStockGrid base stock.size stock.radius rows n)
      (StockRender.stampPrepared grid stock.size stock.radius rows n))
      "Actual sampled cut stock differs"
  let spec ← ok (camSpec cam.setup face)
  let rays ← verifyEntries spec cam.field folder
  let (derived,decodeMs) ← timed (fun _ => decodedGrid cam.setup spec rays)
  let grid ← ok derived
  let ref ← ok (CAD.sampleGrid (face.field cam.field.run) cam.setup)
  check (sameGrid ref grid) "Existing checked CAM grid bits differ"
  let plan ← ok (CAD.planFromGrid (.ok grid) cam.setup)
  let result ← CamExport.eval rt doc "machining program" [Value.u64 cam.faceNumber.toUInt64]
    CAD.ProgramResult (mkConst ``CAD.ProgramResult)
  let review ← ok result
  check (samePlan review.raster plan && (← ok (CAD.sampledPlanGcodeParity review plan)))
    "Actual typed CAM plan or clean review G-code differs"
  IO.println s!"VERIFIED actual grid, stock stamp, CAM plan, G-code and original brackets; checked-grid assembly={decodeMs}ms"

def edgeSpec (face : CAD.Face) (steps : Nat) : Spec :=
  let pz := Float.ofBits 0
  let nz := Float.ofBits 0x8000000000000000
  ⟨s!"edge{faceId face}-{steps}",face,17.5,steps,
    #[⟨nz,pz,0⟩,⟨pz,nz,0⟩,⟨1,2,0⟩,⟨-13.5,13.5,0⟩,⟨17.5,17.5,0⟩]⟩

def edgeField : Symbolic.Field := Symbolic.reify (fun x y z => min x (max y z))

def edgeCases (out : System.FilePath) (verify : Bool) : IO Unit := do
  for face in [.top,.bottom,.right,.left,.front,.back] do
    for steps in [24,96] do
      let s := edgeSpec face steps
      if verify then discard <| verifyEntries s edgeField out
      else exportSpec out edgeField s 0 0
  unless verify do
    let nonfinite := Symbolic.reify (fun x _ _ => (1 : Symbolic.Expr)/x)
    let .error reason := CAD.traceChecked nonfinite.run ⟨0,0,0⟩ direction 1 24
      | throw (IO.userError "Expected checked nonfinite error")
    check (reason == "Nonfinite implicit field sample") "Wrong nonfinite error"
    IO.FS.writeFile (out / "nonfinite.txt") (Symbolic.exportExpr nonfinite.expression)
    IO.FS.writeFile (out / "cos.txt") (Symbolic.exportExpr
      (Symbolic.reify (fun x _ _ => .unary .cos x)).expression)
    IO.FS.writeFile (out / "nan.txt") (Symbolic.exportExpr
      (Symbolic.reify (fun _ _ _ => .lit (0/0))).expression)

end ColdColumns

open ColdColumns
unsafe def main (args : List String) : IO Unit := do
  let mode := args.head?.getD "export"
  let inputName : String := args[1]?.getD "examples/fidget-cube.gid"
  let doc ← CamExport.readDoc (System.FilePath.mk inputName)
  let outName : String := args[2]?.getD "cold-column-evidence"
  let folder : System.FilePath := outName
  let rt ← Run.Runtime.load
  let larger ← changeSize doc 36
  for (name,d) in [("size30",doc),("size36",larger)] do
    IO.println name
    if mode == "verify" then verifyCase rt d (folder / name)
    else exportCase rt d (folder / name)
  edgeCases (folder / "edges") (mode == "verify")
  IO.println s!"COLD COLUMN {mode} complete."

