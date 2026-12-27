import Progred.StockBench
import Progred.ColumnSpecialization
import Progred.Outside
import Init.Data.FloatArray.Basic
import Lean.Data.Json
open Progred Lean Deui
namespace Progred.StockFast
open CAD

/-- Preserve exact original stock lattice, clipped inside bracket, 24+10
samples, and nonfinite omission. Reuse established per-column theorem and
actual fixed Float-bit guard, not a new ray algorithm or normalized scale. -/
@[noinline] def baseFrozen (f : Symbolic.Field) (size : Float) (n : Nat) :
    Array (Option Float) := Id.run do
  if !CAD.stockBaseValid size n then return #[]
  let step := size/n.toFloat
  let coord := fun i : Nat => -size/2+(i.toFloat+0.5)*step
  let mut out := Array.emptyWithCapacity (n*n)
  for j in [:n] do
    for i in [:n] do
      let answer := Symbolic.traceColumnChecked f .top (size*0.51) (coord i) (coord j) 24
      out := out.push (answer.toOption.join.map (·.insidePoint.z))
  return out

/-- One prepared continuous sweep, not a new analytic solution. The
original lower-bound evaluation recomputes invariant length and slope at
every affected lattice sample; retain exact Float values once per segment.
No reassociation, normalization, changed footprint, or change to path order. -/
inductive SweepKernel where
  | invalid
  | vertical (centre : CAD.Point) (radius : Float)
  | horizontal (a : CAD.Point) (radius length ux uy dz slope : Float)

@[noinline] def SweepKernel.prepare (s : CAD.BallSweep) : SweepKernel :=
  let a := s.centres.start
  let b := s.centres.stop
  let radius := s.radius
  if !finite radius || !(radius > 0) then .invalid
  else
    let dx := b.x-a.x
    let dy := b.y-a.y
    let dz := b.z-a.z
    let length := Float.sqrt (dx*dx+dy*dy)
    if !(length > 0) then .vertical {a with z := min a.z b.z} radius
    else
      let ux := dx/length
      let uy := dy/length
      let fullLength := Float.sqrt (length*length+dz*dz)
      .horizontal a radius length ux uy dz (dz/fullLength)

@[noinline] def SweepKernel.lower : SweepKernel → Float → Float → Option Float
  | .invalid,_,_ => none
  | .vertical centre radius,x,y => CAD.ballLower centre radius x y
  | .horizontal a radius length ux uy dz slope,x,y =>
    let wx := x-a.x
    let wy := y-a.y
    let along := wx*ux+wy*uy
    let perpendicular := wx*uy-wy*ux
    if perpendicular.abs > radius then none
    else
      let sectionRadius := Float.sqrt (max 0 (radius*radius-perpendicular*perpendicular))
      let lo := max 0 (along-sectionRadius)
      let hi := min length (along+sectionRadius)
      if hi < lo then none
      else
        let best := max lo (min hi (along-sectionRadius*slope))
        let off := best-along
        let z := a.z+dz*(best/length)-Float.sqrt (max 0 (sectionRadius*sectionRadius-off*off))
        if finite z then some z else none

/-- Exact pure factorization of invariant Float computations. This is an
equality of the Lean definitions, not certification of real machining. -/
theorem SweepKernel.prepare_correct (s : CAD.BallSweep) (x y : Float) :
    (SweepKernel.prepare s).lower x y = s.lower x y := by
  simp only [SweepKernel.prepare, CAD.BallSweep.lower]
  by_cases h : (!CAD.finite s.radius || !decide (s.radius > 0)) = true
  · simp only [h, if_true, SweepKernel.lower]
  · simp only [h, if_false]
    by_cases hlen : (!decide (Float.sqrt ((s.centres.stop.x-s.centres.start.x)*(s.centres.stop.x-s.centres.start.x)+(s.centres.stop.y-s.centres.start.y)*(s.centres.stop.y-s.centres.start.y)) > 0)) = true
    · simp only [hlen, if_true, SweepKernel.lower]
    · simp only [hlen, if_false, SweepKernel.lower]
  all_goals simp

/-- Same conservative rectangle and row order, exact precomputed grid
coordinates, same persistent Option(Float) lattice updates and min. -/
@[noinline] def stampPrepared (initial : Array (Option Float)) (size radius : Float)
    (paths : List CAD.Row) (n : Nat) : Array (Option Float) := Id.run do
  if !CAD.stockGridValid size radius n || initial.size != n*n then return #[]
  let step := size/n.toFloat
  let mut coordinates := FloatArray.emptyWithCapacity n
  for i in [:n] do coordinates := coordinates.push (-size/2+(i.toFloat+0.5)*step)
  let coord := fun i : Nat => coordinates[i]!
  let index := fun x : Float => (max 0 (min (n-1).toFloat ((x+size/2)/step))).toUInt64.toNat
  let mut out := initial
  for segment in CAD.pathSegments paths do
    let sweep := SweepKernel.prepare (CAD.BallSweep.fromTips segment radius)
    let a := segment.start
    let b := segment.stop
    let imin := index (min a.x b.x-radius-step)
    let imax := index (max a.x b.x+radius+step)
    let jmin := index (min a.y b.y-radius-step)
    let jmax := index (max a.y b.y+radius+step)
    for j in [jmin:jmax+1] do
      for i in [imin:imax+1] do
        if let some bottom := sweep.lower (coord i) (coord j) then
          let k := j*n+i
          if let some (some h) := out[k]? then
            out := out.set! k (some (min h bottom))
  return out

/-- Packed F64 heightfield for the display only. Missing lattice samples
become the original default -size once, not an invented cut. -/
structure PackedStock where
  size : Float
  n : Nat
  heights : FloatArray

@[noinline] def PackedStock.of (s : CAD.SymmetricStock) : PackedStock :=
  ⟨s.size,s.n,FloatArray.mk (s.heights.map fun h => h.getD (-s.size))⟩

structure Axis where
  valid : Bool
  i : Nat
  next : Nat
  weight : Float

@[inline] private def axis (s : PackedStock) (x : Float) : Axis :=
  if Float.abs x ≥ s.size/2 then ⟨false,0,0,0⟩
  else
    let u := max 0 (min (s.n-1).toFloat ((x/s.size+0.5)*s.n.toFloat-0.5))
    let i := u.toUInt64.toNat
    ⟨true,i,min (s.n-1) (i+1),u-i.toFloat⟩

@[inline] private def at_ (s : PackedStock) (i j : Nat) : Float :=
  let k := j*s.n+i
  if h : k < s.heights.size then s.heights.get k h else -s.size

@[inline] private def height (s : PackedStock) (a b : Axis) : Float :=
  if !a.valid || !b.valid then -s.size
  else
    let low := at_ s a.i b.i*(1-a.weight)+at_ s a.next b.i*a.weight
    let high := at_ s a.i b.next*(1-a.weight)+at_ s a.next b.next*a.weight
    low*(1-b.weight)+high*b.weight

/-- Same six-face stock scalar. Divide by size in original order, do
not replace with reciprocal/generic lerp/FMA. Share each coordinate address
between its two uses. The existing bounded CAD.render ray lattice and
finite-difference sampling remain untouched. -/
@[noinline] def PackedStock.field (s : PackedStock) (x y z : Float) : Float :=
  if s.n == 0 || !(s.size > 0) then
    max (Float.abs x-(-s.size)) (max (Float.abs y-(-s.size)) (Float.abs z-(-s.size)))
  else
    let ax := axis s x
    let ay := axis s y
    let az := axis s z
    max (Float.abs x-height s ay az)
      (max (Float.abs y-height s az ax) (Float.abs z-height s ax ay))

private def equalFloat (a b : Float) : Bool := a.toBits == b.toBits
private def equalHeight (a b : Option Float) : Bool :=
  match a,b with
  | none,none => true
  | some a,some b => equalFloat a b
  | _,_ => false
private def equalGrid (a b : Array (Option Float)) : Bool :=
  a.size == b.size && (a.toList.zip b.toList).all fun p => equalHeight p.1 p.2

private def equalPoint (a b : CAD.Point) : Bool :=
  equalFloat a.x b.x && equalFloat a.y b.y && equalFloat a.z b.z
private def equalRows (a b : List CAD.Row) : Bool :=
  a.length == b.length && (a.zip b).all fun (x,y) =>
    x.length == y.length && (x.zip y).all fun (p,q) => equalPoint p q

private def require (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

private def checkPacked (s : CAD.SymmetricStock) (p : PackedStock) : IO Unit := do
  let coords := [0,Float.ofBits 0x8000000000000000,s.size/2,-s.size/2,
    s.size/2-0.001,-s.size/2+0.001,s.size,0/0,1/0,-1/0]
  for x in coords do
    for y in coords do
      for z in coords do
        let a := s.field x y z
        let b := p.field x y z
        require (a.toBits == b.toBits || (a.isNaN && b.isNaN)) "packed field boundary parity"

private def rgba (pixels : Array (Option Nat)) : ByteArray :=
  pixels.foldl (fun bs v =>
    let c := v.getD 0x151d2c
    bs.push ((c/65536)%256).toUInt8 |>.push ((c/256)%256).toUInt8
      |>.push (c%256).toUInt8 |>.push 255) ByteArray.empty

private def decoded (shapes : List Value) : IO (List Graphic) :=
  match shapes.mapM Graphic.read with
  | some gs => pure gs
  | none => throw (IO.userError "Bad decoded preview")

private def compact (res : Nat) (bytes : ByteArray) : IO (List Graphic) :=
  match Prelude.compactRaster 0 0 360 360 res res bytes with
  | some g => pure [g]
  | none => throw (IO.userError "Bad compact preview")

private def rowsOf (r : Prelude.StockPreviewRequest) : IO (List CAD.Row) :=
  match r.paths with | .ok rows => pure rows | .error e => throw (IO.userError e)

private unsafe def request (rt : Run.Runtime) (doc : Document) (name : String) :
    IO (Prelude.StockPreviewRequest × Nat) := do
  let start ← IO.monoNanosNow
  let r ← CamExport.eval rt doc name [] Prelude.LayerOutput (mkConst ``Prelude.LayerOutput)
  let stop ← IO.monoNanosNow
  match r with
  | .stock req => pure (req,stop-start)
  | _ => throw (IO.userError s!"Actual {name} is not typed stock request")

private def replaceControl (doc : Document) (name : String) (value : Value) : IO Document := do
  let some (id,v) := CamExport.namedCell doc name | throw (IO.userError s!"Missing {name}")
  let .record fields := v | throw (IO.userError "Expected wrapper")
  let changed := Value.ofKind Kinds.valueWrapper ((fields.toList.filter fun (k,_) =>
    k != Kinds.isa && k != Kinds.value) ++ [(Kinds.value,value)])
  return {doc with cells := doc.cells.insert id changed}

/-- Exact independent checked indexed export comparator (production
column specialization is unchanged by this stock-only study). Actual
authored rows also equal typed program finishing rows, not pixels. -/
private unsafe def checkExport (rt : Run.Runtime) (doc : Document)
    (r : Prelude.StockPreviewRequest) (rows : List CAD.Row) : IO Json := do
  let result ← CamExport.eval rt doc "machining program" [Value.u64 0]
    CAD.ProgramResult (mkConst ``CAD.ProgramResult)
  let program ← match result with
    | .ok p => pure p
    | .error e => throw (IO.userError e)
  require (equalRows program.finish rows) "Typed export lost/changed actual finishing rows"
  let plan ← match CAD.planFromGrid (Symbolic.sampleGridFrozen r.field program.setup program.face) program.setup with
    | .ok p => pure p
    | .error e => throw (IO.userError e)
  let parity ← match CAD.sampledPlanGcodeParity program plan with
    | .ok v => pure v
    | .error e => throw (IO.userError e)
  require parity "Exact checked G-code parity failed"
  return Json.mkObj [("exact",toJson parity),("finishPaths",toJson program.finish.length),
    ("gcodeLines",toJson (program.gcode.splitOn "\n").length)]

/-- Proof also exercised on malformed/vertical/stationary/oblique sweeps.
NaN payload equality is not asserted beyond both NaN for scalar display. -/
private def checkSweepEdges : IO Unit := do
  for a in ([⟨0,0,0⟩,⟨1,2,3⟩,⟨0,0,3⟩,⟨-3,2,1⟩] : List CAD.Point) do
    for b in ([⟨0,0,0⟩,⟨1,2,3⟩,⟨0,0,3⟩,⟨-3,2,1⟩] : List CAD.Point) do
      for radius in ([0,-1,0.75,1.5,0/0] : List Float) do
        let s : CAD.BallSweep := ⟨⟨a,b⟩,radius⟩
        let k := SweepKernel.prepare s
        for x in ([-3,0,0.5,1,3] : List Float) do
          for y in ([-3,0,0.5,1,3] : List Float) do
            require (equalHeight (s.lower x y) (k.lower x y)) "prepared sweep exact edge parity"

private def compareGrid (r : Prelude.StockPreviewRequest) (rs : List CAD.Row) :
    IO (Array (Option Float) × Json) := do
  let n := r.view.gridSize
  let (oldBase,t0) ← StockBench.timed (fun _ => CAD.stockBaseGrid r.field.run r.size n)
  let (fastBase,t1) ← StockBench.timed (fun _ => baseFrozen r.field r.size n)
  require (equalGrid oldBase fastBase && fastBase.size == n*n) "Frozen base exact parity"
  let (oldCut,t2) ← StockBench.timed (fun _ => CAD.stampStockGrid oldBase r.size r.radius rs n)
  let (fastCut,t3) ← StockBench.timed (fun _ => stampPrepared fastBase r.size r.radius rs n)
  require (equalGrid oldCut fastCut && fastCut.size == n*n) "Prepared stamp exact parity"
  require ((stampPrepared fastBase r.size 0 rs n).isEmpty) "Invalid radius accepted"
  return (fastCut,Json.mkObj [("n",toJson n),("oldBaseNs",toJson t0),("frozenBaseNs",toJson t1),
    ("oldStampNs",toJson t2),("preparedStampNs",toJson t3),("exact",toJson true)])

private def compareRaster (r : Prelude.StockPreviewRequest) (cut : Array (Option Float))
    (testLighting : Bool) : IO Json := do
  let .sixFace res := r.view | throw (IO.userError "Not six-face request")
  let stock := CAD.symmetricStockFromGrid r.size 64 cut
  let (packed,prep) ← StockBench.timed (fun _ => PackedStock.of stock)
  checkPacked stock packed
  let (oldPixels,oldNs) ← StockBench.timed (fun _ => CAD.render stock.field r.size r.material res)
  let (fastPixels,fastNs) ← StockBench.timed (fun _ => CAD.render packed.field r.size r.material res)
  require (oldPixels == fastPixels && oldPixels.size == res*res && oldPixels.any Option.isSome)
    "Packed stock full pixel parity"
  let oldBytes := rgba oldPixels
  let fastBytes := rgba fastPixels
  require (oldBytes == fastBytes) "Exact six-face RGBA"
  -- Full original Value raster + Graphic.read vs compact direct, exact shape parity.
  let (legacy,tLegacy) ← StockBench.timed (fun _ =>
    Graphic.read (Prelude.rasterBytes 0 0 360 360 res res oldBytes))
  let (direct,tDirect) ← StockBench.timed (fun _ => Prelude.compactRaster 0 0 360 360 res res fastBytes)
  require (legacy.isSome && decide (legacy = direct)) "Exact decoded Graphic/compact parity"
  let lighting ← if testLighting then do
    let (lights,tl) ← StockBench.timed (fun _ => StockBench.lightGrid packed.field r.size res)
    let (same,ts) ← StockBench.timed (fun _ => StockBench.recolor lights r.material)
    require (same == oldPixels) "Packed stock lighting factor parity"
    let (brass,tr) ← StockBench.timed (fun _ => StockBench.recolor lights "Brass C360")
    let (ref,tf) ← StockBench.timed (fun _ => CAD.render stock.field r.size "Brass C360" res)
    require (brass == ref) "Exact material-only recolor parity"
    pure (Json.mkObj [("lightingNs",toJson tl),("sameColorNs",toJson ts),
      ("recolorNs",toJson tr),("fullBrassNs",toJson tf),("exact",toJson true)])
  else pure Json.null
  return Json.mkObj [("resolution",toJson res),("packedPrepNs",toJson prep),
    ("oldRenderNs",toJson oldNs),("packedRenderNs",toJson fastNs),
    ("legacyValueDecodeNs",toJson tLegacy),("directCompactNs",toJson tDirect),
    ("rgbaBytes",toJson fastBytes.size),("exact",toJson true),("lighting",lighting)]

unsafe def run (rt : Run.Runtime) (doc : Document) : IO Json := do
  checkSweepEdges
  let size36 ← replaceControl doc "size · mm" (.f64 36)
  let depth16 ← replaceControl doc "control point depth · mm" (.f64 16)
  let dense ← replaceControl doc "knurl density" (.u64 16)
  let detailed ← replaceControl dense "samples per pass" (.u64 120)
  let brass ← replaceControl doc "material" (.text "Brass C360")
  let mut cases : Array Json := #[]
  for (tag,actual) in [("default",doc),("size36",size36),("depth16",depth16),
      ("density16-samples120",detailed),("brass",brass)] do
    let (r36,t36) ← request rt actual "knurl passes preview"
    let (r64,t64) ← request rt actual "machined cube preview"
    let start ← IO.monoNanosNow
    let answer ← CamExport.eval rt actual "knurling paths" [] CAD.PathAnswer (mkConst ``CAD.PathAnswer)
    let pathNs := (← IO.monoNanosNow)-start
    let rs ← match answer with | .ok rs => pure rs | .error e => throw (IO.userError e)
    require (r36.view.gridSize == 36 && r64.view.gridSize == 64) "Actual preview grids changed"
    require (equalRows (← rowsOf r36) rs && equalRows (← rowsOf r64) rs)
      "Actual typed preview lost/changed authored toolpath rows"
    if tag=="density16-samples120" then
      require (rs.length == 62 && rs.all (·.length == 121)) "Actual more-detailed authored knurl shape missing"
    let (cut36,g36) ← compareGrid r36 rs
    let (cut64,g64) ← compareGrid r64 rs
    -- Full actual decoded top path drawing parity: use exact stamped grid
    -- vs original no-memo request, preserves polylines, labels and raster.
    let ref36 ← decoded (Prelude.knurlPreview r36.field.run r36.size r36.radius r36.material r36.paths)
    let new36 ← decoded (Prelude.knurlPreviewWithGrid r36.size r36.material r36.paths fun _ => cut36)
    require (decide (ref36 = new36)) "Exact full top-path graphics parity"
    let raster ← compareRaster r64 cut64 (tag=="default" || tag=="density16-samples120")
    -- Independent checked producer/export test only two actual size cases;
    -- stock display neither supplies nor consumes candidate tool heights.
    let exportCheck ← if tag=="default" || tag=="size36" then checkExport rt actual r64 rs else pure Json.null
    let item := Json.mkObj [("case",toJson tag),("paths",toJson rs.length),
      ("segments",toJson (CAD.pathSegments rs).length),("typed36Ns",toJson t36),
      ("typed64Ns",toJson t64),("typedPathsNs",toJson pathNs),
      ("grid36",g36),("grid64",g64),("raster",raster),("export",exportCheck)]
    IO.println ("STOCK_FAST_CASE "++item.compress)
    cases := cases.push item
  return Json.mkObj [("verified",toJson true),("exactRows",toJson true),
    ("exactGrid",toJson true),("exactGraphics",toJson true),("cases",.arr cases)]

end Progred.StockFast
