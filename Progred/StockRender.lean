import Progred.ColumnSpecialization
import Init.Data.FloatArray.Basic

/-! Exact numerical acceleration for the existing sampled stock preview.
The original CAD functions remain the independent reference; none of this
module produces a cutter motion or controller code. The sweep
factorization theorem and numerical regression preserve the original
sampling lattice, operation order, default/missing values and color. -/
namespace Progred.StockRender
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
  · simp only [if_pos h, SweepKernel.lower] <;> rfl
  · by_cases hlen : (!decide (Float.sqrt ((s.centres.stop.x-s.centres.start.x)*(s.centres.stop.x-s.centres.start.x)+(s.centres.stop.y-s.centres.start.y)*(s.centres.stop.y-s.centres.start.y)) > 0)) = true
    · simp only [if_neg h, if_pos hlen, SweepKernel.lower] <;> rfl
    · simp only [if_neg h, if_neg hlen, SweepKernel.lower] <;> rfl

/-- Same conservative rectangle and row order, exact precomputed grid
coordinates, same persistent Option(Float) lattice updates and min. -/
@[noinline] def stampPreparedSegments (initial : Array (Option Float)) (size radius : Float)
    (segments : List CAD.Segment) (n : Nat) : Array (Option Float) := Id.run do
  if !CAD.stockGridValid size radius n || initial.size != n*n then return #[]
  let step := size/n.toFloat
  let mut coordinates := FloatArray.emptyWithCapacity n
  for i in [:n] do coordinates := coordinates.push (-size/2+(i.toFloat+0.5)*step)
  let coord := fun i : Nat => coordinates[i]!
  let index := fun x : Float => (max 0 (min (n-1).toFloat ((x+size/2)/step))).toUInt64.toNat
  let mut out := initial
  for segment in segments do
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

def stampPrepared (initial : Array (Option Float)) (size radius : Float)
    (paths : List CAD.Row) (n : Nat) : Array (Option Float) :=
  stampPreparedSegments initial size radius (CAD.pathSegments paths) n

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

@[inline] def PackedStock.readIndex (s : PackedStock) (k : Nat) : Float :=
  if h : k < s.heights.size then s.heights.get k h else -s.size

@[inline] private def at_ (s : PackedStock) (i j : Nat) : Float :=
  s.readIndex (j*s.n+i)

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

/-- Exact packed height indices read by this bilinear pair. The invalid
pair has a constant height and reads no packed value. Keep even repeated
or zero-weight inputs: the field's Float operation order is unchanged. -/
def PackedStock.pairIndices (s : PackedStock) (x y : Float) : List Nat :=
  let a := axis s x
  let b := axis s y
  if !a.valid || !b.valid then []
  else [b.i*s.n+a.i,b.i*s.n+a.next,b.next*s.n+a.i,b.next*s.n+a.next]

private theorem axis_eq (s t : PackedStock) (x : Float)
    (sz : s.size = t.size) (n : s.n = t.n) : axis s x = axis t x := by
  simp [axis,sz,n]

/-- Equal actual values at precisely the pair's support are sufficient for
the existing bilinear operation to return exactly the same value. The
runtime compares packed IEEE words and separately tests that boundary. -/
theorem pairHeight_eq_of_support (s t : PackedStock) (x y : Float)
    (sz : s.size = t.size) (n : s.n = t.n)
    (h : ∀ i ∈ s.pairIndices x y, s.readIndex i = t.readIndex i) :
    height s (axis s x) (axis s y) = height t (axis t x) (axis t y) := by
  rw [← axis_eq s t x sz n, ← axis_eq s t y sz n]
  by_cases invalid : (! (axis s x).valid || !(axis s y).valid) = true
  · simp [height,invalid,sz]
  · let a := axis s x
    let b := axis s y
    have h₁ := h (b.i*s.n+a.i) (by simp [PackedStock.pairIndices,a,b,invalid])
    have h₂ := h (b.i*s.n+a.next) (by simp [PackedStock.pairIndices,a,b,invalid])
    have h₃ := h (b.next*s.n+a.i) (by simp [PackedStock.pairIndices,a,b,invalid])
    have h₄ := h (b.next*s.n+a.next) (by simp [PackedStock.pairIndices,a,b,invalid])
    simp [height,at_,invalid,← n,a,b,h₁,h₂,h₃,h₄]

def PackedStock.support (s : PackedStock) (x y z : Float) : List Nat :=
  s.pairIndices y z ++ s.pairIndices z x ++ s.pairIndices x y

/-- A point whose three paired support sets read the same values evaluates
to the same scalar, with no change to the original Float arithmetic. -/
theorem PackedStock.field_eq_of_support (s t : PackedStock) (x y z : Float)
    (sz : s.size = t.size) (n : s.n = t.n)
    (h : ∀ i ∈ s.support x y z, s.readIndex i = t.readIndex i) :
    s.field x y z = t.field x y z := by
  have hyz := pairHeight_eq_of_support s t y z sz n
    (fun i hi => h i (by simp [PackedStock.support,hi]))
  have hzx := pairHeight_eq_of_support s t z x sz n
    (fun i hi => h i (by simp [PackedStock.support,hi]))
  have hxy := pairHeight_eq_of_support s t x y sz n
    (fun i hi => h i (by simp [PackedStock.support,hi]))
  simp only [PackedStock.field]
  rw [← sz,← n]
  split
  · rfl
  · rw [hyz,hzx,hxy]

structure Lighting where
  intensity : Float
  glossy : Float

/-- Same ray trace, normals, coefficients and pixel order as CAD.render;
only color multiplication/packing is separated. Pure Lean fallback only,
not a claim of equivalence to the distinct optional Fidget shading path. -/
@[noinline] def lightGrid (f : CAD.Field) (size : Float) (resolution : Nat) :
    Array (Option Lighting) := Id.run do
  if !finite size || !(size > 0) || resolution == 0 || resolution > 512 then
    return #[]
  let direction : CAD.Point := ⟨0.577350269,0.577350269,0.577350269⟩
  let right : CAD.Point := ⟨0.707106781,-0.707106781,0⟩
  let up : CAD.Point := ⟨-0.40824829,-0.40824829,0.81649658⟩
  let light : CAD.Point := (CAD.Point.mk 0.25 0.55 0.85).normalized
  let side := size*1.52
  let pixel := side/resolution.toFloat
  let mut output := #[]
  for j in [:resolution] do
    for i in [:resolution] do
      let u := -side/2+(i.toFloat+0.5)*pixel
      let v := side/2-(j.toFloat+0.5)*pixel
      let origin := (right.scale u).add (up.scale v)
      let hit := CAD.trace f origin direction (size*0.95) 32
      let sample := hit.map fun p =>
        let n := CAD.normal f p (size/2000)
        let diffuse := max 0 (n.dot light)
        let halfVector := (light.add direction).normalized
        let spec := max 0 (n.dot halfVector)
        let glossy := spec*spec*spec*spec*spec*spec*spec*spec
        let intensity := 0.22 + 0.70*diffuse
        (⟨intensity,glossy⟩ : Lighting)
      output := output.push sample
  return output

@[noinline] def recolor (samples : Array (Option Lighting)) (material : String) :
    Array (Option Nat) :=
  let base := CAD.materialColor material
  samples.map (fun s => s.map fun p =>
    CAD.packColor ((base.scale p.intensity).add (CAD.Point.mk 0.24 0.24 0.24 |>.scale p.glossy)))

def rgba (pixels : Array (Option Nat)) : ByteArray :=
  pixels.foldl (fun bs v =>
    let c := v.getD 0x151d2c
    bs.push ((c/65536)%256).toUInt8 |>.push ((c/256)%256).toUInt8
      |>.push (c%256).toUInt8 |>.push 255) ByteArray.empty


end Progred.StockRender
