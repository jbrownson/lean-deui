import Progred.OrbitCamera

/-! Isolated nested sampling of the *final* Lean raster pixel centres.
No independent low-resolution camera, no geometry approximation in the
finished raster, no use for cutter targets or export. -/
namespace Progred.ProgressiveRaster
open CAD

structure Kernel where
  field : CAD.Field
  size : Float
  side : Float
  pixel : Float
  direction : CAD.Point
  right : CAD.Point
  up : CAD.Point
  light : CAD.Point
  base : CAD.Point

def Kernel.of (f : CAD.Field) (size : Float) (material : String) (n : Nat)
    (camera : OrbitCamera := .home) : Kernel :=
  let side := size*1.52
  ⟨f,size,side,side/n.toFloat,camera.direction,camera.right,camera.up,
    (CAD.Point.mk 0.25 0.55 0.85).normalized,CAD.materialColor material⟩

/-- Color-independent part of the original pure Lean shading. Retain the
two binary64 values before color multiplication and packing, not a rounded
normal/color and not a native Fidget shader result. -/
structure Lighting where
  intensity : Float
  glossy : Float

def Lighting.shade (base : CAD.Point) (l : Lighting) : Nat :=
  CAD.packColor ((base.scale l.intensity).add (CAD.Point.mk 0.24 0.24 0.24 |>.scale l.glossy))

/-- Exact original CAD.render operation order at the final (i,j).
Identical trace steps, finite-difference normals and coefficients. -/
@[noinline] def Kernel.sampleLight (k : Kernel) (i j : Nat) : Option Lighting :=
  let u := -k.side/2+(i.toFloat+0.5)*k.pixel
  let v := k.side/2-(j.toFloat+0.5)*k.pixel
  let origin := (k.right.scale u).add (k.up.scale v)
  let hit := CAD.trace k.field origin k.direction (k.size*0.95) 32
  hit.map fun p =>
    let n := CAD.normal k.field p (k.size/2000)
    let diffuse := max 0 (n.dot k.light)
    let halfVector := (k.light.add k.direction).normalized
    let spec := max 0 (n.dot halfVector)
    let glossy := spec*spec*spec*spec*spec*spec*spec*spec
    let intensity := 0.22 + 0.70*diffuse
    ⟨intensity,glossy⟩

@[noinline] def Kernel.sample (k : Kernel) (i j : Nat) : Option Nat :=
  (k.sampleLight i j).map (Lighting.shade k.base)

/-- The original one-shot shading law, stated directly in the kernel's
pointwise inputs. Factoring out retained binary64 lighting does not
reassociate any ray, normal or color arithmetic. -/
theorem Kernel.sample_original (k : Kernel) (i j : Nat) :
    k.sample i j =
      let u := -k.side/2+(i.toFloat+0.5)*k.pixel
      let v := k.side/2-(j.toFloat+0.5)*k.pixel
      let origin := (k.right.scale u).add (k.up.scale v)
      let hit := CAD.trace k.field origin k.direction (k.size*0.95) 32
      hit.map fun p =>
        let n := CAD.normal k.field p (k.size/2000)
        let diffuse := max 0 (n.dot k.light)
        let halfVector := (k.light.add k.direction).normalized
        let spec := max 0 (n.dot halfVector)
        let glossy := spec*spec*spec*spec*spec*spec*spec*spec
        let intensity := 0.22 + 0.70*diffuse
        CAD.packColor ((k.base.scale intensity).add (CAD.Point.mk 0.24 0.24 0.24 |>.scale glossy)) := by
  simp only [Kernel.sample, Kernel.sampleLight, Option.map_map] <;> rfl

/-- One shared phase 2: for stride 8,4,2,1 the congruences are
2 mod 8, 2 mod 4, 0 mod 2, 0 mod 1. They are nested final-pixel indices. -/
def onLattice (stride i : Nat) : Bool := i % stride == 2 % stride

theorem nested96 : (List.range 96).all (fun i =>
    (!onLattice 8 i || onLattice 4 i) &&
    (!onLattice 4 i || onLattice 2 i) &&
    (!onLattice 2 i || onLattice 1 i) && onLattice 1 i) = true := by decide

/-- Extending the published refinement sequence by stride 16 retains
all earlier final-lattice coordinates. This is independent of image size. -/
theorem nested16 (i : Nat) (h : onLattice 16 i = true) : onLattice 8 i = true := by
  simp [onLattice] at h ⊢
  omega

structure State where
  generation : Nat
  kernel : Kernel
  n : Nat
  stride : Nat
  cursor : Nat
  rays : Nat
  foreground : Nat
  pixels : Array (Option Nat)
  visited : ByteArray
  lights : Array (Option Lighting)

@[noinline] def start (gen : Nat) (f : CAD.Field) (size : Float) (material : String)
    (n : Nat) (camera : OrbitCamera := .home) : Option State := Id.run do
  if !CAD.finite size || !(size > 0) || n < 8 || n > 512 then return none
  let mut mask := ByteArray.empty
  for _ in [:n*n] do mask := mask.push 0
  return some ⟨gen,Kernel.of f size material n camera,n,(if n ≥ 256 then 16 else 8),0,0,0,
    Array.replicate (n*n) none,mask,Array.replicate (n*n) none⟩

def State.width (s : State) : Nat := (s.n+s.stride-1-(2%s.stride))/s.stride
def State.done (s : State) : Bool := s.cursor == s.width*s.width
def State.complete (s : State) : Bool := s.stride == 1 && s.done
def State.next (s : State) : Option State :=
  if s.done && s.stride > 1 then some {s with stride := s.stride/2, cursor := 0} else none

/-- At most budget new final-pixel rays per chunk. An already visited
pixel is never evaluated again (including transparent/no-hit pixels).
Mask is one byte per final pixel, not an expensive ray cache. -/
@[noinline] def chunk (state : State) (budget : Nat) : State := Id.run do
  let mut s := state
  let mut made := 0
  let width := s.width
  let offset := 2%s.stride
  for cursor in [s.cursor:width*width] do
    if made >= budget then break
    let i := offset+(cursor%width)*s.stride
    let j := offset+(cursor/width)*s.stride
    let index := j*s.n+i
    if s.visited[index]! == 0 then
      let light := s.kernel.sampleLight i j
      let color := light.map (Lighting.shade s.kernel.base)
      s := {s with
        pixels := s.pixels.set! index color
        lights := s.lights.set! index light
        visited := s.visited.set! index 1
        rays := s.rays+1
        foreground := s.foreground+(if color.isSome then 1 else 0)}
      made := made+1
    s := {s with cursor := cursor+1}
  return s

/-- Runtime generation read before each bounded quantum. A superseded
task can finish at most one in-flight quantum; it does not publish here. -/
def finishStage (isCurrent : IO Bool) (state : State) : IO (Option State) := do
  let mut s := state
  if !(← isCurrent) then return none
  while !s.done do
    if !(← isCurrent) then return none
    s := chunk s 64
  if !(← isCurrent) then return none
  return some s

structure Frame where
  generation : Nat
  width : Nat
  samples : Nat
  complete : Bool
  rgba : ByteArray

/-- The owner checks generation again at publication, not only at start.
In a real worker the owner applies the same check after dequeuing. -/
def accept (active : Nat) (frame : Frame) : Option Frame :=
  if frame.generation = active then some frame else none

theorem staleFrame (active : Nat) (frame : Frame) (h : frame.generation ≠ active) :
    accept active frame = none := by simp [accept,h]

private def appendColor (bytes : ByteArray) (c : Option Nat) : ByteArray :=
  let color := c.getD 0x151d2c
  bytes.push ((color/65536)%256).toUInt8 |>.push ((color/256)%256).toUInt8
    |>.push (color%256).toUInt8 |>.push 255

/-- Only the completed exact final lattice is eligible for retention.
A transparent ray has no lighting but is still a visited pixel. -/
def State.completeLights (s : State) : Option (Array (Option Lighting)) :=
  if s.complete && s.rays == s.n*s.n && s.lights.size == s.n*s.n &&
      s.visited.size == s.n*s.n && s.visited.data.all (· == 1) then
    some s.lights
  else none

/-- Same exact final row-major pixel packing as frame, without recasting
a ray or recomputing its normal; no nearest-neighbor approximation. -/
@[noinline] def recolor (lights : Array (Option Lighting)) (material : String) : ByteArray :=
  let base := CAD.materialColor material
  lights.foldl (fun bytes light =>
    appendColor bytes (light.map (Lighting.shade base))) ByteArray.empty

private def nearest (s : State) (i : Nat) : Nat :=
  let offset := 2%s.stride
  if i ≤ offset then offset
  else offset+min (s.width-1) ((i-offset+s.stride/2)/s.stride)*s.stride

/-- A provisional frame copies nearest already-computed representative
colors, never casts extra rays. Complete flag and count are explicit.
Stride one is the original row-major pixel order, not a resize. -/
@[noinline] def frame (s : State) : Option Frame := Id.run do
  if !s.done then return none
  let mut bytes := ByteArray.empty
  for j in [:s.n] do
    for i in [:s.n] do
      let index := nearest s j*s.n+nearest s i
      if s.visited[index]! != 1 then return none
      bytes := appendColor bytes s.pixels[index]!
  return some ⟨s.generation,s.width,s.rays,s.complete,bytes⟩


end Progred.ProgressiveRaster
