import Progred.OrbitCamera
import Progred.NativeExactField

/-! A bounded, view-independent sampled surface. The lattice and triangle
proxy belong to the Lean worker, under the complete model-space key.
No native cache and no assumption that an arbitrary field is a distance
function. A sampled proxy is not a certificate for exact visibility. -/
namespace Progred.OrbitSurface
open Progred

def latticeWidth : Nat := 33
def refinedWidth : Nat := 65

/-- These are genuinely different model-space scalar sources. Do not use
a symbolic expression key for a sampled height grid or a time-selected
world sweep. Keys record only actual immutable inputs, not a camera. -/
inductive Source where
  | analytic (graph : String)
  | sampledStock (n : Nat) (packedHeights : Array UInt64)
  | idealVolume (baseGraph : String) (worldRows : Array (Array UInt64)) (completed : Nat)
  deriving DecidableEq

structure Key where
  source : Source
  sizeBits : UInt64
  latticeWidth : Nat
  deriving DecidableEq

def Key.of (f : Symbolic.Field) (size : Float) : Key :=
  ⟨.analytic (Symbolic.exportExpr f.expression),size.toBits,OrbitSurface.latticeWidth⟩

def Key.canRetain (key : Key) : Bool :=
  match key.source with
  | .analytic graph => graph.length ≤ 262144
  | .sampledStock n heights => n > 0 && n ≤ 128 && heights.size == n*n
  | .idealVolume graph rows _ =>
    graph.length ≤ 262144 && rows.size ≤ 4096 &&
      rows.foldl (fun n row => n+row.size) 0 ≤ 262144

structure Lattice where
  owner : Key
  width : Nat
  values : FloatArray
  reused : Nat := 0

structure Surface where
  private mk ::
  -- Retain model-space samples, independently of triangulation and camera.
  lattice : Lattice
  mesh : ByteArray
  vertexCount : Nat
  triangleCount : Nat
  mixedCells : Nat
  insideSamples : Nat
  latticeSized : lattice.values.size = lattice.width^3
  meshSized : mesh.size = 20+vertexCount*24+triangleCount*12
  bounded : lattice.width ≤ 65 ∧ vertexCount ≤ 180000 ∧ triangleCount ≤ 120000

/-- The packed index representation and retained samples have independent,
bounded lengths. The C boundary separately validates every index. -/
theorem Surface.mesh_bytes (s : Surface) :
    s.mesh.size = 20+s.vertexCount*24+s.triangleCount*12 := s.meshSized

@[extern "progred_orbit_mesh"]
private opaque meshNative (lattice : @& FloatArray) (n : UInt32) : IO ByteArray

@[extern "progred_orbit_raster"]
private opaque rasterNative (mesh : @& ByteArray) (n color : UInt32)
  (dx dy dz rx ry rz ux uy uz : Float) : IO ByteArray

def validSize (size : Float) : Bool :=
  CAD.finite size && decide (size ≥ 1e-100 ∧ size ≤ 1e100)

/-- Model-space lattice coordinates are identical for all angle and material
queries. This does not assert that a sign cell contains no hidden surface. -/
def coord (size : Float) (n k : Nat) : Float :=
  (-0.9+k.toFloat*(1.8/(n-1).toFloat))*size

private def index (n x y z : Nat) : Nat := x+n*(y+n*z)

/-- Reuse a previous sample only on an actual nested lattice coordinate
with identical binary64 coordinate bits. No interpolation of the field. -/
private def reusedSample (previous : Lattice) (size : Float) (n x y z : Nat) : Option Float := do
  guard (n == 2*previous.width-1 && x%2 == 0 && y%2 == 0 && z%2 == 0)
  guard ((coord size n x).toBits == (coord size previous.width (x/2)).toBits &&
    (coord size n y).toBits == (coord size previous.width (y/2)).toBits &&
    (coord size n z).toBits == (coord size previous.width (z/2)).toBits)
  let i := index previous.width (x/2) (y/2) (z/2)
  if h : i < previous.values.size then some (previous.values.get i h) else none

/-- A previous lattice from another immutable expression or size is not
even a candidate for nested sample reuse. This check is once per lattice. -/
def previousFor (key : Key) (previous : Option Lattice) : Option Lattice :=
  previous.filter fun l => decide (l.owner = key)

theorem previousFor_key (key : Key) (previous : Option Lattice) (l : Lattice)
    (h : previousFor key previous = some l) : l.owner = key := by
  cases previous with
  | none => simp [previousFor] at h
  | some _ =>
    simp [previousFor] at h
    exact h.2

def samplePrepared (owner : Key) (f : CAD.Field) (size : Float) (n : Nat) (live : IO Bool)
    (prior : Option Lattice := none) : IO (Option Lattice) := do
  if !(validSize size) || n < 2 || n > 65 then return none
  let previous := previousFor owner prior
  let mut values := FloatArray.emptyWithCapacity (n^3)
  let mut reused := 0
  for z in [:n] do
    if !(← live) then return none
    for y in [:n] do
      for x in [:n] do
        let value ← match previous.bind (fun lattice => reusedSample lattice size n x y z) with
          | some value => do
            reused := reused+1
            pure value
          | none => pure (f (coord size n x) (coord size n y) (coord size n z))
        if !CAD.finite value then return none
        values := values.push value
  if !(← live) then return none
  return some ⟨owner,n,values,reused⟩

/-- Independent reference lattice construction, with the same exact owner
check as the native-prepared path. A caller supplies the authored field,
not an arbitrary callback paired with a separately supplied key. -/
def samples (f : Symbolic.Field) (size : Float) (n : Nat) (live : IO Bool)
    (previous : Option Lattice := none) : IO (Option Lattice) :=
  samplePrepared (Key.of f size) f.run size n live previous

private def read32 (b : ByteArray) (i : Nat) : Nat :=
  b[i]!.toNat + 256*b[i+1]!.toNat + 65536*b[i+2]!.toNat + 16777216*b[i+3]!.toNat

def mesh (lattice : Lattice) (live : IO Bool) : IO (Option Surface) := do
  if !(← live) then return none
  if h : lattice.values.size = lattice.width^3 then
    try
      let data ← meshNative lattice.values lattice.width.toUInt32
      if !(← live) || data.size < 20 || data[0]! != 79 || data[1]! != 77 ||
          data[2]! != 73 || data[3]! != 49 then return none
      let v := read32 data 4
      let t := read32 data 8
      let mixed := read32 data 12
      let inside := read32 data 16
      if v == 0 || t == 0 then return none
      if hv : data.size = 20+v*24+t*12 then
        if hb : lattice.width ≤ 65 ∧ v ≤ 180000 ∧ t ≤ 120000 then
          return some ⟨lattice,data,v,t,mixed,inside,h,hv,hb⟩
      return none
    catch _ => return none
  else return none

/-- Thin or porous sampled geometry can warrant a denser model-space proxy.
Compare mixed cubes to occupied corner samples: this is an empirical
quality heuristic, not a certificate. Coarse samples are reused at the
exact nested positions. A capped finer mesh never destroys the valid
coarse one; the released exact renderer always uses the original field. -/
def buildPrepared (key : Key) (field : CAD.Field) (size : Float)
    (live : IO Bool) (allowRefine : Bool := true) : IO (Option Surface) := do
  if System.Platform.isEmscripten || !(← live) then return none
  let some lattice ← samplePrepared key field size key.latticeWidth live | return none
  let some coarse ← mesh lattice live | return none
  if allowRefine && key.latticeWidth == latticeWidth &&
      coarse.mixedCells > coarse.insideSamples && (← live) then
    if let some fine ← samplePrepared key field size refinedWidth live (some lattice) then
      if let some refined ← mesh fine live then return some refined
  if !(← live) then return none
  return some coarse

def build (f : Symbolic.Field) (size : Float) (live : IO Bool) : IO (Option Surface) := do
  if System.Platform.isEmscripten || !(← live) then return none
  let key := Key.of f size
  let f := (← NativeExactField.prepare f).getD f.run
  buildPrepared key f size live

def Surface.draw (s : Surface) (camera : OrbitCamera) (material : String)
    (n : Nat := 288) : IO (Option ByteArray) := do
  if n == 0 || n > 512 then return none
  let c := (CAD.packColor (CAD.materialColor material)).toUInt32
  let d := camera.direction
  let r := camera.right
  let u := camera.up
  try
    let bytes ← rasterNative s.mesh n.toUInt32 c d.x d.y d.z r.x r.y r.z u.x u.y u.z
    return if bytes.size == n*n*4 then some bytes else none
  catch _ => return none

structure Entry where
  key : Key
  -- A failed/empty sampled proxy is retained for this exact key as well:
  -- a coarse exact-ray draft remains available instead.
  surface : Option Surface

def find (key : Key) : List Entry → Option Entry
  | [] => none
  | e::es => if e.key = key then some e else find key es

/-- A camera query never recovers a surface for a different authored field
or size, including exact Float bits. No rounded key/hash-only hit. -/
theorem find_key (key : Key) (entries : List Entry) (e : Entry)
    (h : find key entries = some e) : e.key = key := by
  induction entries with
  | nil => simp [find] at h
  | cons first rest ih =>
    by_cases eq : first.key = key
    · simp [find,eq] at h
      subst e
      exact eq
    · exact ih (by simpa [find,eq] using h)

structure Memo where
  entries : List Entry := []
  hits : Nat := 0
  misses : Nat := 0

/-- At most two complete lattices and two packed meshes are kept; an obsolete
generation may not install new entries. The representation contains only
samples from one field and no camera-dependent data. -/
def Memo.askWith (m : Memo) (key : Key) (live : IO Bool)
    (build : List Entry → IO (Option Surface)) : IO (Option (Option Surface × Memo)) := do
  if !(← live) then return none
  if System.Platform.isEmscripten || !key.canRetain then return some (none,m)
  if let some e := find key m.entries then
    return some (e.surface,{m with
      entries := (e::m.entries.filter (·.key != key)).take 2
      hits := m.hits+1})
  let made ← build m.entries
  if !(← live) then return none
  -- A source-specific builder may transfer exact samples only after it
  -- has justified their new owner. Refuse a mismatched lattice at this
  -- boundary as well as checking the entry key during retrieval.
  let result := made.filter (fun s => decide (s.lattice.owner = key))
  let entries := (⟨key,result⟩::m.entries).take 2
  return some (result,{m with entries, misses := m.misses+1})

def Memo.ask (m : Memo) (f : Symbolic.Field) (size : Float) (live : IO Bool) :
    IO (Option (Option Surface × Memo)) := do
  if !(← live) then return none
  if !validSize size then return some (none,m)
  m.askWith (Key.of f size) live (fun _ => build f size live)

end Progred.OrbitSurface
