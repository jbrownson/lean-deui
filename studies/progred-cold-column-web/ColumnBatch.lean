import Progred.Prelude

/-! Exact vertical column transport boundary for an optional external
preview evaluator. No alternative CAM planning algorithm and no external
machining review/export. The native checked reference is unchanged. -/
namespace Progred.ColumnBatch
open Progred

/-- Full authored graph and local-coordinate inputs. The binary payload
is 24 bytes per origin, exact little-endian x/y/z Float bits. The
operation kind/policy/session/generation are additional transport metadata. -/
structure Request where
  graph : String
  face : Nat
  steps : Nat
  extentBits : UInt64
  count : Nat
  origins : ByteArray

def Request.exact (a b : Request) : Bool :=
  a.graph == b.graph && a.face == b.face && a.steps == b.steps &&
    a.extentBits == b.extentBits && a.count == b.count && a.origins.data == b.origins.data

def extent (q : Request) : Float := Float.ofBits q.extentBits

def putBits (bytes : ByteArray) (v : UInt64) : ByteArray := Id.run do
  let mut out := bytes
  for i in [:8] do
    out := out.push ((v >>> (8*i).toUInt64).toNat.toUInt8)
  return out

def putFloat (bytes : ByteArray) (v : Float) : ByteArray :=
  putBits bytes v.toBits

def putPoint (bytes : ByteArray) (p : CAD.Point) : ByteArray :=
  putFloat (putFloat (putFloat bytes p.x) p.y) p.z

def getBits (bytes : ByteArray) (at_ : Nat) : UInt64 := Id.run do
  let mut out : UInt64 := 0
  for i in [:8] do
    out := out ||| (bytes[at_+i]!.toNat.toUInt64 <<< (8*i).toUInt64)
  return out

def pointAt (q : Request) (i : Nat) : CAD.Point :=
  let at_ := 24*i
  ⟨Float.ofBits (getBits q.origins at_),Float.ofBits (getBits q.origins (at_+8)),
    Float.ofBits (getBits q.origins (at_+16))⟩

def direction : CAD.Point := ⟨0,0,1⟩
def sampleAt (origin : CAD.Point) (t : Float) : CAD.Point :=
  origin.add (direction.scale t)

/-- Exact indexed CAM lattice, using the same setup checks and arithmetic
as CAD.sampleGridWith. The authoritative consumer below still calls
CAD.sampleGridWith; a disagreement in lattice identity is a backend
fallback, never a changed numerical grid. -/
def camRequest (r : Prelude.MachiningPreviewRequest) : Except String Request := do
  let some _ := CAD.Face.ofNat? r.faceNumber | throw "Face must be 0..5"
  let s := r.setup
  if !s.valid then throw "Invalid stock, cutter, step, floor or clearance."
  let ext := s.stockSize/2+s.radius
  let requested := min (s.stepover/2) (s.radius/4)
  let n := (Float.ceil (2*ext/requested)).toUInt64.toNat
  if n == 0 || n > 160 then
    throw "Sampling budget exceeded; choose larger tool/stepover or smaller stock."
  let spacing := 2*ext/n.toFloat
  let graph := Symbolic.exportExpr r.field.expression
  if graph.isEmpty || graph.utf8ByteSize > 65536 then
    throw "FIELD1 column graph exceeds exact worker budget"
  let count := (n+1)*(n+1)
  let mut origins := ByteArray.empty
  for j in [:n+1] do
    for i in [:n+1] do
      let x := -ext+spacing*i.toFloat
      let y := -ext+spacing*j.toFloat
      origins := putPoint origins ⟨x,y,0⟩
  return ⟨graph,r.faceNumber,96,ext.toBits,count,origins⟩

/-- Validate the bounded, exact binary request before any pointer/index
reads. No signed-zero simplification or normalized coordinates. -/
def validRequest (q : Request) : Bool :=
  let ext := extent q
  let last := ext-(2*ext)*q.steps.toFloat/q.steps.toFloat
  !q.graph.isEmpty && decide (q.graph.utf8ByteSize ≤ 65536) &&
    decide (q.face ≤ 5) && (q.steps == 24 || q.steps == 96) &&
    q.count != 0 && decide (q.count ≤ 161*161) &&
    q.origins.size == 24*q.count && CAD.finite ext && CAD.finite last &&
    decide (ext > 0)

/-- Decode only complete bounded arrays. Record tag+zero padding occupy
the first eight bytes; local ray times are the next two F64 words.
Transport errors are not field or machining diagnostics: callers may
fall back to the original typed reference, but never salvage partial rows. -/
def decode (q : Request) (bytes : ByteArray) : Except String (Array (Option CAD.RayEntry)) := do
  if !validRequest q || bytes.size != 24*q.count then throw "Invalid complete column batch"
  let ext := extent q
  let last := ext-(2*ext)*q.steps.toFloat/q.steps.toFloat
  let mut out := Array.emptyWithCapacity q.count
  for i in [:q.count] do
    let origin := pointAt q i
    if !CAD.finite origin.x || !CAD.finite origin.y || origin.z.toBits != 0 then
      throw "Invalid local column origin"
    let at_ := i*24
    let tag := getBits bytes at_
    let lo := Float.ofBits (getBits bytes (at_+8))
    let hi := Float.ofBits (getBits bytes (at_+16))
    if tag == 0 then
      if lo.toBits != 0 || hi.toBits != 0 then throw "Nonempty column miss payload"
      out := out.push none
    else if tag == 1 then
      if lo.toBits != ext.toBits || hi.toBits != 0 then throw "Bad clipped start"
      out := out.push (some ⟨sampleAt origin lo,none⟩)
    else if tag == 2 then
      if !CAD.finite lo || !CAD.finite hi || !(last ≤ lo && lo ≤ hi && hi ≤ ext) then
        throw "Bad out-of-range/nonfinite/reversed column bracket"
      out := out.push (some ⟨sampleAt origin lo,some (sampleAt origin hi)⟩)
    else throw "Unknown column tag or nonzero padding"
  return out

/-- Feed actual local brackets into the original checked grid assembler.
Use full exact coordinate keys, not grid index reconstructed from
division/rounding. No external worker manufactures cutter heights. -/
def checkedGrid (r : Prelude.MachiningPreviewRequest) (q : Request)
    (bytes : ByteArray) : Except String CAD.HeightGrid := do
  let expected ← camRequest r
  if !q.exact expected then throw "Column request does not match actual typed CAM lattice"
  let rays ← decode q bytes
  let mut byPoint : Std.HashMap (UInt64 × UInt64) (Option CAD.RayEntry) := {}
  for i in [:rays.size] do
    let p := pointAt q i
    byPoint := byPoint.insert (p.x.toBits,p.y.toBits) rays[i]!
  if byPoint.size != q.count then throw "Repeated column lattice coordinate bits"
  CAD.sampleGridWith (fun ext x y =>
    if ext.toBits != q.extentBits then .error "Wrong column lattice extent"
    else match byPoint[(x.toBits,y.toBits)]? with
      | some ray => .ok ray
      | none => .error "Wrong column lattice coordinate") r.setup

def planFromBytes (r : Prelude.MachiningPreviewRequest) (q : Request)
    (bytes : ByteArray) : Except String CAD.Plan :=
  CAD.planFromGrid (checkedGrid r q bytes) r.setup

/-- The shared checked planner depends only on its supplied ray answers;
equal callback meanings are an equality of actual validated grids, not
a claim about the external FFI or sampling adequacy. -/
theorem grid_congr (s : CAD.Setup)
    (a b : Float → Float → Float → Except String (Option CAD.RayEntry))
    (h : ∀ e x y, a e x y = b e x y) :
    CAD.sampleGridWith a s = CAD.sampleGridWith b s := by
  rw [show a = b from funext fun e => funext fun x => funext fun y => h e x y]

/-- The row assembly and validation after a grid result are still the
original pure function; identical validated grids cannot change that plan. -/
theorem plan_congr (s : CAD.Setup) (a b : Except String CAD.HeightGrid)
    (h : a = b) : CAD.planFromGrid a s = CAD.planFromGrid b s := by rw [h]

end Progred.ColumnBatch
