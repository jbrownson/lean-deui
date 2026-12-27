import Progred.CamExport
import Lean.Data.Json

/-! Isolated nested sampling of the *final* Lean raster pixel centres.
No independent low-resolution camera, no geometry approximation in the
finished raster, no use for cutter targets or export. -/
open Lean Progred
namespace Progred.ProgressiveBench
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

def Kernel.of (f : CAD.Field) (size : Float) (material : String) (n : Nat) : Kernel :=
  let side := size*1.52
  ⟨f,size,side,side/n.toFloat,⟨0.577350269,0.577350269,0.577350269⟩,
    ⟨0.707106781,-0.707106781,0⟩,⟨-0.40824829,-0.40824829,0.81649658⟩,
    (CAD.Point.mk 0.25 0.55 0.85).normalized,CAD.materialColor material⟩

/-- Exact original CAD.render operation order at the final (i,j).
Identical trace steps, finite-difference normals, coefficients and packing. -/
@[noinline] def Kernel.sample (k : Kernel) (i j : Nat) : Option Nat :=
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
    CAD.packColor ((k.base.scale intensity).add (CAD.Point.mk 0.24 0.24 0.24 |>.scale glossy))

/-- One shared phase 2: for stride 8,4,2,1 the congruences are
2 mod 8, 2 mod 4, 0 mod 2, 0 mod 1. They are nested final-pixel indices. -/
def onLattice (stride i : Nat) : Bool := i % stride == 2 % stride

theorem nested96 : (List.range 96).all (fun i =>
    (!onLattice 8 i || onLattice 4 i) &&
    (!onLattice 4 i || onLattice 2 i) &&
    (!onLattice 2 i || onLattice 1 i) && onLattice 1 i) = true := by decide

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

@[noinline] def start (gen : Nat) (f : CAD.Field) (size : Float) (material : String)
    (n : Nat) : Option State := Id.run do
  if !CAD.finite size || !(size > 0) || n < 8 || n > 160 || n%8 != 0 then return none
  let mut mask := ByteArray.empty
  for _ in [:n*n] do mask := mask.push 0
  return some ⟨gen,Kernel.of f size material n,n,8,0,0,0,Array.replicate (n*n) none,mask⟩

def State.width (s : State) : Nat := s.n/s.stride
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
      let color := s.kernel.sample i j
      s := {s with
        pixels := s.pixels.set! index color
        visited := s.visited.set! index 1
        rays := s.rays+1
        foreground := s.foreground+(if color.isSome then 1 else 0)}
      made := made+1
    s := {s with cursor := cursor+1}
  return s

/-- Runtime generation read before each bounded quantum. A superseded
task can finish at most one in-flight quantum; it does not publish here. -/
def finishStage (active : IO.Ref Nat) (state : State) : IO (Option State) := do
  let mut s := state
  if (← active.get) != s.generation then return none
  while !s.done do
    if (← active.get) != s.generation then return none
    s := chunk s 64
  if (← active.get) != s.generation then return none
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

def require (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

/-- Exhaust every visited coordinate after each stage; the number of
actual sample calls must equal the count of distinct visited cells. -/
def coverage (s : State) : IO Unit := do
  require (s.done && s.rays == s.width*s.width && s.rays ≤ s.n*s.n) "ray count"
  require (s.pixels.size == s.n*s.n && s.visited.size == s.n*s.n) "state bound"
  let mut count := 0
  for j in [:s.n] do
    for i in [:s.n] do
      let visited := s.visited[j*s.n+i]! == 1
      require (visited == (onLattice s.stride i && onLattice s.stride j)) "nested coverage"
      if visited then count := count+1
  require (count == s.rays) "duplicate sample call"
  require (s.foreground > 0 && s.foreground ≤ s.rays) "stage has no visible solid"

/-- Actual runtime dependencies bracket the pure computation. Small
allocation heartbeat counts are a proxy, not physical heap byte counts. -/
@[noinline] def timed (f : Unit → α) : IO (α × Nat × Nat) := do
  let job ← IO.mkRef f
  let result ← IO.mkRef (none : Option α)
  let t ← IO.monoNanosNow
  let h ← IO.getNumHeartbeats
  let action ← job.get
  result.set (some (action ()))
  let h2 ← IO.getNumHeartbeats
  let stop ← IO.monoNanosNow
  let some value ← result.get | throw (IO.userError "Missing timed result")
  return (value,stop-t,h2-h)

def must (opt : Option α) (message : String) : IO α :=
  match opt with | some a => pure a | none => throw (IO.userError message)

def cancellationCheck (f : CAD.Field) (size : Float) : IO Unit := do
  let active ← IO.mkRef 100
  let s ← must (start 100 f size "Aluminum 6061" 96) "start"
  let inFlight := chunk s 64
  require (inFlight.rays == 64 && !inFlight.done && (frame inFlight).isNone) "bounded quantum"
  let done ← must (← finishStage active inFlight) "first stage"
  let old ← must (frame done) "old frame"
  active.set 101
  require ((← finishStage active inFlight).isNone && (← finishStage active done).isNone) "stale task continued"
  require ((accept (← active.get) old).isNone) "stale frame accepted"
  let fresh ← must (start 101 f size "Aluminum 6061" 96) "fresh state"
  require (fresh.rays == 0 && fresh.generation == 101) "cross-request reuse"
  let done ← must (← finishStage active fresh) "new stage"
  let current ← must (frame done) "new frame"
  require ((accept (← active.get) current).isSome && current.samples == 144 &&
      !current.complete) "new provisional publication"

/-- Measured original reference+packing, versus cumulative progression
including stage packing. Evidence contains only numbers, not all images.
No final rendering work is discarded between stages. -/
def benchRaster (name : String) (f : CAD.Field) (size : Float) (material : String) : IO Json := do
  let n := 96
  let active ← IO.mkRef 1
  let (ref,referenceNs,referenceAlloc) ← timed (fun _ => Prelude.implicitRGBA f size material n)
  let original ← must ref "original raster"
  require (referenceNs > 100000 && original.size == n*n*4) "invalid reference time/size"
  let begin ← IO.monoNanosNow
  let (s,initNs,initAlloc) ← timed (fun _ => start 1 f size material n)
  let mut state ← must s "progressive start"
  let mut evidence : Array Json := #[]
  let mut workNs := initNs
  let mut alloc := initAlloc
  let mut full : Option ByteArray := none
  for expected in [12,24,48,96] do
    let t ← IO.monoNanosNow
    let h ← IO.getNumHeartbeats
    state ← must (← finishStage active state) "progressive stage"
    let h2 ← IO.getNumHeartbeats
    let stepNs := (← IO.monoNanosNow)-t
    let (out,packNs,packAlloc) ← timed (fun _ => frame state)
    let f ← must out "stage frame"
    let accepted ← must (accept (← active.get) f) "stale publication"
    let wallNs := (← IO.monoNanosNow)-begin
    workNs := workNs+stepNs+packNs
    alloc := alloc+(h2-h)+packAlloc
    coverage state
    require (f.width == expected && accepted.samples == expected*expected &&
      f.complete == (expected == n) && f.rgba.size == n*n*4 && stepNs > 0) "stage metadata"
    if f.complete then full := some f.rgba
    evidence := evidence.push (Json.mkObj [("width",toJson f.width),
      ("rays",toJson f.samples),("foregroundRays",toJson state.foreground),
      ("complete",toJson f.complete),("stepNs",toJson stepNs),("packNs",toJson packNs),
      ("cumulativeWorkNs",toJson workNs),("wallNs",toJson wallNs),
      ("cumulativeSmallAllocations",toJson alloc),("cellSlots",toJson state.pixels.size),
      ("maskBytes",toJson state.visited.size),("frameRGBABytes",toJson f.rgba.size)])
    if expected < n then state ← must state.next "next dyadic stage"
  let final ← must full "final raster"
  require (final.data == original.data && state.rays == n*n) "final RGBA or ray count changed"
  return Json.mkObj [("kind",toJson name),("size",toJson size),("material",toJson material),
    ("referenceNs",toJson referenceNs),("referenceSmallAllocations",toJson referenceAlloc),
    ("totalRays",toJson state.rays),("finalBytesIdentical",toJson true),("stages",toJson evidence)]

private def replacing (doc : Document) (name : String) (newValue : Value) : IO Document := do
  let some (id,v) := CamExport.namedCell doc name | throw (IO.userError s!"Missing {name}")
  let .record fields := v | throw (IO.userError "Not a wrapper")
  let changed := Value.ofKind Kinds.valueWrapper ((fields.toList.filter fun (k,_) =>
      k != Kinds.isa && k != Kinds.value) ++ [(Kinds.value,newValue)])
  return {doc with cells := doc.cells.insert id changed}

unsafe def analytic (rt : Run.Runtime) (doc : Document) : IO Prelude.AnalyticFieldRequest :=
  CamExport.eval rt doc "analytic field view" [] Prelude.AnalyticFieldRequest
    (mkConst ``Prelude.AnalyticFieldRequest)

unsafe def rows (rt : Run.Runtime) (doc : Document) : IO (List CAD.Row) := do
  let result ← CamExport.eval rt doc "knurling paths" [] CAD.PathAnswer (mkConst ``CAD.PathAnswer)
  match result with | .ok rs => pure rs | .error e => throw (IO.userError e)

unsafe def run (rt : Run.Runtime) (doc : Document) : IO Json := do
  let denser ← replacing doc "knurl density" (.u64 8)
  let bigger ← replacing doc "size · mm" (.f64 36)
  let brass ← replacing doc "material" (Value.text "Brass C360")
  let a ← analytic rt doc
  let b ← analytic rt denser
  require (a.size == 30 && min a.resolution 96 == 96 &&
    Symbolic.exportExpr a.field.expression == Symbolic.exportExpr b.field.expression &&
    a.material == b.material) "actual analytic density independence"
  cancellationCheck a.field.run a.size
  let mut evidence : Array Json := #[]
  for (label,d,passes) in [("default",doc,18),("density8",denser,30),
      ("size36",bigger,18),("brass",brass,18)] do
    let begin ← IO.monoNanosNow
    let request ← analytic rt d
    let paths ← rows rt d
    let inputNs := (← IO.monoNanosNow)-begin
    require (paths.length == passes && min request.resolution 96 == 96) "actual authored paths"
    if label == "size36" then require (request.size == 36) "size edit"
    if label == "brass" then require (request.material == "Brass C360") "material edit"
    let some (_,radius) := CamExport.namedCell d "ball tool radius · mm"
      | throw (IO.userError "missing cutter radius")
    require (decide (radius.field? Kinds.value = some (Value.f64 1.5))) "unexpected cutter radius"
    let analyticResult ← benchRaster "analytic Lean fallback" request.field.run request.size request.material
    let (stock,prepNs,prepAlloc) ← timed (fun _ =>
      CAD.symmetricStock request.field.run request.size 1.5 paths)
    let stockResult ← benchRaster "sampled six-face stock" stock.field request.size request.material
    evidence := evidence.push (Json.mkObj [("case",toJson label),("typedInputNs",toJson inputNs),
      ("stockPrepNs",toJson prepNs),("stockPrepSmallAllocations",toJson prepAlloc),
      ("analytic",analyticResult),("stock",stockResult)])
  return Json.mkObj [("verified",toJson true),("cancellationChecked",toJson true),
    ("maximumChunkNewRays",toJson (64:Nat)),("cases",toJson evidence)]

end Progred.ProgressiveBench
