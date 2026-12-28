import Progred.StockRender
import Progred.ProgressiveRaster

/-! Discrete completed-segment time on the existing sampled stock lattice.
No continuity or machining safety is inferred from this preview. Each row
is disconnected, including one-point rows, and time zero is uncut stock.
The reference is the original prepared sweep, with exactly the same Float
operations. This module retains only strict height decreases; equal Float
values retain the earlier bits as in min. All caches are immutable data. -/
namespace Progred.StockTimeline
open CAD StockRender

structure Event where
  time : Nat
  height : Float
  deriving Inhabited

structure Delta extends Event where
  cell : Nat

structure RowSummary where
  key : Array UInt64
  count : Nat
  deltas : Array Delta

structure Index where
  base : Array (Option Float)
  rows : Array RowSummary
  histories : Array (Array Event)
  count : Nat
  events : Nat
  retainedRows : Nat

/-- An ordered exact key, not a hash or point equality on Float. -/
def rowKey (row : CAD.Row) : Array UInt64 :=
  row.foldl (fun r p => r.push p.x.toBits |>.push p.y.toBits |>.push p.z.toBits) #[]

def minRecords (h : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x < h then x :: minRecords x xs else minRecords h xs

theorem fold_records (h : Nat) (xs : List Nat) :
    (minRecords h xs).foldl min h = xs.foldl min h := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    by_cases less : x < h
    · simp [minRecords, less, Nat.min_eq_right (Nat.le_of_lt less), ih]
    · have le : h ≤ x := Nat.le_of_not_gt less
      simp [minRecords, less, Nat.min_eq_left le, ih]

/-- Uncompressed time slots make the discrete-prefix invariant explicit:
a non-record event has no effect at any later completed segment. The
production history stores the same events with their original indices. -/
def recordSlots (h : Nat) : List Nat → List (Option Nat)
  | [] => []
  | x :: xs => if x < h then some x :: recordSlots x xs else none :: recordSlots h xs

theorem prefix_records (h : Nat) (xs : List Nat) (completed : Nat) :
    (((recordSlots h xs).take completed).filterMap id).foldl min h =
      (xs.take completed).foldl min h := by
  induction xs generalizing h completed with
  | nil => simp [recordSlots]
  | cons x xs ih =>
    cases completed with
    | zero => simp
    | succ n =>
      by_cases lt : x < h
      · simp [recordSlots,lt,Nat.min_eq_right (Nat.le_of_lt lt),ih]
      · have le : h ≤ x := Nat.le_of_not_gt lt
        simp [recordSlots,lt,Nat.min_eq_left le,ih]

theorem fold_min_seed (a b : Nat) (xs : List Nat) :
    xs.foldl min (min a b) = min a (xs.foldl min b) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [Nat.min_assoc, ih]

/-- A row compiled independently against the uncut base can be reused
after any other cuts. This is an ordered-height law, not an IEEE Float or
physical-cut theorem; native bit parity is tested separately. -/
theorem local_records_reused (a b : Nat) (h : a ≤ b) (xs : List Nat) :
    (minRecords b xs).foldl min a = xs.foldl min a := by
  have hab : min a b = a := Nat.min_eq_left h
  calc
    (minRecords b xs).foldl min a = (minRecords b xs).foldl min (min a b) := by rw [hab]
    _ = min a ((minRecords b xs).foldl min b) := fold_min_seed a b _
    _ = min a (xs.foldl min b) := by rw [fold_records]
    _ = xs.foldl min (min a b) := (fold_min_seed a b _).symm
    _ = xs.foldl min a := by rw [hab]

/-- Independently summarize a row against the uncut base. The bounded work
counter rejects unreasonably large rectangles before enumerating them. -/
def summarize (base : Array (Option Float)) (size radius : Float)
    (n : Nat) (row : CAD.Row) (budget : Nat) (eventLimit : Nat) :
    Option (RowSummary × Nat) := Id.run do
  let segments := CAD.rowSegments row
  let step := size/n.toFloat
  let coords := (List.range n).toArray.map fun i => -size/2+(i.toFloat+0.5)*step
  let index := fun x : Float => (max 0 (min (n-1).toFloat ((x+size/2)/step))).toUInt64.toNat
  let mut heights := base
  let mut ds := #[]
  let mut work := 0
  let mut t := 0
  for segment in segments do
    t := t+1
    let sweep := SweepKernel.prepare (CAD.BallSweep.fromTips segment radius)
    let a := segment.start
    let b := segment.stop
    let imin := index (min a.x b.x-radius-step)
    let imax := index (max a.x b.x+radius+step)
    let jmin := index (min a.y b.y-radius-step)
    let jmax := index (max a.y b.y+radius+step)
    work := work+(imax+1-imin)*(jmax+1-jmin)
    if work > budget then return none
    for j in [jmin:jmax+1] do
      for i in [imin:imax+1] do
        let k := j*n+i
        if let some (some h) := heights[k]? then
          if let some bottom := sweep.lower coords[i]! coords[j]! then
            -- Supported finite domain: a malformed/extreme row gets the
            -- reference fallback rather than assuming NaN monotonicity.
            if !CAD.finite bottom then return none
            if bottom < h then
              if ds.size ≥ eventLimit then return none
              ds := ds.push ⟨⟨t,bottom⟩,k⟩
              heights := heights.set! k (some bottom)
  return some (⟨rowKey row,t,ds⟩,work)

/-- Only the exact uncut base/radius/lattice owner may pass prior summaries.
Order and offsets of rows are recomputed. Memory and sweep work are capped;
failure uses the original direct prefix implementation. -/
def compileWith {m : Type → Type} [Monad m]
    (summarizer : CAD.Row → Nat → Nat → m (Option (RowSummary × Nat)))
    (base : Array (Option Float)) (size radius : Float) (rows : List CAD.Row)
    (n : Nat) (prior : Array RowSummary := #[]) : m (Option Index) := do
  if !CAD.stockGridValid size radius n || base.size != n*n ||
      !(base.all fun x => x.all CAD.finite) || rows.length > 512 then return none
  -- Bound key retention and comparison even for repetitive large rows.
  let pointCount := rows.foldl (fun k row => k+row.length) 0
  if pointCount > 16000 then return none
  let mut summaries := #[]
  let mut count := 0
  let mut work := 0
  let mut events := 0
  let mut reused := 0
  let mut h := base
  let mut hs := Array.replicate (n*n) (#[] : Array Event)
  for row in rows do
    let key := rowKey row
    let mut summary : RowSummary := ⟨#[],0,#[]⟩
    if let some s := prior.find? (fun s => s.key == key) then
      summary := s
      reused := reused+1
    else
      let some (s,w) ← summarizer row (2000000-work) (100000-events) | return none
      work := work+w
      summary := s
    events := events + summary.deltas.size
    if events > 100000 then return none
    for delta in summary.deltas do
      if let some (some old) := h[delta.cell]? then
        if delta.height < old then
          h := h.set! delta.cell (some delta.height)
          hs := hs.modify delta.cell (·.push ⟨count+delta.time,delta.height⟩)
    count := count+summary.count
    summaries := summaries.push summary
  return some ⟨base,summaries,hs,count,events,reused⟩

def compile (base : Array (Option Float)) (size radius : Float) (rows : List CAD.Row)
    (n : Nat) (prior : Array RowSummary := #[]) : Option Index :=
  Id.run (compileWith (m := Id) (summarize base size radius n) base size radius rows n prior)

/-- Use the same Lean row summary in the worker. A cancellation boundary
between independent rows avoids retaining obsolete construction work
without maintaining a second numerical sweep implementation. -/
def compileCancellable (base : Array (Option Float)) (size radius : Float) (rows : List CAD.Row)
    (n : Nat) (prior : Array RowSummary := #[]) (live : IO Bool := pure true) : IO (Option Index) :=
  compileWith (fun row budget cap => do
    if !(← live) then return none
    return summarize base size radius n row budget cap) base size radius rows n prior

def lookup (events : Array Event) (base : Option Float) (completed : Nat) : Option Float := Id.run do
  let mut lo := 0
  let mut hi := events.size
  while lo < hi do
    let mid := lo+(hi-lo)/2
    if events[mid]!.time ≤ completed then lo := mid+1 else hi := mid
  return if lo == 0 then base else some events[lo-1]!.height

def Index.prefix (i : Index) (completed : Nat) : Array (Option Float) :=
  i.base.mapIdx fun k base => lookup i.histories[k]! base completed

def direct (base : Array (Option Float)) (size radius : Float) (rows : List CAD.Row)
    (n completed : Nat) : Array (Option Float) :=
  stampPreparedSegments base size radius ((CAD.pathSegments rows).take completed) n

/-- The native raster accelerator consumes exactly the packed grid and a
row interval; no native state, caches, model or authored path. -/
@[extern "progred_stock_tile"]
private opaque tileNative (heights : @& FloatArray) (size : Float) (n res first last : UInt32)
    (r g b : Float) : IO ByteArray

def tile (s : PackedStock) (resolution first last : Nat) (material : String) :
    IO (Option ByteArray) := do
  if (← IO.getEnv "PROGRED_DISABLE_STOCK_TILE") == some "1" then return none
  if s.n != 64 || resolution == 0 || resolution > 512 || first ≥ last || last > resolution then return none
  let color := CAD.materialColor material
  try
    let b ← tileNative s.heights s.size s.n.toUInt32 resolution.toUInt32 first.toUInt32 last.toUInt32 color.x color.y color.z
    return if b.size == (last-first)*resolution*4 then some b else none
  catch _ => return none

/-- Same row-major final lattice as the Lean progressive kernel. Old
samples occupy zero-filled placeholders, never re-evaluated. The visited
mask, rather than a sentinel color, establishes which samples are exact. -/
@[extern "progred_stock_camera_lattice_tile"]
private opaque latticeTileNative (heights : @& FloatArray) (size : Float)
    (n res stride first last : UInt32) (r g b : Float)
    (dx dy dz rx ry rz ux uy uz : Float) : IO ByteArray

private def latticeTile (stock : PackedStock) (res stride first last : Nat)
    (material : String) (camera : OrbitCamera) : IO (Option ByteArray) := do
  if (← IO.getEnv "PROGRED_DISABLE_STOCK_TILE") == some "1" then return none
  let color := CAD.materialColor material
  try
    let b ← latticeTileNative stock.heights stock.size stock.n.toUInt32 res.toUInt32
      stride.toUInt32 first.toUInt32 last.toUInt32 color.x color.y color.z
      camera.direction.x camera.direction.y camera.direction.z
      camera.right.x camera.right.y camera.right.z camera.up.x camera.up.y camera.up.z
    let width := (res+stride-1-(2%stride))/stride
    return if b.size == (last-first)*width*4 then some b else none
  catch _ => return none

/-- Render every final-lattice sample exactly once; native tiles and fallback
share the same coordinate/order policy. A disabled or failed native tile
computes only as-yet-unknown rays by the pure reference. -/
def progressive (stock : PackedStock) (material : String) (resolution : Nat)
    (live : IO Bool := pure true)
    (publish : Nat → Nat → ByteArray → IO Unit := fun _ _ _ => pure ())
    (camera : OrbitCamera := .home) :
    IO (Option ByteArray) := do
  let some initial := ProgressiveRaster.start 0 stock.field stock.size material resolution camera
    | if !(CAD.finite stock.size) || !(stock.size > 0) || resolution == 0 || resolution > 512 then return some ByteArray.empty
      else
        let k := ProgressiveRaster.Kernel.of stock.field stock.size material resolution camera
        let mut pixels := #[]
        for j in [:resolution] do
          if !(← live) then return none
          for i in [:resolution] do pixels := pixels.push (k.sample i j)
        return some (StockRender.rgba pixels)
  let mut state := initial
  let mut nativeAvailable := !System.Platform.isEmscripten
  for _ in [:5] do
    let width := state.width
    let offset := 2%state.stride
    for row in [:((width+7)/8)] do
      if !(← live) then return none
      let first := row*8
      let last := min width (first+8)
      let tile ← if nativeAvailable then latticeTile stock resolution state.stride first last material camera else pure none
      if tile.isNone then nativeAvailable := false
      for j in [first:last] do
        if !(← live) then return none
        for i in [:width] do
          let x := offset+i*state.stride
          let y := offset+j*state.stride
          let k := y*resolution+x
          if state.visited[k]! != 0 then continue
          let color := match tile with
            | some bytes =>
              let a := ((j-first)*width+i)*4
              some (bytes[a]!.toNat*65536+bytes[a+1]!.toNat*256+bytes[a+2]!.toNat)
            | none => state.kernel.sample x y
          state := {state with
            pixels := state.pixels.set! k color
            visited := state.visited.set! k 1
            rays := state.rays+1}
    state := {state with cursor := width*width}
    if !(← live) then return none
    let some frame := ProgressiveRaster.frame state | return none
    if frame.complete then return some frame.rgba
    publish frame.samples (resolution*resolution) frame.rgba
    let some next := state.next | return none
    state := next
  return none

end Progred.StockTimeline
