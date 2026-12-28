import Progred.OrbitSurface
import Progred.StockRender

/-! A model-space proxy for the sampled stock actually shown at the
selected completed prefix. It is not a new stock model. Reuse exact
lattice values only when the packed bilinear support is unchanged. -/
namespace Progred.StockOrbitSurface
open Progred CAD StockRender OrbitSurface

def Key.ofStock (s : PackedStock) : OrbitSurface.Key :=
  ⟨.sampledStock s.n ((List.range s.heights.size).toArray.map
    (fun i => s.heights[i]!.toBits)),s.size.toBits,refinedWidth⟩

def valid (s : PackedStock) : Bool :=
  OrbitSurface.validSize s.size && s.n > 0 && s.n ≤ 128 &&
    s.heights.size == s.n*s.n

def index (w x y z : Nat) : Nat := x+w*(y+w*z)

private def coords (size : Float) (w : Nat) : FloatArray :=
  (List.range w).foldl (fun a k => a.push (OrbitSurface.coord size w k)) FloatArray.empty

/-- One mask for paired planar interpolation reads, used in the three
orientations of the symmetric sampled field. A changed packed word at
any support is conservatively dirty. No geometry approximations enter
this equality check. -/
def changedPairs (stock : PackedStock) (old : Array UInt64)
    (w : Nat) (coordinates : FloatArray) : ByteArray := Id.run do
  let mut mask := ByteArray.empty
  for y in [:w] do
    for x in [:w] do
      let dirty := (stock.pairIndices coordinates[x]! coordinates[y]!).any fun i =>
        old[i]? != some ((stock.readIndex i).toBits)
      mask := mask.push (if dirty then 1 else 0)
  return mask

/-- For a sparse change visit the union of three lines per dirty pair.
For a distant jump choose dense traversal to avoid redundant line
visits. Neither algorithm skips work by comparing approximate values. -/
def refresh (stock : PackedStock) (key : OrbitSurface.Key) (old : Lattice)
    (live : IO Bool) : IO (Option Lattice) := do
  if !(← live) then return none
  let .sampledStock n oldWords := old.owner.source | return none
  if old.owner.sizeBits != key.sizeBits || n != stock.n ||
      oldWords.size != stock.heights.size || old.values.size != old.width^3 ||
      old.width < 2 || old.width > 65 then return none
  let w := old.width
  let coordinates := coords stock.size w
  let dirty := changedPairs stock oldWords w coordinates
  let mut pairs := #[]
  for y in [:w] do
    for x in [:w] do
      if dirty[y*w+x]! != 0 then pairs := pairs.push (x,y)
  if pairs.isEmpty then return some ⟨key,w,old.values,w^3⟩
  let mut values := old.values
  let mut count := 0
  if pairs.size*3*w ≤ w^3/4 then
    let mut seen := ByteArray.mk (Array.replicate (w^3) 0)
    for (a,b) in pairs do
      if !(← live) then return none
      for c in [:w] do
        for (x,y,z) in [(a,b,c),(c,a,b),(b,c,a)] do
          let i := index w x y z
          if seen[i]! == 0 then
            seen := seen.set! i 1
            values := values.set! i (stock.field coordinates[x]! coordinates[y]! coordinates[z]!)
            count := count+1
  else
    for z in [:w] do
      if !(← live) then return none
      for y in [:w] do
        for x in [:w] do
          if dirty[z*w+y]! != 0 || dirty[x*w+z]! != 0 || dirty[y*w+x]! != 0 then
            values := values.set! (index w x y z)
              (stock.field coordinates[x]! coordinates[y]! coordinates[z]!)
            count := count+1
  if !(← live) then return none
  return some ⟨key,w,values,w^3-count⟩

/-- Model-space stock proxies begin at the denser sampled grid scale
when a cut is first orbited, not on every time query. The cap can leave
a coarse valid mesh. When another time is orbited, transfer precisely the
unchanged lattice samples from the previous selected cut. -/
def ask (memo : OrbitSurface.Memo) (stock : PackedStock)
    (live : IO Bool) : IO (Option (Option OrbitSurface.Surface × OrbitSurface.Memo)) := do
  if !(← live) then return none
  if !valid stock then return some (none,memo)
  let key := Key.ofStock stock
  memo.askWith key live fun entries => do
    if let some old := entries.findSome? (fun e => do
      let .sampledStock n _ := e.key.source | none
      guard (n == stock.n && e.key.sizeBits == key.sizeBits)
      return (← e.surface).lattice) then
      if let some updated ← refresh stock key old live then
        if let some proxy ← OrbitSurface.mesh updated live then return some proxy
    -- If dense extraction exceeds the vertex/triangle cap, use the
    -- ordinary smaller model-space grid, never image interpolation.
    let some lattice ← OrbitSurface.samplePrepared key stock.field stock.size refinedWidth live
      | return none
    if let some proxy ← OrbitSurface.mesh lattice live then return some proxy
    if !(← live) then return none
    let some coarse ← OrbitSurface.samplePrepared key stock.field stock.size latticeWidth live
      | return none
    OrbitSurface.mesh coarse live

end Progred.StockOrbitSurface
