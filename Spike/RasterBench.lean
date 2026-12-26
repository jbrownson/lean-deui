import Deui.Raster

open Deui

def makeBytes (n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  for i in [:n] do b := b.push ((i*17+i/256)%256).toUInt8
  return b

@[noinline] def oldRoundTrip (b : ByteArray) : Nat :=
  let bytes := b.toList
  if bytes.length == 512*512*4 then bytes.toByteArray.size else 0

@[noinline] def compactRoundTrip (b : ByteArray) : Nat :=
  match RasterSource.makeBytes? 512 512 b with
  | some r => r.toRaster.rgba.size
  | none => 0

@[noinline] def oldEqual (a b : List UInt8) : Bool := decide (a = b)

@[noinline] def compactEqual (a b : RasterSource) : Bool := decide (a = b)

def timed (name : String) (repetitions : Nat) (action : Nat → Nat) : IO Unit := do
  let start ← IO.monoNanosNow
  let mut sum := 0
  for i in [:repetitions] do sum := sum + action i
  let elapsed ← IO.monoNanosNow
  IO.println s!"{name}: {(elapsed-start).toFloat/repetitions.toFloat/1000000} ms/op ({repetitions} ops, checksum {sum})"

def main : IO Unit := do
  let a := makeBytes (512*512*4)
  let b := makeBytes (512*512*4)
  let c := b.set! (b.size-1) ((b[b.size-1]!+1))
  let aList := a.toList
  let bList := b.toList
  let cList := c.toList
  let some ar := RasterSource.makeBytes? 512 512 a | throw (IO.userError "invalid")
  let some br := RasterSource.makeBytes? 512 512 b | throw (IO.userError "invalid")
  let some cr := RasterSource.makeBytes? 512 512 c | throw (IO.userError "invalid")
  if !(oldEqual aList bList && !oldEqual aList cList && compactEqual ar br && !compactEqual ar cr) then
    throw (IO.userError "Exact equality comparison failed")
  timed "old list round trip" 8 (fun i => oldRoundTrip (if i%2 == 0 then a else c))
  timed "compact metadata route" 100000 (fun i => compactRoundTrip (if i%2 == 0 then a else c))
  timed "old list equality" 8 (fun i => if oldEqual aList (if i%2 == 0 then bList else cList) then 1 else 0)
  timed "compact exact equality" 100 (fun i => if compactEqual ar (if i%2 == 0 then br else cr) then 1 else 0)
