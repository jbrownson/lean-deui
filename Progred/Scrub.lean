import Progred.Occ
import Deui.App
import Deui.Pixels

namespace Progred

/-- The drag so far. Keep the unrounded offset even when a step is too
small to change the displayed number. The first motion across the drag
threshold counts the full distance from the press. -/
structure ScrubMotion where
  previousX : Float
  bits : UInt64
  offset : Float := 0
  dragging : Bool := false
  places : Nat := 0
  /-- Once the value changes the drag owns one undo step, even when it
  returns to its starting value within a single batch. -/
  changed : Bool := false
  deriving DecidableEq, Inhabited

/-- A number gesture fixes its scale and starting value at the press.
The bits are an unsigned integer or the IEEE-754 encoding of a Float. -/
structure Scrub where
  path : Path
  originY : Float
  density : Deui.Density
  startBits : UInt64
  isFloat : Bool
  motion : ScrubMotion
  deriving DecidableEq, Inhabited

namespace Scrub

def beginAt (path : Path) (x y : Float) (d : Deui.Density) (bits : UInt64) (isFloat : Bool) : Scrub :=
  ⟨path, y, d, bits, isFloat, { previousX := x, bits }⟩

private def initialStep (s : Scrub) : Float :=
  if !s.isFloat then 1 else
  let magnitude := (Float.ofBits s.startBits).abs
  if magnitude == 0 then 0.1 else min 1 (Float.pow 10 (magnitude.log10.floor - 1))

/-- One decade at 24 logical pixels, two at 60, three at 114.
Coarser steps require progressively more vertical travel. -/
private def gain (y : Float) : Float :=
  let decades := (1 + y.abs / 48).log / Float.log 1.5
  Float.pow 10 (if y > 0 then -(min 16 decades) else min 16 decades)

private def precision (scale : Float) : Float :=
  let unit := Float.pow 10 scale.log10.floor
  let multiple := scale / unit
  (if multiple < 2 then 1 else if multiple < 5 then 2 else 5) * unit

private def rounded (value step : Float) : Float :=
  if step <= 0 || !value.isFinite then value else
  let snapped := (value / step).round * step
  let decimal := Float.pow 10 (max 0 (-step.log10.floor))
  if decimal.isFinite then (snapped * decimal).round / decimal else snapped

/-- Split off the whole steps before converting the remainder to Float.
In particular a one-unit drag still works above 2^53. -/
private def unsigned (start : UInt64) (offset step : Float) : UInt64 :=
  let size := max 1 step.round.toUInt64.toNat
  let steps := (((start.toNat % size).toFloat + offset) / size.toFloat).round
  let delta := Int.ofNat (steps.abs.toUInt64.toNat * size)
  let lower := Int.ofNat (start.toNat / size * size)
  let result := if steps < 0 then lower - delta else lower + delta
  (min result.toNat (UInt64.size - 1)).toUInt64

/-- Changing precision can move the nearest step to the wrong side of
the current number. Only move in the direction of the horizontal drag. -/
private def number (s : Scrub) (old : UInt64) (dx offset step : Float) : UInt64 :=
  if dx == 0 then old
  else if s.isFloat then
    let current := Float.ofBits old
    let n := rounded (Float.ofBits s.startBits + offset) step
    if n.isFinite && (if dx > 0 then n > current else n < current) then n.toBits else old
  else
    let n := unsigned s.startBits offset step
    if dx > 0 then max old n else min old n

def advance (s : Scrub) (m : ScrubMotion) (point : Deui.App.Motion) : ScrubMotion := Id.run do
  let density := (max 1 s.density.pixels).toFloat / (max 1 s.density.per).toFloat
  let dx := (point.x - m.previousX) / density
  let y := (point.y - s.originY) / density
  if !m.dragging && dx * dx + y * y < 9 then return m
  let g := gain y
  let scale := max (if s.isFloat then 0 else 1) (s.initialStep * g)
  let step := precision scale
  let places := if step >= 1 then 0 else min 16 (-step.log10).round.toUInt64.toNat
  if point.x = m.previousX then return { m with places, dragging := true }
  let offset := m.offset + dx * (scale / (max 1 g).cbrt) / 4
  let bits := s.number m.bits dx offset step
  return { previousX := point.x, bits, offset, dragging := true, places,
           changed := m.changed || bits != m.bits }

/-- Process every point in order. Only the resulting motion is published. -/
def travel (s : Scrub) (samples : List Deui.App.Motion) : ScrubMotion :=
  samples.foldl s.advance s.motion

end Scrub
end Progred
