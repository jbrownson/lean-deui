import Init

/-! View angles are transient query data, never authored geometry. Angles
use quarter-degree integer ticks: deterministic input, bounded pole-free
pitch and a wrapped yaw. The basis derived from these angles belongs to the drawing domain, not
the generic graph editor. -/
namespace Progred

structure OrbitAngles where
  yaw : Int := 0
  pitch : Int := 0
  deriving DecidableEq, Inhabited, Repr

def OrbitAngles.home : OrbitAngles := {}

def OrbitAngles.defaultView (a : OrbitAngles) : Bool :=
  a == .home

def OrbitAngles.dragged (a : OrbitAngles) (dx dy : Float) : OrbitAngles :=
  if dx.isNaN || dx.isInf || dy.isNaN || dy.isInf then a else
    let ticks := fun d => (max (-7200) (min 7200 (d*2))).toInt64.toInt
    ⟨(a.yaw + ticks dx + 720) % 1440 - 720,
      max (-460) (min 200 (a.pitch + ticks dy))⟩

end Progred
