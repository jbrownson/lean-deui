import Deui.Box
import Deui.Scene

/-!
What's placed, on the screen: its shapes as a scene, and what the pointer
is over.
-/

namespace Deui.Boxes

variable {M : Type}

/-- Whether a point is in a room, measured from the left end of the
room's baseline. -/
def Extent.holds (e : Extent) (p : Point) : Bool :=
  0 ≤ p.x.count && p.x.count < e.width.count && -e.ascent.count ≤ p.y.count && p.y.count < e.descent.count

mutual
/-- What's placed, as the screen's scene: a group for each group and each
leaf, at its place in the group it's in. A mark draws nothing of its
own. -/
def Placed.scene : Placed M → Scene
  | .shapes _ drawn => .group 0 0 (drawn.map .shape)
  | .mark _ _ kid => kid.scene
  | .group kids => .group 0 0 (Placed.scenes kids)

def Placed.scenes : List (Point × Placed M) → List Scene
  | [] => []
  | (at_, kid) :: rest => kid.scene.translate at_.x.count.toInt32 at_.y.count.toInt32 :: Placed.scenes rest
end

mutual
/-- The marks whose room a point is in, the innermost first. Of things
side by side or one over another, what's placed later comes first, being
drawn on top. -/
def Placed.marksAt (p : Point) : Placed M → List M
  | .shapes .. => []
  | .mark m room kid => if room.holds p then kid.marksAt p ++ [m] else kid.marksAt p
  | .group kids => Placed.marksAmong p kids

def Placed.marksAmong (p : Point) : List (Point × Placed M) → List M
  | [] => []
  | (at_, kid) :: rest => Placed.marksAmong p rest ++ kid.marksAt (p - at_)
end

end Deui.Boxes
