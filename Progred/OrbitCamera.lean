import Progred.CAD
import Progred.OrbitAngles

namespace Progred

/-- Pixel boundaries, normals and cutter paths do not depend on an orbit.
The camera has a world-space direction toward the viewer, and horizontal
and vertical basis vectors. The default is precisely the old view. -/
structure OrbitCamera where
  direction : CAD.Point
  right : CAD.Point
  up : CAD.Point
  deriving Inhabited

def OrbitCamera.home : OrbitCamera :=
  ⟨⟨0.577350269,0.577350269,0.577350269⟩,
    ⟨0.707106781,-0.707106781,0⟩,⟨-0.40824829,-0.40824829,0.81649658⟩⟩

def OrbitCamera.of (a : OrbitAngles) : OrbitCamera :=
  if a.defaultView then .home else
    let angle := fun (n : Int) =>
      (if n < 0 then -n.natAbs.toFloat else n.natAbs.toFloat) * (3.141592653589793/720)
    let yaw := angle a.yaw
    let pitch := angle a.pitch
    let sy := Float.sin yaw
    let cy := Float.cos yaw
    let sp := Float.sin pitch
    let cp := Float.cos pitch
    let rotate (v : CAD.Point) : CAD.Point :=
      ⟨cy*v.x-sy*v.y,sy*v.x+cy*v.y,v.z⟩
    let home := OrbitCamera.home
    ⟨rotate ((home.direction.scale cp).add (home.up.scale sp)),
      rotate home.right,
      rotate ((home.up.scale cp).add (home.direction.scale (-sp)))⟩

/-- An untouched camera uses the original constants, not trigonometry at
zero that could change exact legacy output. -/
theorem OrbitCamera.of_home : OrbitCamera.of .home = .home := rfl
end Progred
