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

mutual
/-- Every mark with where its room is: the left end of the room's
baseline, from the left end of this one's. It's what a selection's
outline is drawn round. -/
def Placed.rooms : Placed M → List (M × Point × Extent)
  | .shapes .. => []
  | .mark m room kid => (m, ⟨0, 0⟩, room) :: kid.rooms
  | .group kids => Placed.roomsAmong kids

def Placed.roomsAmong : List (Point × Placed M) → List (M × Point × Extent)
  | [] => []
  | (at_, kid) :: rest => kid.rooms.map (fun (m, origin, room) => (m, origin + at_, room)) ++ Placed.roomsAmong rest
end

/-- How far down a page is scrolled for something of it to show in a
window `height` tall: `scroll` where it shows already, else the least
move that shows it. `top` and `bottom` are its, down from the page's top,
as `scroll` is the window's top. -/
def revealed (scroll : Offset) (height : Pixels) (top bottom : Offset) : Offset :=
  if top.count < scroll.count then top
  else if scroll.count + height.count < bottom.count then bottom - height
  else scroll

/-- What shows already isn't scrolled. -/
theorem revealed_same (scroll : Offset) (height : Pixels) (top bottom : Offset)
    (above : scroll.count ≤ top.count) (below : bottom.count ≤ scroll.count + height.count) :
    revealed scroll height top bottom = scroll := by
  unfold revealed
  split
  · omega
  · split
    · omega
    · rfl

/-- What fits the window shows once revealed: all of it is between the
window's top and its bottom. -/
theorem revealed_shows (scroll : Offset) (height : Pixels) (top bottom : Offset)
    (fits : bottom.count - top.count ≤ height.count) :
    (revealed scroll height top bottom).count ≤ top.count ∧
      bottom.count ≤ (revealed scroll height top bottom).count + height.count := by
  unfold revealed
  split
  · omega
  · split
    · simp; omega
    · omega

/-! ## Laws: the pointer finds what's outlined -/

theorem Point.sub_zero (p : Point) : p - ⟨0, 0⟩ = p := by
  cases p
  show Point.mk _ _ = _
  congr 1 <;> apply Offset.ext <;> simp

theorem Point.sub_sub (p a b : Point) : p - a - b = p - (b + a) := by
  cases p; cases a; cases b
  show Point.mk (_ - _ - _) (_ - _ - _) = Point.mk (_ - (_ + _)) (_ - (_ + _))
  congr 1 <;> apply Offset.ext <;> simp <;> omega

mutual
/-- The marks at a point are the marks whose rooms hold it: a press
inside something's outline finds it, and finds nothing whose outline it
isn't inside. -/
theorem Placed.marksAt_rooms (m : M) (p : Point) : ∀ placed : Placed M,
    m ∈ placed.marksAt p ↔ ∃ origin room, (m, origin, room) ∈ placed.rooms ∧ room.holds (p - origin) = true
  | .shapes _ _ => by simp [Placed.marksAt, Placed.rooms]
  | .mark k room kid => by
    have ih := Placed.marksAt_rooms m p kid
    simp only [Placed.marksAt, Placed.rooms, List.mem_cons, Prod.mk.injEq]
    constructor
    · intro h
      by_cases hroom : room.holds p = true
      · simp only [hroom, ↓reduceIte] at h
        rcases List.mem_append.mp h with h | h
        · obtain ⟨origin, r, hin, hholds⟩ := ih.mp h
          exact ⟨origin, r, .inr hin, hholds⟩
        · have hm : m = k := by simpa using h
          exact ⟨⟨0, 0⟩, room, .inl ⟨hm, rfl, rfl⟩, by rw [Point.sub_zero]; exact hroom⟩
      · simp only [hroom] at h
        obtain ⟨origin, r, hin, hholds⟩ := ih.mp h
        exact ⟨origin, r, .inr hin, hholds⟩
    · rintro ⟨origin, r, hin | hin, hholds⟩
      · obtain ⟨hm, ho, hr⟩ := hin
        subst hm ho hr
        rw [Point.sub_zero] at hholds
        simp [hholds]
      · have := ih.mpr ⟨origin, r, hin, hholds⟩
        split
        · exact List.mem_append.mpr (.inl this)
        · exact this
  | .group kids => by simpa [Placed.marksAt, Placed.rooms] using Placed.marksAmong_rooms m p kids

theorem Placed.marksAmong_rooms (m : M) (p : Point) : ∀ kids : List (Point × Placed M),
    m ∈ Placed.marksAmong p kids ↔
      ∃ origin room, (m, origin, room) ∈ Placed.roomsAmong kids ∧ room.holds (p - origin) = true
  | [] => by simp [Placed.marksAmong, Placed.roomsAmong]
  | (at_, kid) :: rest => by
    have ih := Placed.marksAmong_rooms m p rest
    have ihk := Placed.marksAt_rooms m (p - at_) kid
    simp only [Placed.marksAmong, Placed.roomsAmong, List.mem_append, List.mem_map, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro (h | h)
      · obtain ⟨origin, r, hin, hholds⟩ := ih.mp h
        exact ⟨origin, r, .inr hin, hholds⟩
      · obtain ⟨origin, r, hin, hholds⟩ := ihk.mp h
        exact ⟨origin + at_, r, .inl ⟨m, origin, r, hin, rfl, rfl, rfl⟩, by rw [← Point.sub_sub]; exact hholds⟩
    · rintro ⟨origin, r, hin | hin, hholds⟩
      · obtain ⟨m', o', r', hin, hm, ho, hr⟩ := hin
        subst hm ho hr
        exact .inr (ihk.mpr ⟨o', r', hin, by rw [Point.sub_sub]; exact hholds⟩)
      · exact .inl (ih.mpr ⟨origin, r, hin, hholds⟩)
end

end Deui.Boxes
