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
  | .shapes _ drawn => .group ⟨0, 0⟩ (drawn.map .shape)
  | .mark _ _ kid => kid.scene
  | .group _ kids => .group ⟨0, 0⟩ (Placed.scenes kids)

def Placed.scenes : List (Point × Placed M) → List Scene
  | [] => []
  | (at_, kid) :: rest => kid.scene.translate at_ :: Placed.scenes rest
end

mutual
/-- The marks whose room a point is in, the innermost first. Of things
side by side or one over another, what's placed later comes first, being
drawn on top. -/
def Placed.marksAt (p : Point) : Placed M → List M
  | .shapes .. => []
  | .mark m room kid => if room.holds p then kid.marksAt p ++ [m] else kid.marksAt p
  | .group _ kids => Placed.marksAmong p kids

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
  | .group _ kids => Placed.roomsAmong kids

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
  | .group _ kids => by simpa [Placed.marksAt, Placed.rooms] using Placed.marksAmong_rooms m p kids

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

namespace Deui.Boxes

variable {M : Type}

/-! ## What's found without looking everywhere

A group says how many marks are in it and the room they reach over
(`Placed.measure`), so the mark at a position, the marks at a point and
what shows between two heights are found by going only into the groups
they're in. What `Box.place` gives has every measure true
(`Box.place_sound`), and for such these find what looking everywhere
finds. -/

mutual
/-- Whether every group's measure is what the things in it come to. -/
def Placed.sound : Placed M → Bool
  | .shapes .. => true
  | .mark _ _ kid => kid.sound
  | .group measure kids => decide (measure = Placed.measureAmong kids) && Placed.soundAmong kids

def Placed.soundAmong : List (Point × Placed M) → Bool
  | [] => true
  | (_, kid) :: rest => kid.sound && Placed.soundAmong rest
end

theorem Placed.grouped_sound (kids : List (Point × Placed M)) (h : Placed.soundAmong kids = true) :
    (Placed.grouped kids).sound = true := by
  simp [Placed.grouped, Placed.sound, h]

mutual
/-- The mark at a position among something's marks, as `Placed.rooms`
has them, with its room: found by the groups' counts. -/
def Placed.roomAt (n : Nat) : Placed M → Option (M × Point × Extent)
  | .shapes .. => none
  | .mark m room kid => if n = 0 then some (m, ⟨0, 0⟩, room) else kid.roomAt (n - 1)
  | .group _ kids => Placed.roomAmong n kids

def Placed.roomAmong (n : Nat) : List (Point × Placed M) → Option (M × Point × Extent)
  | [] => none
  | (at_, kid) :: rest =>
    if n < kid.measure.marks then (kid.roomAt n).map fun (m, origin, room) => (m, origin + at_, room)
    else Placed.roomAmong (n - kid.measure.marks) rest
end

mutual
/-- The marks whose room a point is in, each with its room, the
innermost first, as `Placed.marksAt` has them: a group whose reach the
point isn't in isn't looked in. -/
def Placed.roomsAt (p : Point) : Placed M → List (M × Point × Extent)
  | .shapes .. => []
  | .mark m room kid => if room.holds p then kid.roomsAt p ++ [(m, ⟨0, 0⟩, room)] else kid.roomsAt p
  | .group _ kids => Placed.roomsAtAmong p kids

def Placed.roomsAtAmong (p : Point) : List (Point × Placed M) → List (M × Point × Extent)
  | [] => []
  | (at_, kid) :: rest =>
    Placed.roomsAtAmong p rest ++
      if kid.measure.reach.any (·.holds (p - at_)) then
        (kid.roomsAt (p - at_)).map fun (m, origin, room) => (m, origin + at_, room)
      else []
end

mutual
/-- What of something placed shows between two heights, measured as it
is: each group without the things whose reach is all above or all below.
What's left is where it was. -/
def Placed.cut (top bottom : Offset) : Placed M → Placed M
  | .shapes room drawn => .shapes room drawn
  | .mark m room kid => .mark m room (kid.cut top bottom)
  | .group _ kids => .grouped (Placed.cutAmong top bottom kids)

def Placed.cutAmong (top bottom : Offset) : List (Point × Placed M) → List (Point × Placed M)
  | [] => []
  | (at_, kid) :: rest =>
    if kid.measure.reach.any (·.shows (top - at_.y) (bottom - at_.y)) then
      (at_, kid.cut (top - at_.y) (bottom - at_.y)) :: Placed.cutAmong top bottom rest
    else Placed.cutAmong top bottom rest
end

/-! ### Laws -/

/-- One reach all within another. -/
structure Reach.Within (a b : Reach) : Prop where
  left : b.left.count ≤ a.left.count
  right : a.right.count ≤ b.right.count
  top : b.top.count ≤ a.top.count
  bottom : a.bottom.count ≤ b.bottom.count

theorem Reach.Within.refl (a : Reach) : a.Within a := ⟨Int.le_refl _, Int.le_refl _, Int.le_refl _, Int.le_refl _⟩

theorem Reach.Within.trans {a b c : Reach} (h : a.Within b) (g : b.Within c) : a.Within c :=
  ⟨Int.le_trans g.left h.left, Int.le_trans h.right g.right, Int.le_trans g.top h.top, Int.le_trans h.bottom g.bottom⟩

theorem Reach.within_join_left (a b : Reach) : a.Within (a.join b) := by
  constructor <;> simp only [Reach.join] <;> split <;> omega

theorem Reach.within_join_right (a b : Reach) : b.Within (a.join b) := by
  constructor <;> simp only [Reach.join] <;> split <;> omega

theorem Reach.Within.from_ {a b : Reach} (h : a.Within b) (at_ : Point) : (a.from_ at_).Within (b.from_ at_) := by
  constructor <;> simp only [Reach.from_, Offset.count_add] <;> have := h.left <;> have := h.right <;>
    have := h.top <;> have := h.bottom <;> omega

theorem Reach.Within.holds {a b : Reach} (h : a.Within b) (p : Point) (ha : a.holds p = true) : b.holds p = true := by
  simp only [Reach.holds, Bool.and_eq_true, decide_eq_true_eq] at ha ⊢
  have := h.left; have := h.right; have := h.top; have := h.bottom
  omega

theorem Reach.Within.shows {a b : Reach} (h : a.Within b) (top bottom : Offset) (ha : a.shows top bottom = true) :
    b.shows top bottom = true := by
  simp only [Reach.shows, Bool.and_eq_true, decide_eq_true_eq] at ha ⊢
  have := h.top; have := h.bottom
  omega

theorem Reach.of_from (origin at_ : Point) (room : Extent) :
    Reach.of (origin + at_) room = (Reach.of origin room).from_ at_ := by
  simp only [Reach.of, Reach.from_, Reach.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Offset.ext <;> simp <;> omega

theorem Point.sub_x (p a : Point) : (p - a).x = p.x - a.x := rfl
theorem Point.sub_y (p a : Point) : (p - a).y = p.y - a.y := rfl

/-- A point is in a room, measured from the room, when it's in what the
room reaches over. -/
theorem Reach.holds_of (origin p : Point) (room : Extent) :
    (Reach.of origin room).holds p = room.holds (p - origin) := by
  rw [Bool.eq_iff_iff]
  simp only [Reach.holds, Extent.holds, Bool.and_eq_true, decide_eq_true_iff]
  simp only [Reach.of, Point.sub_x, Point.sub_y, Offset.count_add, Offset.count_sub]
  omega

theorem Reach.holds_from (r : Reach) (at_ p : Point) : (r.from_ at_).holds p = r.holds (p - at_) := by
  rw [Bool.eq_iff_iff]
  simp only [Reach.holds, Bool.and_eq_true, decide_eq_true_iff]
  simp only [Reach.from_, Point.sub_x, Point.sub_y, Offset.count_add, Offset.count_sub]
  omega

theorem Reach.shows_from (r : Reach) (at_ : Point) (top bottom : Offset) :
    (r.from_ at_).shows top bottom = r.shows (top - at_.y) (bottom - at_.y) := by
  rw [Bool.eq_iff_iff]
  simp only [Reach.shows, Bool.and_eq_true, decide_eq_true_iff]
  simp only [Reach.from_, Offset.count_add, Offset.count_sub]
  omega

/-- A measure's reach is over a reach. -/
def Measure.Over (m : Measure) (r : Reach) : Prop := ∃ x, m.reach = some x ∧ r.Within x

theorem Measure.over_join_left {a : Measure} {r : Reach} (b : Measure) (h : a.Over r) : (a.join b).Over r := by
  obtain ⟨x, hx, hr⟩ := h
  simp only [Measure.Over, Measure.join, hx]
  cases b.reach with
  | none => exact ⟨x, rfl, hr⟩
  | some y => exact ⟨x.join y, rfl, hr.trans (Reach.within_join_left x y)⟩

theorem Measure.over_join_right (a : Measure) {b : Measure} {r : Reach} (h : b.Over r) : (a.join b).Over r := by
  obtain ⟨y, hy, hr⟩ := h
  simp only [Measure.Over, Measure.join, hy]
  cases a.reach with
  | none => exact ⟨y, rfl, hr⟩
  | some x => exact ⟨x.join y, rfl, hr.trans (Reach.within_join_right x y)⟩

theorem Measure.over_from {m : Measure} {r : Reach} (h : m.Over r) (at_ : Point) : (m.from_ at_).Over (r.from_ at_) := by
  obtain ⟨x, hx, hr⟩ := h
  exact ⟨x.from_ at_, by simp [Measure.from_, hx], hr.from_ at_⟩

theorem Placed.sound_group {measure : Measure} {kids : List (Point × Placed M)}
    (h : (Placed.group measure kids).sound = true) : measure = Placed.measureAmong kids ∧ Placed.soundAmong kids = true := by
  simpa [Placed.sound] using h

theorem Placed.sound_cons {at_ : Point} {kid : Placed M} {rest : List (Point × Placed M)}
    (h : Placed.soundAmong ((at_, kid) :: rest) = true) : kid.sound = true ∧ Placed.soundAmong rest = true := by
  simpa [Placed.soundAmong] using h

mutual
/-- A group's count is how many marks are in it. -/
theorem Placed.marks_rooms : ∀ p : Placed M, p.sound = true → p.measure.marks = p.rooms.length
  | .shapes _ _, _ => rfl
  | .mark _ _ kid, h => by
    have ih := Placed.marks_rooms kid (by simpa [Placed.sound] using h)
    simp only [Placed.measure, Measure.join, Placed.rooms, List.length_cons, ih]
    omega
  | .group _ kids, h => by
    obtain ⟨hm, hs⟩ := Placed.sound_group h
    simp only [Placed.measure, Placed.rooms, hm]
    exact Placed.marksAmong_rooms' kids hs

theorem Placed.marksAmong_rooms' : ∀ kids : List (Point × Placed M), Placed.soundAmong kids = true →
    (Placed.measureAmong kids).marks = (Placed.roomsAmong kids).length
  | [], _ => rfl
  | (at_, kid) :: rest, h => by
    obtain ⟨hk, hr⟩ := Placed.sound_cons h
    simp only [Placed.measureAmong, Measure.join, Measure.from_, Placed.roomsAmong, List.length_append, List.length_map,
      Placed.marks_rooms kid hk, Placed.marksAmong_rooms' rest hr]
end

mutual
/-- The mark at a position is the one `Placed.rooms` has there. -/
theorem Placed.roomAt_rooms (n : Nat) : ∀ p : Placed M, p.sound = true → p.roomAt n = p.rooms[n]?
  | .shapes _ _, _ => by simp [Placed.roomAt, Placed.rooms]
  | .mark _ _ kid, h => by
    have ih := Placed.roomAt_rooms (n - 1) kid (by simpa [Placed.sound] using h)
    simp only [Placed.roomAt, Placed.rooms]
    cases n with
    | zero => simp
    | succ n => simpa using ih
  | .group _ kids, h => by
    simp only [Placed.roomAt, Placed.rooms]
    exact Placed.roomAmong_rooms n kids (Placed.sound_group h).2

theorem Placed.roomAmong_rooms (n : Nat) : ∀ kids : List (Point × Placed M), Placed.soundAmong kids = true →
    Placed.roomAmong n kids = (Placed.roomsAmong kids)[n]?
  | [], _ => by simp [Placed.roomAmong, Placed.roomsAmong]
  | (at_, kid) :: rest, h => by
    obtain ⟨hk, hr⟩ := Placed.sound_cons h
    have count := Placed.marks_rooms kid hk
    simp only [Placed.roomAmong, Placed.roomsAmong]
    by_cases hn : n < kid.measure.marks
    · rw [ite_eq_left hn, List.getElem?_append_left (by simpa [← count] using hn), List.getElem?_map,
        Placed.roomAt_rooms n kid hk]
    · rw [ite_eq_right hn, List.getElem?_append_right (by simpa [← count] using Nat.le_of_not_lt hn),
        Placed.roomAmong_rooms (n - kid.measure.marks) rest hr, List.length_map, count]
end

mutual
/-- A measure's reach is over every mark's room. -/
theorem Placed.over_rooms : ∀ p : Placed M, p.sound = true →
    ∀ x ∈ p.rooms, p.measure.Over (Reach.of x.2.1 x.2.2)
  | .shapes _ _, _, _, hx => by simp [Placed.rooms] at hx
  | .mark _ room kid, h, x, hx => by
    simp only [Placed.rooms, List.mem_cons] at hx
    simp only [Placed.measure]
    rcases hx with rfl | hx
    · exact Measure.over_join_left _ ⟨_, rfl, Reach.Within.refl _⟩
    · exact Measure.over_join_right _ (Placed.over_rooms kid (by simpa [Placed.sound] using h) x hx)
  | .group _ kids, h, x, hx => by
    obtain ⟨hm, hs⟩ := Placed.sound_group h
    simp only [Placed.measure, hm]
    exact Placed.over_roomsAmong kids hs x (by simpa [Placed.rooms] using hx)

theorem Placed.over_roomsAmong : ∀ kids : List (Point × Placed M), Placed.soundAmong kids = true →
    ∀ x ∈ Placed.roomsAmong kids, (Placed.measureAmong kids).Over (Reach.of x.2.1 x.2.2)
  | [], _, _, hx => by simp [Placed.roomsAmong] at hx
  | (at_, kid) :: rest, h, x, hx => by
    obtain ⟨hk, hr⟩ := Placed.sound_cons h
    simp only [Placed.roomsAmong, List.mem_append, List.mem_map] at hx
    simp only [Placed.measureAmong]
    rcases hx with ⟨y, hy, rfl⟩ | hx
    · refine Measure.over_join_left _ ?_
      have := Measure.over_from (Placed.over_rooms kid hk y hy) at_
      rwa [← Reach.of_from] at this
    · exact Measure.over_join_right _ (Placed.over_roomsAmong rest hr x hx)
end

/-- Where a reach doesn't hold a point, no room it's over does. -/
theorem Measure.Over.none_holds {m : Measure} (p : Point) (h : m.reach.any (·.holds p) = false) (origin : Point)
    (room : Extent) (over : m.Over (Reach.of origin room)) : room.holds (p - origin) = false := by
  obtain ⟨x, hx, hr⟩ := over
  rw [hx] at h
  rw [← Reach.holds_of]
  cases hh : (Reach.of origin room).holds p with
  | false => rfl
  | true => simp [hr.holds p hh] at h

theorem Measure.Over.none_shows {m : Measure} (top bottom : Offset) (h : m.reach.any (·.shows top bottom) = false)
    (r : Reach) (over : m.Over r) : r.shows top bottom = false := by
  obtain ⟨x, hx, hr⟩ := over
  rw [hx] at h
  cases hh : r.shows top bottom with
  | false => rfl
  | true => simp [hr.shows top bottom hh] at h

mutual
/-- The marks found at a point by the groups' reaches are the marks
whose rooms hold it, the innermost first: what `Placed.rooms` has of
them, the last first. -/
theorem Placed.roomsAt_rooms (q : Point) : ∀ p : Placed M, p.sound = true →
    p.roomsAt q = (p.rooms.filter fun x => x.2.2.holds (q - x.2.1)).reverse
  | .shapes _ _, _ => by simp [Placed.roomsAt, Placed.rooms]
  | .mark _ room kid, h => by
    have ih := Placed.roomsAt_rooms q kid (by simpa [Placed.sound] using h)
    simp only [Placed.roomsAt, Placed.rooms, List.filter_cons, Point.sub_zero]
    split <;> simp [ih]
  | .group _ kids, h => by
    simp only [Placed.roomsAt, Placed.rooms]
    exact Placed.roomsAtAmong_rooms q kids (Placed.sound_group h).2

theorem Placed.roomsAtAmong_rooms (q : Point) : ∀ kids : List (Point × Placed M), Placed.soundAmong kids = true →
    Placed.roomsAtAmong q kids = ((Placed.roomsAmong kids).filter fun x => x.2.2.holds (q - x.2.1)).reverse
  | [], _ => by simp [Placed.roomsAtAmong, Placed.roomsAmong]
  | (at_, kid) :: rest, h => by
    obtain ⟨hk, hr⟩ := Placed.sound_cons h
    have moved : (kid.rooms.map fun x : M × Point × Extent => (x.1, x.2.1 + at_, x.2.2)).filter
        (fun x => x.2.2.holds (q - x.2.1)) =
        (kid.rooms.filter fun x => x.2.2.holds (q - at_ - x.2.1)).map fun x => (x.1, x.2.1 + at_, x.2.2) := by
      rw [List.filter_map]
      congr 1
      apply List.filter_congr
      intro x _
      simp only [Function.comp, Point.sub_sub]
    simp only [Placed.roomsAtAmong, Placed.roomsAmong, List.filter_append, List.reverse_append,
      Placed.roomsAtAmong_rooms q rest hr]
    congr 1
    show _ = ((kid.rooms.map fun x : M × Point × Extent => (x.1, x.2.1 + at_, x.2.2)).filter
      (fun x => x.2.2.holds (q - x.2.1))).reverse
    rw [moved]
    split
    · rw [Placed.roomsAt_rooms (q - at_) kid hk, List.map_reverse]
    · next hno =>
      have none : (kid.rooms.filter fun x => x.2.2.holds (q - at_ - x.2.1)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        have := Measure.Over.none_holds (q - at_) (by simpa using hno) x.2.1 x.2.2 (Placed.over_rooms kid hk x hx)
        simp [this]
      simp [none]
end

/-- Whether a mark's room shows between two heights. -/
def showsRoom (top bottom : Offset) (x : M × Point × Extent) : Bool := (Reach.of x.2.1 x.2.2).shows top bottom

mutual
/-- What's cut to what shows between two heights has every mark whose
room shows there, where it was, and no mark that wasn't there. -/
theorem Placed.cut_rooms (top bottom : Offset) : ∀ p : Placed M, p.sound = true →
    (p.cut top bottom).rooms.filter (showsRoom top bottom) = p.rooms.filter (showsRoom top bottom)
  | .shapes _ _, _ => rfl
  | .mark _ _ kid, h => by
    have ih := Placed.cut_rooms top bottom kid (by simpa [Placed.sound] using h)
    simp only [Placed.cut, Placed.rooms, List.filter_cons, ih]
  | .group _ kids, h => by
    simp only [Placed.cut, Placed.grouped, Placed.rooms]
    exact Placed.cutAmong_rooms top bottom kids (Placed.sound_group h).2

theorem Placed.cutAmong_rooms (top bottom : Offset) : ∀ kids : List (Point × Placed M),
    Placed.soundAmong kids = true →
    (Placed.roomsAmong (Placed.cutAmong top bottom kids)).filter (showsRoom top bottom) =
      (Placed.roomsAmong kids).filter (showsRoom top bottom)
  | [], _ => rfl
  | (at_, kid) :: rest, h => by
    obtain ⟨hk, hr⟩ := Placed.sound_cons h
    have moved : ∀ rooms : List (M × Point × Extent),
        (rooms.map fun x : M × Point × Extent => (x.1, x.2.1 + at_, x.2.2)).filter (showsRoom top bottom) =
        (rooms.filter (showsRoom (top - at_.y) (bottom - at_.y))).map fun x => (x.1, x.2.1 + at_, x.2.2) := by
      intro rooms
      rw [List.filter_map]
      congr 1
      apply List.filter_congr
      intro x _
      simp only [Function.comp, showsRoom, Reach.of_from, Reach.shows_from]
    have ih := Placed.cutAmong_rooms top bottom rest hr
    simp only [Placed.cutAmong, Placed.roomsAmong, List.filter_append]
    split
    · simp only [Placed.roomsAmong, List.filter_append, ih]
      congr 1
      show ((kid.cut (top - at_.y) (bottom - at_.y)).rooms.map fun x : M × Point × Extent =>
        (x.1, x.2.1 + at_, x.2.2)).filter (showsRoom top bottom) =
          (kid.rooms.map fun x : M × Point × Extent => (x.1, x.2.1 + at_, x.2.2)).filter (showsRoom top bottom)
      rw [moved, moved, Placed.cut_rooms (top - at_.y) (bottom - at_.y) kid hk]
    · next hno =>
      rw [ih]
      have none : (kid.rooms.map fun x : M × Point × Extent => (x.1, x.2.1 + at_, x.2.2)).filter
          (showsRoom top bottom) = [] := by
        rw [moved]
        have : kid.rooms.filter (showsRoom (top - at_.y) (bottom - at_.y)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro x hx
          have := Measure.Over.none_shows (top - at_.y) (bottom - at_.y) (by simpa using hno) _
            (Placed.over_rooms kid hk x hx)
          simp [showsRoom, this]
        simp [this]
      show _ = (kid.rooms.map fun x : M × Point × Extent => (x.1, x.2.1 + at_, x.2.2)).filter
        (showsRoom top bottom) ++ _
      rw [none]
      rfl
end

mutual
/-- Every leaf with where its room is, as `Placed.rooms` has the marks:
the left end of the room's baseline from the left end of this one's, the
room, and the shapes drawn for it. -/
def Placed.leaves : Placed M → List (Point × Extent × List Shape)
  | .shapes room drawn => [(⟨0, 0⟩, room, drawn)]
  | .mark _ _ kid => kid.leaves
  | .group _ kids => Placed.leavesAmong kids

def Placed.leavesAmong : List (Point × Placed M) → List (Point × Extent × List Shape)
  | [] => []
  | (at_, kid) :: rest => kid.leaves.map (fun x => (x.1 + at_, x.2.1, x.2.2)) ++ Placed.leavesAmong rest
end

/-- Whether a leaf's room shows between two heights. -/
def showsLeaf (top bottom : Offset) (x : Point × Extent × List Shape) : Bool := (Reach.of x.1 x.2.1).shows top bottom

mutual
/-- A measure's reach is over every leaf's room. -/
theorem Placed.over_leaves : ∀ p : Placed M, p.sound = true →
    ∀ x ∈ p.leaves, p.measure.Over (Reach.of x.1 x.2.1)
  | .shapes _ _, _, x, hx => by
    simp only [Placed.leaves, List.mem_singleton] at hx
    subst hx
    exact ⟨_, rfl, Reach.Within.refl _⟩
  | .mark _ room kid, h, x, hx => by
    simp only [Placed.measure]
    exact Measure.over_join_right _ (Placed.over_leaves kid (by simpa [Placed.sound] using h) x hx)
  | .group _ kids, h, x, hx => by
    obtain ⟨hm, hs⟩ := Placed.sound_group h
    simp only [Placed.measure, hm]
    exact Placed.over_leavesAmong kids hs x (by simpa [Placed.leaves] using hx)

theorem Placed.over_leavesAmong : ∀ kids : List (Point × Placed M), Placed.soundAmong kids = true →
    ∀ x ∈ Placed.leavesAmong kids, (Placed.measureAmong kids).Over (Reach.of x.1 x.2.1)
  | [], _, _, hx => by simp [Placed.leavesAmong] at hx
  | (at_, kid) :: rest, h, x, hx => by
    obtain ⟨hk, hr⟩ := Placed.sound_cons h
    simp only [Placed.leavesAmong, List.mem_append, List.mem_map] at hx
    simp only [Placed.measureAmong]
    rcases hx with ⟨y, hy, rfl⟩ | hx
    · refine Measure.over_join_left _ ?_
      have := Measure.over_from (Placed.over_leaves kid hk y hy) at_
      rwa [← Reach.of_from] at this
    · exact Measure.over_join_right _ (Placed.over_leavesAmong rest hr x hx)
end

mutual
/-- What's cut to what shows between two heights has every leaf whose
room shows there, where it was and with its shapes, and no leaf that
wasn't there. -/
theorem Placed.cut_leaves (top bottom : Offset) : ∀ p : Placed M, p.sound = true →
    (p.cut top bottom).leaves.filter (showsLeaf top bottom) = p.leaves.filter (showsLeaf top bottom)
  | .shapes _ _, _ => rfl
  | .mark _ _ kid, h => by
    simp only [Placed.cut, Placed.leaves]
    exact Placed.cut_leaves top bottom kid (by simpa [Placed.sound] using h)
  | .group _ kids, h => by
    simp only [Placed.cut, Placed.grouped, Placed.leaves]
    exact Placed.cutAmong_leaves top bottom kids (Placed.sound_group h).2

theorem Placed.cutAmong_leaves (top bottom : Offset) : ∀ kids : List (Point × Placed M),
    Placed.soundAmong kids = true →
    (Placed.leavesAmong (Placed.cutAmong top bottom kids)).filter (showsLeaf top bottom) =
      (Placed.leavesAmong kids).filter (showsLeaf top bottom)
  | [], _ => rfl
  | (at_, kid) :: rest, h => by
    obtain ⟨hk, hr⟩ := Placed.sound_cons h
    have moved : ∀ leaves : List (Point × Extent × List Shape),
        (leaves.map fun x : Point × Extent × List Shape => (x.1 + at_, x.2.1, x.2.2)).filter (showsLeaf top bottom) =
        (leaves.filter (showsLeaf (top - at_.y) (bottom - at_.y))).map fun x => (x.1 + at_, x.2.1, x.2.2) := by
      intro leaves
      rw [List.filter_map]
      congr 1
      apply List.filter_congr
      intro x _
      simp only [Function.comp, showsLeaf, Reach.of_from, Reach.shows_from]
    have ih := Placed.cutAmong_leaves top bottom rest hr
    simp only [Placed.cutAmong, Placed.leavesAmong, List.filter_append]
    split
    · simp only [Placed.leavesAmong, List.filter_append, ih]
      congr 1
      rw [moved, moved, Placed.cut_leaves (top - at_.y) (bottom - at_.y) kid hk]
    · next hno =>
      rw [ih]
      have none : (kid.leaves.map fun x : Point × Extent × List Shape => (x.1 + at_, x.2.1, x.2.2)).filter
          (showsLeaf top bottom) = [] := by
        rw [moved]
        have : kid.leaves.filter (showsLeaf (top - at_.y) (bottom - at_.y)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro x hx
          have := Measure.Over.none_shows (top - at_.y) (bottom - at_.y) (by simpa using hno) _
            (Placed.over_leaves kid hk x hx)
          simp [showsLeaf, this]
        simp [this]
      rw [none]
      rfl
end

theorem Placed.soundAmong_append : ∀ a b : List (Point × Placed M), Placed.soundAmong a = true →
    Placed.soundAmong b = true → Placed.soundAmong (a ++ b) = true
  | [], _, _, hb => hb
  | (_, kid) :: rest, b, ha, hb => by
    obtain ⟨hk, hr⟩ := Placed.sound_cons ha
    simp [Placed.soundAmong, hk, Placed.soundAmong_append rest b hr hb]

theorem Box.placeEach_sound (places : Places) : ∀ (along : Pixels) (kids : List (Box M)),
    (∀ b ∈ kids, ∀ given, (b.place given).sound = true) → Placed.soundAmong (Box.placeEach places along kids) = true
  | _, [], _ => rfl
  | along, b :: rest, h => by
    simp [Box.placeEach, Placed.soundAmong, h b (by simp),
      Box.placeEach_sound places _ rest fun c hc => h c (by simp [hc])]

/-- What a box is placed as has every group's measure true. -/
theorem Box.place_sound : ∀ (b : Box M) (given : Extent), (b.place given).sound = true := by
  intro b
  induction b using Box.induct with
  | leaf asks draw => intro given; rfl
  | row align gap kids ih =>
    intro given
    cases align <;> exact Placed.grouped_sound _ (Box.placeEach_sound _ _ kids ih)
  | rowTop gap before on after ihb iho iha =>
    intro given
    simp only [Box.place]
    exact Placed.grouped_sound _ (Placed.soundAmong_append _ _ (Box.placeEach_sound _ _ before ihb)
      (by simp [Placed.soundAmong, iho, Box.placeEach_sound _ _ after iha]))
  | column gap above on below iha iho ihb =>
    intro given
    simp only [Box.place]
    exact Placed.grouped_sound _ (Placed.soundAmong_append _ _ (Box.placeEach_sound _ _ above iha)
      (by simp [Placed.soundAmong, iho, Box.placeEach_sound _ _ below ihb]))
  | layers kids ih => intro given; exact Placed.grouped_sound _ (Box.placeEach_sound _ _ kids ih)
  | pad left top right bottom inner ih =>
    intro given
    exact Placed.grouped_sound _ (by simp [Placed.soundAmong, ih])
  | center inner ih =>
    intro given
    exact Placed.grouped_sound _ (by simp [Placed.soundAmong, ih])
  | flow gap lineGap kids ih => intro given; exact Placed.grouped_sound _ (Box.placeEach_sound _ _ kids ih)
  | either preferred last ihp ihl =>
    intro given
    cases preferred with
    | nil => simpa [Box.place] using ihl given
    | cons first rest => simpa [Box.place] using ihp first (by simp) given
  | marked mark inner whole ih => intro given; simpa [Box.place, Placed.sound] using ih given
  | slot i asks least => intro given; rfl

theorem Placed.roomsAmong_append (a b : List (Point × Placed M)) :
    Placed.roomsAmong (a ++ b) = Placed.roomsAmong a ++ Placed.roomsAmong b := by
  induction a with
  | nil => rfl
  | cons x rest ih =>
    cases x
    simp [Placed.roomsAmong, ih, List.append_assoc]

private theorem Places.column_along_eq (gap : Pixels) (size : Extent) (start : Pixels) (es : List Extent) :
    (Places.column gap size).along start es = start + stacked gap es := by
  induction es generalizing start with
  | nil => simp only [Places.along, stacked]; px_omega
  | cons e rest ih =>
    simp only [Places.along, stacked]
    rw [ih]
    simp only [Places.column]
    px_omega

private theorem Box.placeEach_rooms_vertical (places : Places) (top bot : Int) :
    ∀ (along : Pixels) (kids : List (Box M)),
      (∀ b ∈ kids, ∀ given : Extent,
        b.natural.ascent ≤ given.ascent → b.natural.descent ≤ given.descent →
        ∀ m origin room, (m, origin, room) ∈ (b.place given).rooms →
          -(given.ascent.count : Int) ≤ origin.y.count - room.ascent.count ∧
            origin.y.count + room.descent.count ≤ given.descent.count) →
      (∀ b ∈ kids, b.natural.ascent ≤ (places.give b.natural).ascent ∧
        b.natural.descent ≤ (places.give b.natural).descent) →
      (∀ (i : Nat) (b : Box M), kids[i]? = some b →
        let a := places.along along (Box.naturals (kids.take i))
        top ≤ (places.point b.natural a).y.count - (places.give b.natural).ascent.count ∧
          (places.point b.natural a).y.count + (places.give b.natural).descent.count ≤ bot) →
      ∀ m origin room, (m, origin, room) ∈ Placed.roomsAmong (Box.placeEach places along kids) →
        top ≤ origin.y.count - room.ascent.count ∧ origin.y.count + room.descent.count ≤ bot
  | _, [], _, _, _, _, _, _, hm => by cases hm
  | along, b :: rest, ih, hgive, hpos, m, origin, room, hm => by
    simp only [Box.placeEach, Placed.roomsAmong, List.mem_append, List.mem_map] at hm
    rcases hm with ⟨⟨m', o', r'⟩, hin, heq⟩ | hrest
    · injection heq with h1 h2
      injection h2 with h2 h3
      subst h1 h2 h3
      have ⟨ha, hd⟩ := hgive b (by simp)
      have ⟨hlo, hhi⟩ := ih b (by simp) (places.give b.natural) ha hd m' o' r' hin
      have ⟨p0, p1⟩ := hpos 0 b (by simp)
      simp only [List.take_zero, Box.naturals, Places.along] at p0 p1
      change top ≤ (o'.y.count + (places.point b.natural along).y.count) - r'.ascent.count ∧
        (o'.y.count + (places.point b.natural along).y.count) + r'.descent.count ≤ bot
      omega
    · refine Box.placeEach_rooms_vertical places top bot (along + places.step b.natural) rest
        (fun c hc => ih c (by simp [hc])) (fun c hc => hgive c (by simp [hc])) ?_ m origin room hrest
      intro i c hc
      have h := hpos (i + 1) c (by simpa using hc)
      simpa only [List.take_succ_cons, Box.naturals, Places.along] using h

private theorem column_above_bound (gap : Pixels) (size : Extent) :
    ∀ (along : Pixels) (kids : List (Box M)),
      along.count + (stacked gap (Box.naturals kids)).count ≤ size.height.count →
      ∀ (i : Nat) (b : Box M), kids[i]? = some b →
        let a := (Places.column gap size).along along (Box.naturals (kids.take i))
        a.count + b.natural.height.count ≤ size.height.count
  | _, [], _, _, _, h => by simp at h
  | along, b :: rest, hle, 0, c, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp only [List.take_zero, Box.naturals, Places.along, stacked] at hle ⊢
    px_omega
  | along, b :: rest, hle, i + 1, c, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.take_succ_cons, Box.naturals, Places.along, Places.column]
    refine column_above_bound gap size (along + (b.natural.height + gap)) rest ?_ i c h
    simp only [Box.naturals, stacked] at hle
    px_omega

private theorem column_below_bound (gap : Pixels) (size : Extent) :
    ∀ (along : Pixels) (kids : List (Box M)),
      (match kids with
        | [] => True
        | b :: rest => along.count + b.natural.height.count +
            (((Box.naturals rest).map fun e : Extent => gap + e.height).foldr (· + ·) 0).count ≤ size.height.count) →
      ∀ (i : Nat) (b : Box M), kids[i]? = some b →
        let a := (Places.column gap size).along along (Box.naturals (kids.take i))
        a.count + b.natural.height.count ≤ size.height.count
  | _, [], _, _, _, h => by simp at h
  | along, b :: rest, hle, 0, c, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp only [List.take_zero, Box.naturals, Places.along]
    omega
  | along, b :: rest, hle, i + 1, c, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.take_succ_cons, Box.naturals, Places.along, Places.column]
    refine column_below_bound gap size (along + (b.natural.height + gap)) rest ?_ i c h
    cases rest with
    | nil => trivial
    | cons b' rest' =>
      simp only [Box.naturals, List.map_cons, List.foldr_cons] at hle
      px_omega

/-- Every marked room placed inside a box stays vertically within the box's
given ascent and descent, whenever the given room is at least as tall as the
box asks for. -/
theorem Box.place_rooms_vertical (b : Box M) : ∀ (given : Extent),
    b.natural.ascent ≤ given.ascent → b.natural.descent ≤ given.descent →
    ∀ m origin room, (m, origin, room) ∈ (b.place given).rooms →
      -(given.ascent.count : Int) ≤ origin.y.count - room.ascent.count ∧
        origin.y.count + room.descent.count ≤ given.descent.count := by
  induction b using Box.induct with
  | leaf asks draw => intro given _ _ m origin room h; cases h
  | row align gap kids ih =>
    intro given ha hd m origin room h
    cases align with
    | baseline =>
      simp only [Box.natural, Extent.beside] at ha hd
      simp only [Box.place, Placed.grouped, Placed.rooms] at h
      have hres := Box.placeEach_rooms_vertical (.row gap (.beside .baseline gap (Box.naturals kids)))
        (-(given.ascent.count : Int)) (given.descent.count : Int) 0 kids ih
        (fun b hb => ⟨le_highest _ _ (Box.mem_naturals kids b hb), le_lowest _ _ (Box.mem_naturals kids b hb)⟩)
        (fun i b hb => by
          simp only [Places.row, Extent.beside]
          change -(given.ascent.count : Int) ≤ 0 - ((highest (Box.naturals kids)).count : Int) ∧
            0 + ((lowest (Box.naturals kids)).count : Int) ≤ (given.descent.count : Int)
          px_omega) m origin room h
      exact hres
    | center =>
      simp only [Box.natural, Extent.beside] at ha hd
      simp only [Box.place, Placed.grouped, Placed.rooms] at h
      refine Box.placeEach_rooms_vertical (.centred gap (.beside .center gap (Box.naturals kids)))
        (-(given.ascent.count : Int)) (given.descent.count : Int) 0 kids ih
        (fun b _ => ⟨by simp only [Places.centred]; px_omega, by simp only [Places.centred]; px_omega⟩)
        (fun i b hb => by
          have hmem : b ∈ kids := List.mem_of_getElem? hb
          have ht := le_tallest _ _ (Box.mem_naturals kids b hmem)
          simp only [Places.centred, Extent.beside]
          change -(given.ascent.count : Int) ≤
              (((b.natural.ascent + ((tallest (Box.naturals kids)).height - b.natural.height).half).count : Int) -
                ((tallest (Box.naturals kids)).ascent.count : Int)) -
                ((b.natural.ascent + ((tallest (Box.naturals kids)).height - b.natural.height).half).count : Int) ∧
            (((b.natural.ascent + ((tallest (Box.naturals kids)).height - b.natural.height).half).count : Int) -
                ((tallest (Box.naturals kids)).ascent.count : Int)) +
                ((b.natural.descent + ((tallest (Box.naturals kids)).height - b.natural.height -
                  ((tallest (Box.naturals kids)).height - b.natural.height).half)).count : Int) ≤
              (given.descent.count : Int)
          px_omega) m origin room h
  | rowTop gap before on after ihb iho iha =>
    intro given ha hd m origin room h
    simp only [Box.natural, Extent.besideTops] at ha hd
    simp only [Box.place, Placed.grouped, Placed.rooms, Placed.roomsAmong_append, Placed.roomsAmong,
      List.mem_append, List.mem_map] at h
    let size := Extent.besideTops gap (Box.naturals before) on.natural (Box.naturals after)
    let places := Places.tops gap size
    have hton : on.natural.height ≤ (tallest (Box.naturals before ++ on.natural :: Box.naturals after)).height := by
      have := le_tallest _ _ (Box.mem_naturals (before ++ on :: after) on (by simp))
      simpa only [Box.naturals_append, Box.naturals] using this
    have hgive : ∀ b ∈ before ++ on :: after,
        b.natural.ascent ≤ (places.give b.natural).ascent ∧ b.natural.descent ≤ (places.give b.natural).descent := by
      intro b hb
      have ht := le_tallest _ _ (Box.mem_naturals (before ++ on :: after) b hb)
      simp only [Box.naturals_append, Box.naturals] at ht
      simp only [places, Places.tops, size, Extent.besideTops]
      constructor <;> px_omega
    have hpos : ∀ b ∈ before ++ on :: after, ∀ a : Pixels,
        -(given.ascent.count : Int) ≤ (places.point b.natural a).y.count - (places.give b.natural).ascent.count ∧
          (places.point b.natural a).y.count + (places.give b.natural).descent.count ≤ given.descent.count := by
      intro b hb a
      have ht := le_tallest _ _ (Box.mem_naturals (before ++ on :: after) b hb)
      simp only [Box.naturals_append, Box.naturals] at ht
      simp only [places, Places.tops, size, Extent.besideTops]
      change -(given.ascent.count : Int) ≤
          ((b.natural.ascent.count : Int) - (on.natural.ascent.count : Int)) - (b.natural.ascent.count : Int) ∧
        ((b.natural.ascent.count : Int) - (on.natural.ascent.count : Int)) +
          (((on.natural.ascent + ((tallest (Box.naturals before ++ on.natural :: Box.naturals after)).height -
            on.natural.ascent)) - b.natural.ascent).count : Int) ≤ (given.descent.count : Int)
      px_omega
    rcases h with hbefore | (⟨⟨m', o', r'⟩, hin, heq⟩ | hafter)
    · exact Box.placeEach_rooms_vertical places (-(given.ascent.count : Int)) (given.descent.count : Int) 0 before ihb
        (fun b hb => hgive b (by simp [hb])) (fun i b hb => hpos b (by simp [List.mem_of_getElem? hb]) _)
        m origin room hbefore
    · injection heq with h1 h2; injection h2 with h2 h3; subst h1 h2 h3
      have ⟨g1, g2⟩ := hgive on (by simp)
      have ⟨hlo, hhi⟩ := iho (places.give on.natural) g1 g2 m' o' r' hin
      have ⟨p0, p1⟩ := hpos on (by simp) (places.along 0 (Box.naturals before))
      change -(given.ascent.count : Int) ≤
          (o'.y.count + (places.point on.natural (places.along 0 (Box.naturals before))).y.count) - r'.ascent.count ∧
        (o'.y.count + (places.point on.natural (places.along 0 (Box.naturals before))).y.count) + r'.descent.count ≤
          given.descent.count
      omega
    · exact Box.placeEach_rooms_vertical places (-(given.ascent.count : Int)) (given.descent.count : Int) _ after iha
        (fun b hb => hgive b (by simp [hb])) (fun i b hb => hpos b (by simp [List.mem_of_getElem? hb]) _)
        m origin room hafter
  | column gap above on below iha iho ihb =>
    intro given ha hd m origin room h
    simp only [Box.natural, Extent.under] at ha hd
    simp only [Box.place, Placed.grouped, Placed.rooms, Placed.roomsAmong_append, Placed.roomsAmong,
      List.mem_append, List.mem_map] at h
    let size := Extent.under gap (Box.naturals above) on.natural (Box.naturals below)
    let places := Places.column gap size
    have hpos_of : ∀ (e : Extent) (a : Pixels), a.count + e.height.count ≤ size.height.count →
        -(given.ascent.count : Int) ≤ (places.point e a).y.count - (places.give e).ascent.count ∧
          (places.point e a).y.count + (places.give e).descent.count ≤ given.descent.count := by
      intro e a hle
      simp only [places, Places.column]
      change -(given.ascent.count : Int) ≤
          (((a + e.ascent).count : Int) - (size.ascent.count : Int)) - (e.ascent.count : Int) ∧
        (((a + e.ascent).count : Int) - (size.ascent.count : Int)) + (e.descent.count : Int) ≤
          (given.descent.count : Int)
      simp only [size, Extent.under] at hle ⊢
      px_omega
    rcases h with habove | (⟨⟨m', o', r'⟩, hin, heq⟩ | hbelow)
    · refine Box.placeEach_rooms_vertical places (-(given.ascent.count : Int)) (given.descent.count : Int) 0 above iha
        (fun b _ => ⟨by simp [places, Places.column]; px_omega, by simp [places, Places.column]; px_omega⟩)
        (fun i b hb => hpos_of b.natural _ (column_above_bound gap size 0 above (by simp only [size, Extent.under]; px_omega) i b hb))
        m origin room habove
    · injection heq with h1 h2; injection h2 with h2 h3; subst h1 h2 h3
      have ⟨hlo, hhi⟩ := iho (places.give on.natural)
        (by simp [places, Places.column]; px_omega) (by simp [places, Places.column]; px_omega) m' o' r' hin
      have hhere : places.along 0 (Box.naturals above) = 0 + stacked gap (Box.naturals above) :=
        Places.column_along_eq gap size 0 (Box.naturals above)
      have ⟨p0, p1⟩ := hpos_of on.natural (places.along 0 (Box.naturals above))
        (by rw [hhere]; simp only [size, Extent.under]; px_omega)
      change -(given.ascent.count : Int) ≤
          (o'.y.count + (places.point on.natural (places.along 0 (Box.naturals above))).y.count) - r'.ascent.count ∧
        (o'.y.count + (places.point on.natural (places.along 0 (Box.naturals above))).y.count) + r'.descent.count ≤
          given.descent.count
      omega
    · have hhere : places.along 0 (Box.naturals above) = 0 + stacked gap (Box.naturals above) :=
        Places.column_along_eq gap size 0 (Box.naturals above)
      refine Box.placeEach_rooms_vertical places (-(given.ascent.count : Int)) (given.descent.count : Int) _ below ihb
        (fun b _ => ⟨by simp [places, Places.column]; px_omega, by simp [places, Places.column]; px_omega⟩)
        (fun i b hb => hpos_of b.natural _ (column_below_bound gap size _ below (by
          cases below with
          | nil => trivial
          | cons b' rest' =>
            rw [hhere]
            simp only [Places.column, size, Extent.under, Box.naturals, List.map_cons, List.foldr_cons]
            px_omega) i b hb))
        m origin room hbelow
  | layers kids ih =>
    intro given ha hd m origin room h
    simp only [Box.natural, Extent.over] at ha hd
    simp only [Box.place, Placed.grouped, Placed.rooms] at h
    exact Box.placeEach_rooms_vertical (.over (.over (Box.naturals kids)))
      (-(given.ascent.count : Int)) (given.descent.count : Int) 0 kids ih
      (fun b hb => ⟨le_highest _ _ (Box.mem_naturals kids b hb), le_lowest _ _ (Box.mem_naturals kids b hb)⟩)
      (fun i b hb => by
        simp only [Places.over, Extent.over]
        change -(given.ascent.count : Int) ≤ 0 - ((highest (Box.naturals kids)).count : Int) ∧
          0 + ((lowest (Box.naturals kids)).count : Int) ≤ (given.descent.count : Int)
        px_omega) m origin room h
  | pad left top right bottom inner ih =>
    intro given ha hd m origin room h
    simp only [Box.natural, Extent.padded] at ha hd
    simp only [Box.place, Placed.grouped, Placed.rooms, Placed.roomsAmong, List.append_nil, List.mem_map] at h
    obtain ⟨⟨m', o', r'⟩, hin, heq⟩ := h
    injection heq with h1 h2; injection h2 with h2 h3; subst h1 h2 h3
    have ⟨hlo, hhi⟩ := ih ⟨given.width - left - right, given.ascent - top, given.descent - bottom⟩
      (by px_omega) (by px_omega) m' o' r' hin
    change -(given.ascent.count : Int) ≤ (o'.y.count + 0) - r'.ascent.count ∧
      (o'.y.count + 0) + r'.descent.count ≤ given.descent.count
    px_omega
  | center inner ih =>
    intro given ha hd m origin room h
    simp only [Box.natural] at ha hd
    simp only [Box.place, Placed.grouped, Placed.rooms, Placed.roomsAmong, List.append_nil, List.mem_map] at h
    obtain ⟨⟨m', o', r'⟩, hin, heq⟩ := h
    injection heq with h1 h2; injection h2 with h2 h3; subst h1 h2 h3
    have ⟨hlo, hhi⟩ := ih ⟨inner.natural.width, given.ascent, given.descent⟩ ha hd m' o' r' hin
    dsimp only at hlo hhi
    change -(given.ascent.count : Int) ≤ (o'.y.count + 0) - r'.ascent.count ∧
      (o'.y.count + 0) + r'.descent.count ≤ given.descent.count
    omega
  | flow gap lineGap kids ih =>
    intro given ha hd m origin room h
    simp only [Box.natural, Extent.beside] at ha hd
    simp only [Box.place, Placed.grouped, Placed.rooms] at h
    exact Box.placeEach_rooms_vertical (.row gap (.beside .baseline gap (Box.naturals kids)))
      (-(given.ascent.count : Int)) (given.descent.count : Int) 0 kids ih
      (fun b hb => ⟨le_highest _ _ (Box.mem_naturals kids b hb), le_lowest _ _ (Box.mem_naturals kids b hb)⟩)
      (fun i b hb => by
        simp only [Places.row, Extent.beside]
        change -(given.ascent.count : Int) ≤ 0 - ((highest (Box.naturals kids)).count : Int) ∧
          0 + ((lowest (Box.naturals kids)).count : Int) ≤ (given.descent.count : Int)
        px_omega) m origin room h
  | either preferred last ihp ihl =>
    intro given ha hd m origin room h
    cases preferred with
    | nil => exact ihl given ha hd m origin room h
    | cons first rest => exact ihp first (by simp) given ha hd m origin room h
  | marked mark inner whole ih =>
    intro given ha hd m origin room h
    simp only [Box.natural] at ha hd
    simp only [Box.place, Placed.rooms, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, rfl⟩ | hin
    · cases whole with
      | true =>
        simp only [↓reduceIte]
        change -(given.ascent.count : Int) ≤ 0 - (given.ascent.count : Int) ∧
          0 + (given.descent.count : Int) ≤ given.descent.count
        omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        change -(given.ascent.count : Int) ≤ 0 - (inner.natural.ascent.count : Int) ∧
          0 + (inner.natural.descent.count : Int) ≤ given.descent.count
        px_omega
    · exact ih given ha hd m origin room hin
  | slot i asks least => intro given _ _ m origin room h; cases h

end Deui.Boxes
