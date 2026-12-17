import Deui.Slots
import Deui.Stops
import Deui.Placed

/-!
A box's marks and slots in the order the boxes are in (`Box.items`), and
the two laws that let marks be counted: a box's marks with others' boxes
in its slots are its own with theirs where the slots are
(`Box.marks_fill`), and placing changes neither the marks nor their order
(`Box.place_marks`). So the mark at a position among a value's is found
by counting, and is the one at that position among what's placed.
-/

namespace Deui.Boxes

variable {M N : Type}

mutual
/-- A box's marks and slots, in the order the boxes are in, a box before
what's inside it: `Box.marks`, with the slots among them. -/
def Box.items : Box M → List (M ⊕ Nat)
  | .leaf _ _ => []
  | .row _ _ kids => Box.itemsEach kids
  | .rowTop _ before on after => Box.itemsEach before ++ on.items ++ Box.itemsEach after
  | .column _ above on below => Box.itemsEach above ++ on.items ++ Box.itemsEach below
  | .layers kids => Box.itemsEach kids
  | .pad _ _ _ _ kid => kid.items
  | .center kid => kid.items
  | .flow _ _ kids => Box.itemsEach kids
  | .either [] last => last.items
  | .either (first :: _) _ => first.items
  | .marked mark kid _ => .inl mark :: kid.items
  | .slot i _ _ _ => [.inr i]

def Box.itemsEach : List (Box M) → List (M ⊕ Nat)
  | [] => []
  | b :: rest => b.items ++ Box.itemsEach rest
end

/-- Items as marks: each slot's marks where the slot is. -/
def expand (kid : Nat → List M) : List (M ⊕ Nat) → List M
  | [] => []
  | .inl m :: rest => m :: expand kid rest
  | .inr k :: rest => kid k ++ expand kid rest

theorem expand_append (kid : Nat → List M) : ∀ a b : List (M ⊕ Nat), expand kid (a ++ b) = expand kid a ++ expand kid b
  | [], _ => rfl
  | .inl m :: a, b => by simp [expand, expand_append kid a b]
  | .inr k :: a, b => by simp [expand, expand_append kid a b]

theorem Box.marksEach_fill (F : Nat → Option (Box M)) : ∀ bs : List (Box M),
    (∀ b ∈ bs, (b.fill F).marks = expand (fun k => ((F k).map Box.marks).getD []) b.items) →
    Box.marksEach (Box.fillEach F bs) = expand (fun k => ((F k).map Box.marks).getD []) (Box.itemsEach bs)
  | [], _ => rfl
  | b :: rest, h => by
    simp only [Box.fillEach, Box.marksEach, Box.itemsEach, expand_append, h b (by simp),
      Box.marksEach_fill F rest fun c hc => h c (by simp [hc])]

/-- A box's marks, with others' boxes in its slots, are its own with
theirs where the slots are. -/
theorem Box.marks_fill (F : Nat → Option (Box M)) (b : Box M) :
    (b.fill F).marks = expand (fun k => ((F k).map Box.marks).getD []) b.items := by
  induction b using Box.induct with
  | leaf asks draw => rfl
  | row align gap kids ih => simp only [Box.fill, Box.marks, Box.items, Box.marksEach_fill F kids ih]
  | rowTop gap before on after ihb iho iha =>
    simp only [Box.fill, Box.marks, Box.items, expand_append, Box.marksEach_fill F before ihb,
      Box.marksEach_fill F after iha, iho]
  | column gap above on below iha iho ihb =>
    simp only [Box.fill, Box.marks, Box.items, expand_append, Box.marksEach_fill F above iha,
      Box.marksEach_fill F below ihb, iho]
  | layers kids ih => simp only [Box.fill, Box.marks, Box.items, Box.marksEach_fill F kids ih]
  | pad left top right bottom inner ih => simpa only [Box.fill, Box.marks, Box.items] using ih
  | center inner ih => simpa only [Box.fill, Box.marks, Box.items] using ih
  | flow gap lineGap kids ih => simp only [Box.fill, Box.marks, Box.items, Box.marksEach_fill F kids ih]
  | either preferred last ihp ihl =>
    cases preferred with
    | nil => simpa only [Box.fill, Box.fillEach, Box.marks, Box.items] using ihl
    | cons first rest => simpa only [Box.fill, Box.fillEach, Box.marks, Box.items] using ihp first (by simp)
  | marked mark inner whole ih => simp only [Box.fill, Box.marks, Box.items, expand, ih]
  | slot i asks least margin =>
    simp only [Box.fill, Box.items, expand, List.append_nil]
    cases F i <;> rfl

/-! ## Joining the lines in slots -/

variable {P : Type}

theorem Box.stopsEachBy_fill (stopOf : M → Option P) (slot : Nat → Lines P) (kid : Nat → Option (Box M)) :
    ∀ bs : List (Box M), (∀ b ∈ bs, b.stopsBy stopOf slot = (b.fill kid).stops stopOf) →
      Box.stopsEachBy stopOf slot bs = Box.stopsEach stopOf (Box.fillEach kid bs)
  | [], _ => rfl
  | b :: rest, h => by
    simp only [Box.stopsEachBy, Box.fillEach, Box.stopsEach, h b (by simp),
      Box.stopsEachBy_fill stopOf slot kid rest (fun c hc => h c (by simp [hc]))]

/-- Joining each kid's lines at its slot gives the lines of the whole
box, with its baseline and its blocks, before flattening for the keys. -/
theorem Box.stopsBy_fill (stopOf : M → Option P) (slot : Nat → Lines P) (kid : Nat → Option (Box M))
    (h : ∀ i, slot i = ((kid i).map (Box.stops stopOf)).getD ⟨0, []⟩) (b : Box M) :
    b.stopsBy stopOf slot = (b.fill kid).stops stopOf := by
  induction b using Box.induct with
  | leaf => rfl
  | row align gap kids ih =>
    cases align <;> simp only [Box.stops, Box.fill, Box.stopsBy, Box.stopsEachBy_fill stopOf slot kid kids ih]
  | rowTop gap before on after ihb iho iha =>
    simp only [Box.stops, Box.fill, Box.stopsBy, Box.stopsEachBy_fill stopOf slot kid before ihb, iho,
      Box.stopsEachBy_fill stopOf slot kid after iha]
  | column gap above on below iha iho ihb =>
    simp only [Box.stops, Box.fill, Box.stopsBy, Box.stopsEachBy_fill stopOf slot kid above iha, iho,
      Box.stopsEachBy_fill stopOf slot kid below ihb]
  | layers kids ih | flow _ _ kids ih =>
    simp only [Box.stops, Box.fill, Box.stopsBy, Box.stopsEachBy_fill stopOf slot kid kids ih]
  | pad _ _ _ _ _ ih | center _ ih => exact ih
  | either preferred last ihp ihl =>
    cases preferred with
    | nil => exact ihl
    | cons first rest => exact ihp first (by simp)
  | marked mark inner whole ih =>
    simp only [Box.stops, Box.fill, Box.stopsBy, ih]
  | slot i asks least margin =>
    simp only [Box.stopsBy, h, Box.fill]
    cases kid i <;> rfl

/-- What's noted of marks, to know of many at once that none is one
that's looked for: what's noted of one, of two lots together, and of
none. Nothing's asked of it here; what a search asks is that its `may`
says of a note of some marks whether any may be one it's after
(`Chose.first_marks`). -/
class Notes (M : Type) (N : outParam Type) where
  note : M → N
  join : N → N → N
  none : N
  /-- What the arrows can stop at. -/
  Stop : Type := Empty
  /-- Which marks contribute a stop to the lines kept with each value. -/
  stopOf : M → Option Stop := fun _ => Option.none

/-- What's noted of items: of each mark, and at each slot what's noted
of its marks. -/
def Notes.ofItems [Notes M N] (kid : Nat → N) : List (M ⊕ Nat) → N
  | [] => Notes.none M
  | .inl m :: rest => Notes.join M (Notes.note m) (Notes.ofItems kid rest)
  | .inr k :: rest => Notes.join M (kid k) (Notes.ofItems kid rest)

/-- How many marks items come to: one each, and at each slot as many as
its marks. -/
def countItems (kid : Nat → Nat) : List (M ⊕ Nat) → Nat
  | [] => 0
  | .inl _ :: rest => 1 + countItems kid rest
  | .inr k :: rest => kid k + countItems kid rest

theorem countItems_expand (kid : Nat → List M) : ∀ items : List (M ⊕ Nat),
    countItems (fun k => (kid k).length) items = (expand kid items).length
  | [] => rfl
  | .inl _ :: rest => by simp [countItems, expand, countItems_expand kid rest]; omega
  | .inr _ :: rest => by simp [countItems, expand, countItems_expand kid rest]

theorem Placed.roomsAmong_marks : ∀ kids : List (Point × Placed M),
    (Placed.roomsAmong kids).map (·.1) = kids.flatMap fun k => k.2.rooms.map (·.1)
  | [] => rfl
  | (at_, kid) :: rest => by
    simp [Placed.roomsAmong, Placed.roomsAmong_marks rest, Function.comp_def]

theorem Box.placeEach_marks (places : Places) : ∀ (along : Pixels) (kids : List (Box M)),
    (∀ b ∈ kids, ∀ given, (b.place given).rooms.map (·.1) = b.marks) →
    ((Box.placeEach places along kids).flatMap fun k => k.2.rooms.map (·.1)) = Box.marksEach kids
  | _, [], _ => rfl
  | along, b :: rest, h => by
    simp [Box.placeEach, Box.marksEach, h b (by simp),
      Box.placeEach_marks places _ rest fun c hc => h c (by simp [hc])]

/-- What's placed has the box's marks, in their order. -/
theorem Box.place_marks (b : Box M) : ∀ given : Extent, (b.place given).rooms.map (·.1) = b.marks := by
  induction b using Box.induct with
  | leaf asks draw => intro given; rfl
  | row align gap kids ih =>
    intro given
    cases align <;>
      simp only [Box.place, Placed.grouped, Placed.rooms, Placed.roomsAmong_marks, Box.marks,
        Box.placeEach_marks _ _ kids ih]
  | rowTop gap before on after ihb iho iha =>
    intro given
    simp only [Box.place, Placed.grouped, Placed.rooms, Placed.roomsAmong_marks, Box.marks, List.flatMap_append,
      List.flatMap_cons, Box.placeEach_marks _ _ before ihb, Box.placeEach_marks _ _ after iha, iho,
      List.append_assoc]
  | column gap above on below iha iho ihb =>
    intro given
    simp only [Box.place, Placed.grouped, Placed.rooms, Placed.roomsAmong_marks, Box.marks, List.flatMap_append,
      List.flatMap_cons, Box.placeEach_marks _ _ above iha, Box.placeEach_marks _ _ below ihb, iho,
      List.append_assoc]
  | layers kids ih =>
    intro given
    simp only [Box.place, Placed.grouped, Placed.rooms, Placed.roomsAmong_marks, Box.marks,
      Box.placeEach_marks _ _ kids ih]
  | pad left top right bottom inner ih =>
    intro given
    simp [Box.place, Placed.grouped, Placed.rooms, Placed.roomsAmong_marks, Box.marks, ih]
  | center inner ih =>
    intro given
    simp [Box.place, Placed.grouped, Placed.rooms, Placed.roomsAmong_marks, Box.marks, ih]
  | flow gap lineGap kids ih =>
    intro given
    simp only [Box.place, Placed.grouped, Placed.rooms, Placed.roomsAmong_marks, Box.marks,
      Box.placeEach_marks _ _ kids ih]
  | either preferred last ihp ihl =>
    intro given
    cases preferred with
    | nil => simpa only [Box.place, Box.marks] using ihl given
    | cons first rest => simpa only [Box.place, Box.marks] using ihp first (by simp) given
  | marked mark inner whole ih => intro given; simp [Box.place, Placed.rooms, Box.marks, ih]
  | slot i asks least margin => intro given; rfl

end Deui.Boxes
