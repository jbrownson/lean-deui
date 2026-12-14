import Deui.Box

/-!
A value's own boxes, with slots for the values inside it. A slot says
what its kid asks for and the least it can come to, so its own boxes can
be sized, chosen and placed without walking into the kid's: what a kid
is, chosen for a room or placed in one, is asked of it there (`chooseBy`,
`placeBy`), and whoever answers may answer from what it has kept.

`Box.fill` puts the kids' boxes in the slots. The laws here say a walk
that asks gives what plain choosing and placing give of the boxes filled
(`chooseBy_fill`, `placeBy_fill`), where each slot says its kid's sizes
truly and each answer is the kid's own.
-/

namespace Deui.Boxes

variable {M : Type}

/-! ## Filling -/

mutual
/-- A box with others' boxes in its slots: each slot `kid` has a box
for. -/
def Box.fill (kid : Nat → Option (Box M)) : Box M → Box M
  | .leaf asks draw => .leaf asks draw
  | .row align gap kids => .row align gap (Box.fillEach kid kids)
  | .rowTop gap before on after => .rowTop gap (Box.fillEach kid before) (on.fill kid) (Box.fillEach kid after)
  | .column gap above on below => .column gap (Box.fillEach kid above) (on.fill kid) (Box.fillEach kid below)
  | .layers kids => .layers (Box.fillEach kid kids)
  | .pad left top right bottom inner => .pad left top right bottom (inner.fill kid)
  | .center inner => .center (inner.fill kid)
  | .flow gap lineGap kids => .flow gap lineGap (Box.fillEach kid kids)
  | .either preferred last => .either (Box.fillEach kid preferred) (last.fill kid)
  | .marked mark inner given => .marked mark (inner.fill kid) given
  | .slot i asks least margin => (kid i).getD (.slot i asks least margin)

def Box.fillEach (kid : Nat → Option (Box M)) : List (Box M) → List (Box M)
  | [] => []
  | b :: rest => b.fill kid :: Box.fillEach kid rest
end

theorem Box.fillEach_eq (kid : Nat → Option (Box M)) : ∀ bs : List (Box M), Box.fillEach kid bs = bs.map (Box.fill kid)
  | [] => rfl
  | b :: rest => by simp [Box.fillEach, Box.fillEach_eq kid rest]

/-- A slot as it's written: which kid, what it asks for, its least
width, and its ribbon margin. -/
abbrev Slot : Type := Nat × Extent × Pixels × Option Pixels

mutual
/-- A box's slots, in the order the boxes are in. -/
def Box.slots : Box M → List Slot
  | .leaf _ _ => []
  | .row _ _ kids => Box.slotsEach kids
  | .rowTop _ before on after => Box.slotsEach before ++ on.slots ++ Box.slotsEach after
  | .column _ above on below => Box.slotsEach above ++ on.slots ++ Box.slotsEach below
  | .layers kids => Box.slotsEach kids
  | .pad _ _ _ _ inner => inner.slots
  | .center inner => inner.slots
  | .flow _ _ kids => Box.slotsEach kids
  | .either preferred last => Box.slotsEach preferred ++ last.slots
  | .marked _ inner _ => inner.slots
  | .slot i asks least margin => [(i, asks, least, margin)]

def Box.slotsEach : List (Box M) → List Slot
  | [] => []
  | b :: rest => b.slots ++ Box.slotsEach rest
end

theorem Box.mem_slotsEach (s : Slot) : ∀ bs : List (Box M), s ∈ Box.slotsEach bs ↔ ∃ b ∈ bs, s ∈ b.slots
  | [] => by simp [Box.slotsEach]
  | b :: rest => by simp [Box.slotsEach, Box.mem_slotsEach s rest]

/-- Something holds of every slot of a box. -/
def Box.Every (R : Slot → Prop) (b : Box M) : Prop := ∀ s ∈ b.slots, R s

section every
variable {R : Slot → Prop}

theorem Box.every_leaf (asks : Extent) (draw : Extent → List Shape) : (Box.leaf asks draw : Box M).Every R := by
  simp [Box.Every, Box.slots]

theorem Box.every_row {align : Align} {gap : Pixels} {kids : List (Box M)} :
    (Box.row align gap kids).Every R ↔ ∀ k ∈ kids, k.Every R := by
  simp only [Box.Every, Box.slots, Box.mem_slotsEach]
  exact ⟨fun h k hk s hs => h s ⟨k, hk, hs⟩, fun h s ⟨k, hk, hs⟩ => h k hk s hs⟩

theorem Box.every_layers {kids : List (Box M)} : (Box.layers kids).Every R ↔ ∀ k ∈ kids, k.Every R := by
  simp only [Box.Every, Box.slots, Box.mem_slotsEach]
  exact ⟨fun h k hk s hs => h s ⟨k, hk, hs⟩, fun h s ⟨k, hk, hs⟩ => h k hk s hs⟩

theorem Box.every_flow {gap lineGap : Pixels} {kids : List (Box M)} :
    (Box.flow gap lineGap kids).Every R ↔ ∀ k ∈ kids, k.Every R := by
  simp only [Box.Every, Box.slots, Box.mem_slotsEach]
  exact ⟨fun h k hk s hs => h s ⟨k, hk, hs⟩, fun h s ⟨k, hk, hs⟩ => h k hk s hs⟩

theorem Box.every_rowTop {gap : Pixels} {before : List (Box M)} {on : Box M} {after : List (Box M)} :
    (Box.rowTop gap before on after).Every R ↔ (∀ k ∈ before, k.Every R) ∧ on.Every R ∧ ∀ k ∈ after, k.Every R := by
  simp only [Box.Every, Box.slots, List.mem_append, Box.mem_slotsEach]
  constructor
  · intro h
    exact ⟨fun k hk s hs => h s (.inl (.inl ⟨k, hk, hs⟩)), fun s hs => h s (.inl (.inr hs)),
      fun k hk s hs => h s (.inr ⟨k, hk, hs⟩)⟩
  · rintro ⟨hb, ho, ha⟩ s ((⟨k, hk, hs⟩ | hs) | ⟨k, hk, hs⟩)
    · exact hb k hk s hs
    · exact ho s hs
    · exact ha k hk s hs

theorem Box.every_column {gap : Pixels} {above : List (Box M)} {on : Box M} {below : List (Box M)} :
    (Box.column gap above on below).Every R ↔ (∀ k ∈ above, k.Every R) ∧ on.Every R ∧ ∀ k ∈ below, k.Every R := by
  simp only [Box.Every, Box.slots, List.mem_append, Box.mem_slotsEach]
  constructor
  · intro h
    exact ⟨fun k hk s hs => h s (.inl (.inl ⟨k, hk, hs⟩)), fun s hs => h s (.inl (.inr hs)),
      fun k hk s hs => h s (.inr ⟨k, hk, hs⟩)⟩
  · rintro ⟨hb, ho, ha⟩ s ((⟨k, hk, hs⟩ | hs) | ⟨k, hk, hs⟩)
    · exact hb k hk s hs
    · exact ho s hs
    · exact ha k hk s hs

theorem Box.every_pad {left top right bottom : Pixels} {inner : Box M} :
    (Box.pad left top right bottom inner).Every R ↔ inner.Every R := by
  simp [Box.Every, Box.slots]

theorem Box.every_center {inner : Box M} :
    (Box.center inner).Every R ↔ inner.Every R := by
  simp [Box.Every, Box.slots]

theorem Box.every_marked {mark : M} {inner : Box M} {given : Bool} :
    (Box.marked mark inner given).Every R ↔ inner.Every R := by
  simp [Box.Every, Box.slots]

theorem Box.every_either {preferred : List (Box M)} {last : Box M} :
    (Box.either preferred last).Every R ↔ (∀ k ∈ preferred, k.Every R) ∧ last.Every R := by
  simp only [Box.Every, Box.slots, List.mem_append, Box.mem_slotsEach]
  constructor
  · intro h
    exact ⟨fun k hk s hs => h s (.inl ⟨k, hk, hs⟩), fun s hs => h s (.inr hs)⟩
  · rintro ⟨hp, hl⟩ s (⟨k, hk, hs⟩ | hs)
    · exact hp k hk s hs
    · exact hl s hs

theorem Box.every_slot {i : Nat} {asks : Extent} {least : Pixels} {margin : Option Pixels} :
    (Box.slot i asks least margin : Box M).Every R ↔ R (i, asks, least, margin) := by
  simp [Box.Every, Box.slots]

theorem Box.Every.imp {R' : Slot → Prop} {b : Box M} (h : b.Every R) (to : ∀ s, R s → R' s) : b.Every R' :=
  fun s hs => to s (h s hs)

end every

/-- Each slot of a box has a box to go in it, which asks for what the
slot says. -/
def Box.Asks (kid : Nat → Option (Box M)) (b : Box M) : Prop :=
  b.Every fun s => ∃ k, kid s.1 = some k ∧ k.natural = s.2.1

/-- Each slot of a box has a box to go in it, which asks for what the
slot says, can come to the least width it says, and has the margin it says. -/
def Box.Stands (kid : Nat → Option (Box M)) (b : Box M) : Prop :=
  b.Every fun s => ∃ k, kid s.1 = some k ∧ k.natural = s.2.1 ∧ k.least = s.2.2.1 ∧ k.margin = s.2.2.2

theorem Box.Stands.asks {kid : Nat → Option (Box M)} {b : Box M} (h : b.Stands kid) : b.Asks kid :=
  h.imp fun _ ⟨k, hk, hn, _, _⟩ => ⟨k, hk, hn⟩

/-! ## Laws: a box filled is the size it was -/

theorem Box.fillEach_congr (kid kid' : Nat → Option (Box M)) : ∀ bs : List (Box M),
    (∀ b ∈ bs, b.fill kid' = b.fill kid) → Box.fillEach kid' bs = Box.fillEach kid bs
  | [], _ => rfl
  | b :: rest, h => by
    simp [Box.fillEach, h b (by simp), Box.fillEach_congr kid kid' rest (fun c hc => h c (by simp [hc]))]

/-- Filling looks only at the slots a box has. -/
theorem Box.fill_congr (kid kid' : Nat → Option (Box M)) (b : Box M) :
    b.Every (fun s => kid' s.1 = kid s.1) → b.fill kid' = b.fill kid := by
  induction b using Box.induct with
  | leaf asks draw => intro _; simp [Box.fill]
  | row align gap kids ih =>
    intro h; rw [Box.every_row] at h
    simp [Box.fill, Box.fillEach_congr kid kid' kids (fun b hb => ih b hb (h b hb))]
  | rowTop gap before on after ihb iho iha =>
    intro h; rw [Box.every_rowTop] at h
    simp [Box.fill, Box.fillEach_congr kid kid' before (fun b hb => ihb b hb (h.1 b hb)), iho h.2.1,
      Box.fillEach_congr kid kid' after (fun b hb => iha b hb (h.2.2 b hb))]
  | column gap above on below iha iho ihb =>
    intro h; rw [Box.every_column] at h
    simp [Box.fill, Box.fillEach_congr kid kid' above (fun b hb => iha b hb (h.1 b hb)), iho h.2.1,
      Box.fillEach_congr kid kid' below (fun b hb => ihb b hb (h.2.2 b hb))]
  | layers kids ih =>
    intro h; rw [Box.every_layers] at h
    simp [Box.fill, Box.fillEach_congr kid kid' kids (fun b hb => ih b hb (h b hb))]
  | pad left top right bottom inner ih => intro h; rw [Box.every_pad] at h; simp [Box.fill, ih h]
  | center inner ih => intro h; rw [Box.every_center] at h; simp [Box.fill, ih h]
  | flow gap lineGap kids ih =>
    intro h; rw [Box.every_flow] at h
    simp [Box.fill, Box.fillEach_congr kid kid' kids (fun b hb => ih b hb (h b hb))]
  | either preferred last ihp ihl =>
    intro h; rw [Box.every_either] at h
    simp [Box.fill, Box.fillEach_congr kid kid' preferred (fun b hb => ihp b hb (h.1 b hb)), ihl h.2]
  | marked mark inner given ih => intro h; rw [Box.every_marked] at h; simp [Box.fill, ih h]
  | slot i asks least margin => intro h; rw [Box.every_slot] at h; simp only [Box.fill]; rw [h]

theorem Box.fillEach_naturals (kid : Nat → Option (Box M)) : ∀ bs : List (Box M),
    (∀ b ∈ bs, (b.fill kid).natural = b.natural) → Box.naturals (Box.fillEach kid bs) = Box.naturals bs
  | [], _ => rfl
  | b :: rest, h => by
    simp [Box.fillEach, Box.naturals, h b (by simp), Box.fillEach_naturals kid rest (fun c hc => h c (by simp [hc]))]

/-- A box filled asks for what it asked: each slot said what its kid
asks for. -/
theorem Box.fill_natural (kid : Nat → Option (Box M)) (b : Box M) : b.Asks kid → (b.fill kid).natural = b.natural := by
  induction b using Box.induct with
  | leaf asks draw => intro _; simp [Box.fill]
  | row align gap kids ih =>
    intro h; rw [Box.Asks, Box.every_row] at h
    simp [Box.fill, Box.natural, Box.fillEach_naturals kid kids (fun b hb => ih b hb (h b hb))]
  | rowTop gap before on after ihb iho iha =>
    intro h; rw [Box.Asks, Box.every_rowTop] at h
    simp [Box.fill, Box.natural, Box.fillEach_naturals kid before (fun b hb => ihb b hb (h.1 b hb)), iho h.2.1,
      Box.fillEach_naturals kid after (fun b hb => iha b hb (h.2.2 b hb))]
  | column gap above on below iha iho ihb =>
    intro h; rw [Box.Asks, Box.every_column] at h
    simp [Box.fill, Box.natural, Box.fillEach_naturals kid above (fun b hb => iha b hb (h.1 b hb)), iho h.2.1,
      Box.fillEach_naturals kid below (fun b hb => ihb b hb (h.2.2 b hb))]
  | layers kids ih =>
    intro h; rw [Box.Asks, Box.every_layers] at h
    simp [Box.fill, Box.natural, Box.fillEach_naturals kid kids (fun b hb => ih b hb (h b hb))]
  | pad left top right bottom inner ih =>
    intro h; rw [Box.Asks, Box.every_pad] at h; simp [Box.fill, Box.natural, ih h]
  | center inner ih =>
    intro h; rw [Box.Asks, Box.every_center] at h; simp [Box.fill, Box.natural, ih h]
  | flow gap lineGap kids ih =>
    intro h; rw [Box.Asks, Box.every_flow] at h
    simp [Box.fill, Box.natural, Box.fillEach_naturals kid kids (fun b hb => ih b hb (h b hb))]
  | either preferred last ihp ihl =>
    intro h; rw [Box.Asks, Box.every_either] at h
    cases preferred with
    | nil => simp [Box.fill, Box.fillEach, Box.natural, ihl h.2]
    | cons first rest => simp [Box.fill, Box.fillEach, Box.natural, ihp first (by simp) (h.1 first (by simp))]
  | marked mark inner given ih =>
    intro h; rw [Box.Asks, Box.every_marked] at h; simp [Box.fill, Box.natural, ih h]
  | slot i asks least margin =>
    intro h; rw [Box.Asks, Box.every_slot] at h
    obtain ⟨k, hk, hn⟩ := h
    simp [Box.fill, hk, hn, Box.natural]

theorem Box.fillEach_widths (kid : Nat → Option (Box M)) (bs : List (Box M)) (h : ∀ b ∈ bs, b.Asks kid) :
    Box.widths (Box.fillEach kid bs) = Box.widths bs := by
  rw [← Box.widths_eq, ← Box.widths_eq, Box.fillEach_naturals kid bs (fun b hb => b.fill_natural kid (h b hb))]

theorem Box.fillEach_leasts (kid : Nat → Option (Box M)) : ∀ bs : List (Box M),
    (∀ b ∈ bs, (b.fill kid).least = b.least) → Box.leasts (Box.fillEach kid bs) = Box.leasts bs
  | [], _ => rfl
  | b :: rest, h => by
    simp [Box.fillEach, Box.leasts, h b (by simp), Box.fillEach_leasts kid rest (fun c hc => h c (by simp [hc]))]

theorem Box.fillEach_leastOf (kid : Nat → Option (Box M)) : ∀ bs : List (Box M),
    (∀ b ∈ bs, (b.fill kid).least = b.least) → Box.leastOf (Box.fillEach kid bs) = Box.leastOf bs
  | [], _ => rfl
  | b :: rest, h => by
    simp [Box.fillEach, Box.leastOf, h b (by simp), Box.fillEach_leastOf kid rest (fun c hc => h c (by simp [hc]))]

theorem Box.fillEach_narrowest (kid : Nat → Option (Box M)) (w : Pixels) : ∀ bs : List (Box M),
    (∀ b ∈ bs, (b.fill kid).natural = b.natural) → Box.narrowest (Box.fillEach kid bs) w = Box.narrowest bs w
  | [], _ => rfl
  | b :: rest, h => by
    simp [Box.fillEach, Box.narrowest, h b (by simp),
      Box.fillEach_narrowest kid w rest (fun c hc => h c (by simp [hc]))]

/-- A box filled can come to the least width it could: each slot said
its kid's. -/
theorem Box.fill_least (kid : Nat → Option (Box M)) (b : Box M) : b.Stands kid → (b.fill kid).least = b.least := by
  induction b using Box.induct with
  | leaf asks draw => intro _; simp [Box.fill]
  | row align gap kids ih =>
    intro h; rw [Box.Stands, Box.every_row] at h
    simp [Box.fill, Box.least, Box.fillEach_leasts kid kids (fun b hb => ih b hb (h b hb))]
  | rowTop gap before on after ihb iho iha =>
    intro h; rw [Box.Stands, Box.every_rowTop] at h
    simp [Box.fill, Box.least, Box.fillEach_leasts kid before (fun b hb => ihb b hb (h.1 b hb)), iho h.2.1,
      Box.fillEach_leasts kid after (fun b hb => iha b hb (h.2.2 b hb))]
  | column gap above on below iha iho ihb =>
    intro h; rw [Box.Stands, Box.every_column] at h
    simp [Box.fill, Box.least, Box.fillEach_leastOf kid above (fun b hb => iha b hb (h.1 b hb)), iho h.2.1,
      Box.fillEach_leastOf kid below (fun b hb => ihb b hb (h.2.2 b hb))]
  | layers kids ih =>
    intro h; rw [Box.Stands, Box.every_layers] at h
    simp [Box.fill, Box.least, Box.fillEach_leastOf kid kids (fun b hb => ih b hb (h b hb))]
  | pad left top right bottom inner ih =>
    intro h; rw [Box.Stands, Box.every_pad] at h; simp [Box.fill, Box.least, ih h]
  | center inner ih =>
    intro h; rw [Box.Stands, Box.every_center] at h; simp [Box.fill, Box.least, ih h]
  | flow gap lineGap kids ih =>
    intro h; rw [Box.Stands, Box.every_flow] at h
    simp [Box.fill, Box.least, Box.fillEach_leastOf kid kids (fun b hb => ih b hb (h b hb))]
  | either preferred last ihp ihl =>
    intro h; rw [Box.Stands, Box.every_either] at h
    simp [Box.fill, Box.least, ihl h.2,
      Box.fillEach_narrowest kid _ preferred (fun b hb => b.fill_natural kid (Box.Stands.asks (h.1 b hb)))]
  | marked mark inner given ih =>
    intro h; rw [Box.Stands, Box.every_marked] at h; simp [Box.fill, Box.least, ih h]
  | slot i asks least margin =>
    intro h; rw [Box.Stands, Box.every_slot] at h
    obtain ⟨k, hk, hn, hl, _⟩ := h
    have := k.least_le_natural
    simp only at hn hl
    simp only [Box.fill, hk, Option.getD_some, Box.least]
    rw [← hn, ← hl]; px_omega

theorem Box.fillEach_marginOf (kid : Nat → Option (Box M)) : ∀ bs : List (Box M),
    (∀ b ∈ bs, (b.fill kid).margin = b.margin) → Box.marginOf (Box.fillEach kid bs) = Box.marginOf bs
  | [], _ => rfl
  | b :: rest, h => by
    simp [Box.fillEach, Box.marginOf, h b (by simp), Box.fillEach_marginOf kid rest (fun c hc => h c (by simp [hc]))]

theorem Box.fillEach_sumLeasts (kid : Nat → Option (Box M)) : ∀ bs : List (Box M),
    (∀ b ∈ bs, (b.fill kid).least = b.least) → Box.sumLeasts (Box.fillEach kid bs) = Box.sumLeasts bs
  | [], _ => rfl
  | b :: rest, hl => by
    simp [Box.fillEach, Box.sumLeasts, hl b (by simp),
      Box.fillEach_sumLeasts kid rest (fun c hc => hl c (by simp [hc]))]

theorem Box.fillEach_sumWidths (kid : Nat → Option (Box M)) : ∀ bs : List (Box M),
    (∀ b ∈ bs, (b.fill kid).natural = b.natural) → Box.sumWidths (Box.fillEach kid bs) = Box.sumWidths bs
  | [], _ => rfl
  | b :: rest, hn => by
    simp [Box.fillEach, Box.sumWidths, hn b (by simp),
      Box.fillEach_sumWidths kid rest (fun c hc => hn c (by simp [hc]))]

theorem Box.gaps_length (gap : Pixels) : ∀ (a b : List (Box M)), a.length = b.length →
    Box.gaps gap a = Box.gaps gap b
  | [], [], _ => rfl
  | [_], [_], _ => rfl
  | _ :: c1 :: r1, _ :: c2 :: r2, h => by
    simp only [Box.gaps, Box.gaps_length gap (c1 :: r1) (c2 :: r2) (by simpa using h)]

theorem Box.fillEach_gaps (kid : Nat → Option (Box M)) (gap : Pixels) (bs : List (Box M)) :
    Box.gaps gap (Box.fillEach kid bs) = Box.gaps gap bs :=
  Box.gaps_length gap _ _ (by simp [Box.fillEach_eq])

theorem Box.fillEach_marginAlong (kid : Nat → Option (Box M)) : ∀ bs : List (Box M),
    (∀ b ∈ bs, (b.fill kid).natural = b.natural) →
    (∀ b ∈ bs, (b.fill kid).least = b.least) →
    (∀ b ∈ bs, (b.fill kid).margin = b.margin) →
    Box.marginAlong (Box.fillEach kid bs) = Box.marginAlong bs
  | [], _, _, _ => rfl
  | b :: rest, hn, hl, hm => by
    simp [Box.fillEach, Box.marginAlong, hn b (by simp), hm b (by simp),
      Box.fillEach_sumLeasts kid rest (fun c hc => hl c (by simp [hc])),
      Box.fillEach_marginAlong kid rest (fun c hc => hn c (by simp [hc]))
        (fun c hc => hl c (by simp [hc])) (fun c hc => hm c (by simp [hc]))]

/-- A box filled has the ribbon margin it says: each slot said its kid's. -/
theorem Box.fill_margin (kid : Nat → Option (Box M)) (b : Box M) : b.Stands kid → (b.fill kid).margin = b.margin := by
  induction b using Box.induct with
  | leaf asks draw => intro _; simp [Box.fill]
  | row align gap kids ih =>
    intro h; rw [Box.Stands, Box.every_row] at h
    have hn : ∀ b ∈ kids, (b.fill kid).natural = b.natural := fun b hb => b.fill_natural kid (Box.Stands.asks (h b hb))
    have hl : ∀ b ∈ kids, (b.fill kid).least = b.least := fun b hb => b.fill_least kid (h b hb)
    simp [Box.fill, Box.margin, Box.fillEach_gaps kid gap kids,
      Box.fillEach_marginAlong kid kids hn hl (fun b hb => ih b hb (h b hb))]
  | rowTop gap before on after ihb iho iha =>
    intro h; rw [Box.Stands, Box.every_rowTop] at h
    have hnb : ∀ b ∈ before, (b.fill kid).natural = b.natural := fun b hb => b.fill_natural kid (Box.Stands.asks (h.1 b hb))
    have hlb : ∀ b ∈ before, (b.fill kid).least = b.least := fun b hb => b.fill_least kid (h.1 b hb)
    have hno : (on.fill kid).natural = on.natural := on.fill_natural kid (Box.Stands.asks h.2.1)
    have hlo : (on.fill kid).least = on.least := on.fill_least kid h.2.1
    have hna : ∀ b ∈ after, (b.fill kid).natural = b.natural := fun b hb => b.fill_natural kid (Box.Stands.asks (h.2.2 b hb))
    have hla : ∀ b ∈ after, (b.fill kid).least = b.least := fun b hb => b.fill_least kid (h.2.2 b hb)
    have hgaps : Box.gaps gap (Box.fillEach kid before ++ on.fill kid :: Box.fillEach kid after) =
        Box.gaps gap (before ++ on :: after) :=
      Box.gaps_length gap _ _ (by simp [Box.fillEach_eq])
    simp [Box.fill, Box.margin, hgaps,
      Box.fillEach_sumLeasts kid after hla, Box.fillEach_sumWidths kid before hnb, hno, hlo, iho h.2.1,
      Box.fillEach_marginAlong kid before hnb hlb (fun b hb => ihb b hb (h.1 b hb)),
      Box.fillEach_marginAlong kid after hna hla (fun b hb => iha b hb (h.2.2 b hb))]
  | column gap above on below iha iho ihb =>
    intro h; rw [Box.Stands, Box.every_column] at h
    simp [Box.fill, Box.margin, Box.fillEach_marginOf kid above (fun b hb => iha b hb (h.1 b hb)), iho h.2.1,
      Box.fillEach_marginOf kid below (fun b hb => ihb b hb (h.2.2 b hb))]
  | layers kids ih =>
    intro h; rw [Box.Stands, Box.every_layers] at h
    simp [Box.fill, Box.margin, Box.fillEach_marginOf kid kids (fun b hb => ih b hb (h b hb))]
  | pad left top right bottom inner ih =>
    intro h; rw [Box.Stands, Box.every_pad] at h; simp [Box.fill, Box.margin, ih h]
  | center inner ih =>
    intro h; rw [Box.Stands, Box.every_center] at h; simp [Box.fill, Box.margin, ih h]
  | flow gap lineGap kids ih =>
    intro h; rw [Box.Stands, Box.every_flow] at h
    simp [Box.fill, Box.margin, Box.fillEach_marginOf kid kids (fun b hb => ih b hb (h b hb))]
  | either preferred last ihp ihl =>
    intro h; rw [Box.Stands, Box.every_either] at h
    simp [Box.fill, Box.margin, ihl h.2]
  | marked mark inner given ih =>
    intro h; rw [Box.Stands, Box.every_marked] at h; simp [Box.fill, Box.margin, ih h]
  | slot i asks least margin =>
    intro h; rw [Box.Stands, Box.every_slot] at h
    obtain ⟨k, hk, hn, hl, hm⟩ := h
    simp only at hn hl hm
    simp only [Box.fill, hk, Option.getD_some, Box.margin]
    split
    · exact hm
    · cases hm0 : margin with
      | none =>
        rw [hm0] at hm
        have hle := k.settled_least (k.margin_none_settled hm)
        rw [hn, hl] at hle
        contradiction
      | some v =>
        rw [hm0] at hm
        simp only [optMax, hm]; congr 1

/-! ## What's been asked -/

/-- What a walk of a value's own boxes has asked of its kids: for each
slot it came to, which kid, and what that gave, the last first. -/
structure Asked (C : Type) where
  kids : List (Nat × C)
  count : Nat
  counted : count = kids.length

namespace Asked

variable {C : Type}

def none : Asked C := ⟨[], 0, rfl⟩

/-- One more asked: it's the `count`th. -/
def push (st : Asked C) (i : Nat) (c : C) : Asked C := ⟨(i, c) :: st.kids, st.count + 1, by simp [st.counted]⟩

/-- What was asked `k`th. -/
def at_ (st : Asked C) (k : Nat) : Option (Nat × C) := st.kids.reverse[k]?

/-- Everything asked in one is asked in another, at the same place. -/
def le (st st' : Asked C) : Prop := ∀ k x, st.at_ k = some x → st'.at_ k = some x

theorem le_refl (st : Asked C) : st.le st := fun _ _ h => h

theorem le_trans {a b c : Asked C} (h : a.le b) (h' : b.le c) : a.le c := fun k x hx => h' k x (h k x hx)

theorem at_lt {st : Asked C} {k : Nat} {x : Nat × C} (h : st.at_ k = some x) : k < st.count := by
  have := (List.getElem?_eq_some_iff.mp h).1
  simpa [st.counted] using this

theorem at_push_count (st : Asked C) (i : Nat) (c : C) : (st.push i c).at_ st.count = some (i, c) := by
  simp [at_, push, st.counted]

theorem le_push (st : Asked C) (i : Nat) (c : C) : st.le (st.push i c) := by
  intro k x h
  have lt := at_lt h
  simp only [at_, push, List.reverse_cons] at h ⊢
  rw [List.getElem?_append_left (by simpa [st.counted] using lt)]
  exact h

end Asked

/-! ## Choosing, asking the kids -/

section choosing

variable {C : Type} (extent : C → Extent) (kid : Nat → Pixels → Pixels → C)

mutual
/-- A value's own boxes with their choices made for the room there is,
as `Box.choose` makes them, each slot's kid asked for itself as chosen
for the room the slot is given: `kid` answers, and `extent` says what
room an answer takes. A kid that fits is asked for itself as it asks to
be, whatever the room, so it's asked the same however the room around it
changes. A slot is left a slot, with what its kid came to and where
among `Asked` the answer is. What's asked for a form that isn't taken is
dropped. -/
def Box.chooseBy (room ribbon : Pixels) : Box M → Asked C → Box M × Asked C
  | .leaf asks draw, st => (.leaf asks draw, st)
  | .row align gap kids, st =>
    let made := Box.chooseAlongBy ribbon (room - spaced gap (Box.leasts kids)) kids st
    (.row align gap made.1.1, made.2)
  | .rowTop gap before on after, st =>
    let spare := room - spaced gap (Box.leasts before ++ on.least :: Box.leasts after)
    let a := Box.chooseAlongBy ribbon spare before st
    let b := on.chooseBy (on.least + a.1.2) ribbon a.2
    let c := Box.chooseAlongBy ribbon (on.least + a.1.2 - b.1.natural.width) after b.2
    (.rowTop gap a.1.1 b.1 c.1.1, c.2)
  | .column gap above on below, st =>
    let a := Box.chooseEachBy room ribbon above st
    let b := on.chooseBy room ribbon a.2
    let c := Box.chooseEachBy room ribbon below b.2
    (.column gap a.1 b.1 c.1, c.2)
  | .layers kids, st =>
    let a := Box.chooseEachBy room ribbon kids st
    (.layers a.1, a.2)
  | .pad left top right bottom inner, st =>
    let a := inner.chooseBy (room - left - right) ribbon st
    (.pad left top right bottom a.1, a.2)
  | .center inner, st =>
    let a := inner.chooseBy room ribbon st
    (.center a.1, a.2)
  | .flow gap lineGap kids, st =>
    let a := Box.chooseEachBy room ribbon kids st
    (Box.lines gap lineGap (Box.broken gap (min room ribbon) a.1 [] 0), a.2)
  | .either preferred last, st =>
    match Box.firstFitBy (min room ribbon) preferred st with
    | some made => made
    | none =>
      let made := last.chooseBy room ribbon st
      match Box.firstFitBy made.1.natural.width preferred st with
      | some first => first
      | none => made
  | .marked mark inner given, st =>
    let a := inner.chooseBy room ribbon st
    (.marked mark a.1 given, a.2)
  | .slot i asks _ margin, st =>
    let c :=
      if asks.width ≤ min room ribbon then kid i asks.width asks.width
      else match margin with
        | none => kid i asks.width asks.width
        | some m => kid i (min room (ribbon + m)) ribbon
    (.slot st.count (extent c) (extent c).width none, st.push i c)

/-- Each of some boxes chosen for the same room. -/
def Box.chooseEachBy (room ribbon : Pixels) : List (Box M) → Asked C → List (Box M) × Asked C
  | [], st => ([], st)
  | b :: rest, st =>
    let a := b.chooseBy room ribbon st
    let more := Box.chooseEachBy room ribbon rest a.2
    (a.1 :: more.1, more.2)

/-- A row's boxes chosen one after another, as `Box.chooseAlong` does. -/
def Box.chooseAlongBy (ribbon : Pixels) : Pixels → List (Box M) → Asked C → (List (Box M) × Pixels) × Asked C
  | spare, [], st => (([], spare), st)
  | spare, b :: rest, st =>
    let made := b.chooseBy (b.least + spare) ribbon st
    let more := Box.chooseAlongBy ribbon (b.least + spare - made.1.natural.width) rest made.2
    ((made.1 :: more.1.1, more.1.2), more.2)

/-- The first of some forms that asks for no more than a width, as it
asks to be: chosen for the room it asks for, which leaves every choice in
it its first. -/
def Box.firstFitBy (width : Pixels) : List (Box M) → Asked C → Option (Box M × Asked C)
  | [], _ => Option.none
  | b :: rest, st =>
    if b.natural.width ≤ width then some (b.chooseBy b.natural.width b.natural.width st)
    else Box.firstFitBy width rest st
end

end choosing

/-! ## Laws: lines of boxes, filled -/

theorem Box.broken_all (Q : Box M → Prop) (gap across : Pixels) : ∀ (bs line : List (Box M)) (used : Pixels),
    (∀ b ∈ bs, Q b) → (∀ b ∈ line, Q b) → ∀ l ∈ Box.broken gap across bs line used, ∀ b ∈ l, Q b
  | [], [], _, _, _ => by simp [Box.broken]
  | [], x :: line, _, _, hl => by
    simp only [Box.broken, List.mem_singleton]
    rintro l rfl b hb
    exact hl b (by simp at hb; simp; exact hb.symm)
  | b :: rest, [], _, hb, _ => by
    simp only [Box.broken]
    exact Box.broken_all Q gap across rest [b] _ (fun c hc => hb c (by simp [hc])) (fun c hc => hb c (by simp_all))
  | b :: rest, x :: line, used, hb, hl => by
    simp only [Box.broken]
    split
    · exact Box.broken_all Q gap across rest (b :: x :: line) _ (fun c hc => hb c (by simp [hc]))
        (fun c hc => by rcases List.mem_cons.mp hc with rfl | hc; exact hb _ (by simp); exact hl c hc)
    · intro l hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · intro c hc; exact hl c (by simp at hc; simp; exact hc.symm)
      · exact Box.broken_all Q gap across rest [b] _ (fun c hc => hb c (by simp [hc])) (fun c hc => hb c (by simp_all)) l hmem

theorem Box.lines_every (R : Slot → Prop) (gap lineGap : Pixels) : ∀ ls : List (List (Box M)),
    (∀ l ∈ ls, ∀ b ∈ l, b.Every R) → (Box.lines gap lineGap ls).Every R
  | [], _ => by simp only [Box.lines]; exact Box.every_row.mpr (by simp)
  | [line], h => by simp only [Box.lines]; exact Box.every_row.mpr (h line (by simp))
  | line :: l :: more, h => by
    simp only [Box.lines]
    refine Box.every_column.mpr ⟨by simp, Box.every_row.mpr (h line (by simp)), ?_⟩
    intro k hk
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hk
    exact Box.every_row.mpr (h l' (by simp_all))

theorem Box.lines_fill (kid : Nat → Option (Box M)) (gap lineGap : Pixels) : ∀ ls : List (List (Box M)),
    (Box.lines gap lineGap ls).fill kid = Box.lines gap lineGap (ls.map (List.map (Box.fill kid)))
  | [] => by simp [Box.lines, Box.fill, Box.fillEach]
  | [line] => by simp [Box.lines, Box.fill, Box.fillEach_eq]
  | line :: l :: more => by
    simp [Box.lines, Box.fill, Box.fillEach_eq, Function.comp_def]

/-- Boxes changed to others as wide break into the same lines. -/
theorem Box.broken_map (f : Box M → Box M) (gap across : Pixels) : ∀ (bs line : List (Box M)) (used : Pixels),
    (∀ b ∈ bs, (f b).natural.width = b.natural.width) →
    Box.broken gap across (bs.map f) (line.map f) used = (Box.broken gap across bs line used).map (List.map f)
  | [], [], _, _ => by simp [Box.broken]
  | [], x :: line, _, _ => by simp [Box.broken]
  | b :: rest, [], _, h => by
    simp only [List.map_cons, List.map_nil, Box.broken, h b (by simp)]
    exact Box.broken_map f gap across rest [b] _ (fun c hc => h c (by simp [hc]))
  | b :: rest, x :: line, used, h => by
    simp only [List.map_cons, Box.broken, h b (by simp)]
    split
    · exact Box.broken_map f gap across rest (b :: x :: line) _ (fun c hc => h c (by simp [hc]))
    · have := Box.broken_map f gap across rest [b] b.natural.width (fun c hc => h c (by simp [hc]))
      simp only [List.map_cons, List.map_nil] at this
      simp [this]

/-! ## Laws: choosing by asking gives what choosing gives -/

section laws

variable {C : Type} (extent : C → Extent) (kid : Nat → Pixels → Pixels → C) (full : C → Box M)

/-- The boxes that were asked for, by where among what's asked. -/
def Asked.fulls (st : Asked C) : Nat → Option (Box M) := fun k => (st.at_ k).map fun x => full x.2

/-- Boxes whose slots say truly what was asked there still do when more
has been asked, and filled are the same. -/
theorem Box.Asks.lift {st st' : Asked C} (le : st.le st') {b : Box M} (h : b.Asks (st.fulls full)) :
    b.Asks (st'.fulls full) ∧ b.fill (st'.fulls full) = b.fill (st.fulls full) := by
  have same : b.Every (fun s => st'.fulls full s.1 = st.fulls full s.1) := fun s hs => by
    obtain ⟨k, hk, _⟩ := h s hs
    simp only [Asked.fulls] at hk ⊢
    cases hx : st.at_ s.1 with
    | none => simp [hx] at hk
    | some x => rw [le _ _ hx]
  refine ⟨fun s hs => ?_, Box.fill_congr _ _ b same⟩
  obtain ⟨k, hk, hn⟩ := h s hs
  exact ⟨k, by rw [same s hs]; exact hk, hn⟩

theorem Box.Asks.liftEach {st st' : Asked C} (le : st.le st') : ∀ {bs : List (Box M)},
    (∀ b ∈ bs, b.Asks (st.fulls full)) →
    (∀ b ∈ bs, b.Asks (st'.fulls full)) ∧ Box.fillEach (st'.fulls full) bs = Box.fillEach (st.fulls full) bs
  | [], _ => ⟨by simp, rfl⟩
  | b :: rest, h => by
    have one := Box.Asks.lift full le (h b (by simp))
    have more := Box.Asks.liftEach le (bs := rest) (fun c hc => h c (by simp [hc]))
    refine ⟨fun c hc => ?_, by simp [Box.fillEach, one.2, more.2]⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact one.1
    · exact more.1 c hc

/-- What a walk made stands for a box: nothing asked before is lost, the
slots in it say truly what was asked there, and filled with that it's
the box. -/
def Made (st : Asked C) (r : Box M × Asked C) (plain : Box M) : Prop :=
  st.le r.2 ∧ r.1.Asks (r.2.fulls full) ∧ r.1.fill (r.2.fulls full) = plain

theorem Made.natural {st : Asked C} {r : Box M × Asked C} {plain : Box M} (h : Made full st r plain) :
    r.1.natural = plain.natural := by
  rw [← h.2.2, Box.fill_natural _ _ h.2.1]

variable (K : Nat → Option (Box M))

theorem Box.chooseEachBy_fill (room ribbon : Pixels) : ∀ bs : List (Box M),
    (∀ b ∈ bs, ∀ room ribbon st, Made full st (b.chooseBy extent kid room ribbon st) ((b.fill K).choose room ribbon)) →
    ∀ st, st.le (Box.chooseEachBy extent kid room ribbon bs st).2 ∧
      (∀ b ∈ (Box.chooseEachBy extent kid room ribbon bs st).1,
        b.Asks ((Box.chooseEachBy extent kid room ribbon bs st).2.fulls full)) ∧
      Box.fillEach ((Box.chooseEachBy extent kid room ribbon bs st).2.fulls full)
        (Box.chooseEachBy extent kid room ribbon bs st).1 = Box.chooseEach room ribbon (Box.fillEach K bs)
  | [], _, st => by simp [Box.chooseEachBy, Box.fillEach, Box.chooseEach, Asked.le_refl]
  | b :: rest, h, st => by
    have one := h b (by simp) room ribbon st
    have more := Box.chooseEachBy_fill room ribbon rest (fun c hc => h c (by simp [hc]))
      (b.chooseBy extent kid room ribbon st).2
    have up := Box.Asks.lift full more.1 one.2.1
    simp only [Box.chooseEachBy, Box.fillEach, Box.chooseEach]
    refine ⟨Asked.le_trans one.1 more.1, ?_, by rw [up.2, one.2.2, more.2.2]⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact up.1
    · exact more.2.1 c hc

theorem Box.chooseAlongBy_fill (ribbon : Pixels) : ∀ bs : List (Box M),
    (∀ b ∈ bs, ∀ room ribbon st, Made full st (b.chooseBy extent kid room ribbon st) ((b.fill K).choose room ribbon)) →
    (∀ b ∈ bs, (b.fill K).least = b.least) →
    ∀ spare st, st.le (Box.chooseAlongBy extent kid ribbon spare bs st).2 ∧
      (∀ b ∈ (Box.chooseAlongBy extent kid ribbon spare bs st).1.1,
        b.Asks ((Box.chooseAlongBy extent kid ribbon spare bs st).2.fulls full)) ∧
      Box.fillEach ((Box.chooseAlongBy extent kid ribbon spare bs st).2.fulls full)
        (Box.chooseAlongBy extent kid ribbon spare bs st).1.1 = (Box.chooseAlong ribbon spare (Box.fillEach K bs)).1 ∧
      (Box.chooseAlongBy extent kid ribbon spare bs st).1.2 = (Box.chooseAlong ribbon spare (Box.fillEach K bs)).2
  | [], _, _, spare, st => by simp [Box.chooseAlongBy, Box.fillEach, Box.chooseAlong, Asked.le_refl]
  | b :: rest, h, hl, spare, st => by
    have one := h b (by simp) (b.least + spare) ribbon st
    have wide := one.natural
    have more := Box.chooseAlongBy_fill ribbon rest (fun c hc => h c (by simp [hc])) (fun c hc => hl c (by simp [hc]))
      (b.least + spare - (b.chooseBy extent kid (b.least + spare) ribbon st).1.natural.width)
      (b.chooseBy extent kid (b.least + spare) ribbon st).2
    have up := Box.Asks.lift full more.1 one.2.1
    simp only [Box.chooseAlongBy, Box.fillEach, Box.chooseAlong, hl b (by simp), ← wide]
    refine ⟨Asked.le_trans one.1 more.1, ?_, by rw [up.2, one.2.2, more.2.2.1], more.2.2.2⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact up.1
    · exact more.2.1 c hc

theorem Box.firstFitBy_fill (width : Pixels) : ∀ forms : List (Box M),
    (∀ b ∈ forms, ∀ room ribbon st, Made full st (b.chooseBy extent kid room ribbon st) ((b.fill K).choose room ribbon)) →
    (∀ b ∈ forms, b.Asks K) →
    ∀ st, (∃ r form, Box.firstFitBy extent kid width forms st = some r ∧
        Box.fitting width (Box.fillEach K forms) = some form ∧ Made full st r form.first) ∨
      (Box.firstFitBy extent kid width forms st = Option.none ∧ Box.fitting width (Box.fillEach K forms) = Option.none)
  | [], _, _, st => .inr (by simp [Box.firstFitBy, Box.fillEach, Box.fitting])
  | b :: rest, h, ha, st => by
    have wide := b.fill_natural K (ha b (by simp))
    by_cases fits : b.natural.width ≤ width
    · refine .inl ⟨b.chooseBy extent kid b.natural.width b.natural.width st, b.fill K, by simp [Box.firstFitBy, fits],
        by simp [Box.fillEach, Box.fitting, wide, fits], ?_⟩
      have one := h b (by simp) b.natural.width b.natural.width st
      rwa [Box.choose_first (b.fill K) _ _ (by rw [wide]; px_omega)] at one
    · rcases Box.firstFitBy_fill width rest (fun c hc => h c (by simp [hc])) (fun c hc => ha c (by simp [hc])) st with
        ⟨r, form, h1, h2, hm⟩ | ⟨h1, h2⟩
      · exact .inl ⟨r, form, by simp [Box.firstFitBy, fits, h1], by simp [Box.fillEach, Box.fitting, wide, fits, h2], hm⟩
      · exact .inr ⟨by simp [Box.firstFitBy, fits, h1], by simp [Box.fillEach, Box.fitting, wide, fits, h2]⟩

/-- Choosing a value's own boxes by asking its kids gives what choosing
gives of the boxes with the kids' in their slots: where each slot says
its kid's sizes truly, and each answer is the kid chosen as it was asked
for, with the room that takes. -/
theorem Box.chooseBy_fill
    (hk : ∀ i k, K i = some k → ∀ room ribbon,
      full (kid i room ribbon) = k.choose room ribbon ∧ extent (kid i room ribbon) = (k.choose room ribbon).natural)
    (b : Box M) : b.Stands K → ∀ room ribbon st,
      Made full st (b.chooseBy extent kid room ribbon st) ((b.fill K).choose room ribbon) := by
  induction b using Box.induct with
  | leaf asks draw =>
    intro _ room ribbon st
    simp only [Made, Box.chooseBy]
    exact ⟨Asked.le_refl _, Box.every_leaf _ _, by simp [Box.fill, Box.choose]⟩
  | row align gap kids ih =>
    intro h room ribbon st
    have hs : ∀ k ∈ kids, k.Stands K := Box.every_row.mp h
    have least := Box.fillEach_leasts K kids (fun b hb => b.fill_least K (hs b hb))
    have along := Box.chooseAlongBy_fill extent kid full K ribbon kids (fun b hb => ih b hb (hs b hb))
      (fun b hb => b.fill_least K (hs b hb)) (room - spaced gap (Box.leasts kids)) st
    simp only [Made, Box.chooseBy, Box.fill, Box.choose, least]
    exact ⟨along.1, Box.every_row.mpr along.2.1, by rw [along.2.2.1]⟩
  | rowTop gap before on after ihb iho iha =>
    intro h room ribbon st
    obtain ⟨hb, ho, ha⟩ := Box.every_rowTop.mp h
    have lb := Box.fillEach_leasts K before (fun b hm => b.fill_least K (hb b hm))
    have lo := on.fill_least K ho
    have la := Box.fillEach_leasts K after (fun b hm => b.fill_least K (ha b hm))
    have a := Box.chooseAlongBy_fill extent kid full K ribbon before (fun b hm => ihb b hm (hb b hm))
      (fun b hm => b.fill_least K (hb b hm))
      (room - spaced gap (Box.leasts before ++ on.least :: Box.leasts after)) st
    have o := iho ho
      (on.least + (Box.chooseAlongBy extent kid ribbon
        (room - spaced gap (Box.leasts before ++ on.least :: Box.leasts after)) before st).1.2) ribbon
      (Box.chooseAlongBy extent kid ribbon
        (room - spaced gap (Box.leasts before ++ on.least :: Box.leasts after)) before st).2
    have wide := o.natural
    have c := Box.chooseAlongBy_fill extent kid full K ribbon after (fun b hm => iha b hm (ha b hm))
      (fun b hm => b.fill_least K (ha b hm))
      (on.least + (Box.chooseAlongBy extent kid ribbon
        (room - spaced gap (Box.leasts before ++ on.least :: Box.leasts after)) before st).1.2 - (on.chooseBy extent kid (on.least + (Box.chooseAlongBy extent kid ribbon
        (room - spaced gap (Box.leasts before ++ on.least :: Box.leasts after)) before st).1.2) ribbon (Box.chooseAlongBy extent kid ribbon
        (room - spaced gap (Box.leasts before ++ on.least :: Box.leasts after)) before st).2).1.natural.width)
      (on.chooseBy extent kid (on.least + (Box.chooseAlongBy extent kid ribbon
        (room - spaced gap (Box.leasts before ++ on.least :: Box.leasts after)) before st).1.2) ribbon (Box.chooseAlongBy extent kid ribbon
        (room - spaced gap (Box.leasts before ++ on.least :: Box.leasts after)) before st).2).2
    have upo := Box.Asks.lift full c.1 o.2.1
    have upa := Box.Asks.liftEach full (Asked.le_trans o.1 c.1) a.2.1
    simp only [Made, Box.chooseBy, Box.fill, Box.choose, lb, lo, la]
    refine ⟨Asked.le_trans a.1 (Asked.le_trans o.1 c.1), Box.every_rowTop.mpr ⟨upa.1, upo.1, c.2.1⟩, ?_⟩
    rw [upa.2, upo.2, a.2.2.1, o.2.2, c.2.2.1, wide, a.2.2.2]
  | column gap above on below iha iho ihb =>
    intro h room ribbon st
    obtain ⟨ha, ho, hb⟩ := Box.every_column.mp h
    have a := Box.chooseEachBy_fill extent kid full K room ribbon above (fun b hm => iha b hm (ha b hm)) st
    have o := iho ho room ribbon (Box.chooseEachBy extent kid room ribbon above st).2
    have c := Box.chooseEachBy_fill extent kid full K room ribbon below (fun b hm => ihb b hm (hb b hm))
      (on.chooseBy extent kid room ribbon (Box.chooseEachBy extent kid room ribbon above st).2).2
    have upo := Box.Asks.lift full c.1 o.2.1
    have upa := Box.Asks.liftEach full (Asked.le_trans o.1 c.1) a.2.1
    simp only [Made, Box.chooseBy, Box.fill, Box.choose]
    refine ⟨Asked.le_trans a.1 (Asked.le_trans o.1 c.1), Box.every_column.mpr ⟨upa.1, upo.1, c.2.1⟩, ?_⟩
    rw [upa.2, upo.2, a.2.2, o.2.2, c.2.2]
  | layers kids ih =>
    intro h room ribbon st
    have hs : ∀ k ∈ kids, k.Stands K := Box.every_layers.mp h
    have a := Box.chooseEachBy_fill extent kid full K room ribbon kids (fun b hm => ih b hm (hs b hm)) st
    simp only [Made, Box.chooseBy, Box.fill, Box.choose]
    exact ⟨a.1, Box.every_layers.mpr a.2.1, by rw [a.2.2]⟩
  | pad left top right bottom inner ih =>
    intro h room ribbon st
    have a := ih (Box.every_pad.mp h) (room - left - right) ribbon st
    simp only [Made, Box.chooseBy, Box.fill, Box.choose]
    exact ⟨a.1, Box.every_pad.mpr a.2.1, by rw [a.2.2]⟩
  | center inner ih =>
    intro h room ribbon st
    have a := ih (Box.every_center.mp h) room ribbon st
    simp only [Made, Box.chooseBy, Box.fill, Box.choose]
    exact ⟨a.1, Box.every_center.mpr a.2.1, by rw [a.2.2]⟩
  | flow gap lineGap kids ih =>
    intro h room ribbon st
    have hs : ∀ k ∈ kids, k.Stands K := Box.every_flow.mp h
    have a := Box.chooseEachBy_fill extent kid full K room ribbon kids (fun b hm => ih b hm (hs b hm)) st
    simp only [Made, Box.chooseBy, Box.fill, Box.choose]
    refine ⟨a.1, Box.lines_every _ gap lineGap _ (Box.broken_all _ gap _ _ [] 0 a.2.1 (by simp)), ?_⟩
    rw [Box.lines_fill, ← a.2.2, Box.fillEach_eq]
    have := Box.broken_map (Box.fill ((Box.chooseEachBy extent kid room ribbon kids st).2.fulls full)) gap
      (min room ribbon) (Box.chooseEachBy extent kid room ribbon kids st).1 [] 0
      (fun b hm => by rw [Box.fill_natural _ _ (a.2.1 b hm)])
    simp only [List.map_nil] at this
    rw [this]
  | either preferred last ihp ihl =>
    intro h room ribbon st
    obtain ⟨hp, hl⟩ := Box.every_either.mp h
    have fit := fun width st => Box.firstFitBy_fill extent kid full K width preferred
      (fun b hm => ihp b hm (hp b hm)) (fun b hm => Box.Stands.asks (hp b hm)) st
    have l := ihl hl room ribbon st
    have wide := l.natural
    simp only [Box.chooseBy, Box.fill, Box.choose]
    rcases fit (min room ribbon) st with ⟨r, form, h1, h2, hm⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hm
    · rw [h1, h2]
      simp only
      rw [← wide]
      rcases fit (last.chooseBy extent kid room ribbon st).1.natural.width st with ⟨r, form, h3, h4, hm⟩ | ⟨h3, h4⟩
      · rw [h3, h4]; exact hm
      · rw [h3, h4]; exact l
  | marked mark inner given ih =>
    intro h room ribbon st
    have a := ih (Box.every_marked.mp h) room ribbon st
    simp only [Made, Box.chooseBy, Box.fill, Box.choose]
    exact ⟨a.1, Box.every_marked.mpr a.2.1, by rw [a.2.2]⟩
  | slot i asks least margin =>
    intro h room ribbon st
    obtain ⟨k, hK, hn, _, hm⟩ := Box.every_slot.mp h
    simp only at hn hK hm
    subst hn
    have key : ∀ c, c = (if k.natural.width ≤ min room ribbon then kid i k.natural.width k.natural.width
        else match margin with
          | none => kid i k.natural.width k.natural.width
          | some m => kid i (min room (ribbon + m)) ribbon) →
        full c = k.choose room ribbon ∧ extent c = (k.choose room ribbon).natural := by
      intro c hc
      by_cases fits : k.natural.width ≤ min room ribbon
      · rw [ite_eq_left fits] at hc
        have := hk i k hK k.natural.width k.natural.width
        rw [Box.choose_first k _ _ (by px_omega)] at this
        rw [hc, Box.choose_first k _ _ fits]
        exact this
      · rw [ite_eq_right fits] at hc
        cases hm0 : margin with
        | none =>
          rw [hm0] at hc hm
          have := hk i k hK k.natural.width k.natural.width
          rw [hc, ← k.choose_margin_none hm k.natural.width room k.natural.width ribbon]
          exact this
        | some m =>
          rw [hm0] at hc hm
          have := hk i k hK (min room (ribbon + m)) ribbon
          rw [hc, ← k.choose_cap room ribbon m hm]
          exact this
    obtain ⟨hfull, hextent⟩ := key _ rfl
    simp only [Made, Box.chooseBy, Box.fill, hK, Option.getD_some]
    refine ⟨Asked.le_push _ _ _, Box.every_slot.mpr ⟨k.choose room ribbon, ?_, ?_⟩, ?_⟩
    · simp [Asked.fulls, Asked.at_push_count, hfull]
    · simp [hextent]
    · simp [Asked.fulls, Asked.at_push_count, hfull]

end laws

/-! ## Laws: what's asked is what the kids answered -/

section asked

variable {C : Type} (extent : C → Extent) (kid : Nat → Pixels → Pixels → C) (R : Nat × C → Prop)

theorem Box.chooseEachBy_kids (room ribbon : Pixels) : ∀ bs : List (Box M),
    (∀ b ∈ bs, ∀ room ribbon st, (∀ x ∈ st.kids, R x) → ∀ x ∈ (b.chooseBy extent kid room ribbon st).2.kids, R x) →
    ∀ st, (∀ x ∈ st.kids, R x) → ∀ x ∈ (Box.chooseEachBy extent kid room ribbon bs st).2.kids, R x
  | [], _, st, h => by simpa [Box.chooseEachBy] using h
  | b :: rest, ih, st, h => by
    simp only [Box.chooseEachBy]
    exact Box.chooseEachBy_kids room ribbon rest (fun c hc => ih c (by simp [hc])) _ (ih b (by simp) room ribbon st h)

theorem Box.chooseAlongBy_kids (ribbon : Pixels) : ∀ bs : List (Box M),
    (∀ b ∈ bs, ∀ room ribbon st, (∀ x ∈ st.kids, R x) → ∀ x ∈ (b.chooseBy extent kid room ribbon st).2.kids, R x) →
    ∀ spare st, (∀ x ∈ st.kids, R x) → ∀ x ∈ (Box.chooseAlongBy extent kid ribbon spare bs st).2.kids, R x
  | [], _, _, st, h => by simpa [Box.chooseAlongBy] using h
  | b :: rest, ih, spare, st, h => by
    simp only [Box.chooseAlongBy]
    exact Box.chooseAlongBy_kids ribbon rest (fun c hc => ih c (by simp [hc])) _ _ (ih b (by simp) _ ribbon st h)

theorem Box.firstFitBy_kids (width : Pixels) : ∀ forms : List (Box M),
    (∀ b ∈ forms, ∀ room ribbon st, (∀ x ∈ st.kids, R x) → ∀ x ∈ (b.chooseBy extent kid room ribbon st).2.kids, R x) →
    ∀ st, (∀ x ∈ st.kids, R x) → ∀ r, Box.firstFitBy extent kid width forms st = some r → ∀ x ∈ r.2.kids, R x
  | [], _, st, _, r, hr => by simp [Box.firstFitBy] at hr
  | b :: rest, ih, st, h, r, hr => by
    simp only [Box.firstFitBy] at hr
    split at hr
    · cases hr; exact ih b (by simp) _ _ st h
    · exact Box.firstFitBy_kids width rest (fun c hc => ih c (by simp [hc])) st h r hr

/-- Everything a walk has asked is an answer of `kid`'s, or was asked
before it. -/
theorem Box.chooseBy_kids (hkid : ∀ i room ribbon, R (i, kid i room ribbon)) (b : Box M) :
    ∀ room ribbon st, (∀ x ∈ st.kids, R x) → ∀ x ∈ (b.chooseBy extent kid room ribbon st).2.kids, R x := by
  induction b using Box.induct with
  | leaf asks draw => intro room ribbon st h; simpa [Box.chooseBy] using h
  | row align gap kids ih =>
    intro room ribbon st h
    simp only [Box.chooseBy]
    exact Box.chooseAlongBy_kids extent kid R ribbon kids ih _ st h
  | rowTop gap before on after ihb iho iha =>
    intro room ribbon st h
    simp only [Box.chooseBy]
    exact Box.chooseAlongBy_kids extent kid R ribbon after iha _ _
      (iho _ ribbon _ (Box.chooseAlongBy_kids extent kid R ribbon before ihb _ st h))
  | column gap above on below iha iho ihb =>
    intro room ribbon st h
    simp only [Box.chooseBy]
    exact Box.chooseEachBy_kids extent kid R room ribbon below ihb _
      (iho room ribbon _ (Box.chooseEachBy_kids extent kid R room ribbon above iha st h))
  | layers kids ih =>
    intro room ribbon st h
    simp only [Box.chooseBy]
    exact Box.chooseEachBy_kids extent kid R room ribbon kids ih st h
  | pad left top right bottom inner ih =>
    intro room ribbon st h
    simp only [Box.chooseBy]
    exact ih _ ribbon st h
  | center inner ih =>
    intro room ribbon st h
    simp only [Box.chooseBy]
    exact ih room ribbon st h
  | flow gap lineGap kids ih =>
    intro room ribbon st h
    simp only [Box.chooseBy]
    exact Box.chooseEachBy_kids extent kid R room ribbon kids ih st h
  | either preferred last ihp ihl =>
    intro room ribbon st h
    have fit := fun width => Box.firstFitBy_kids extent kid R width preferred ihp st h
    simp only [Box.chooseBy]
    split
    · next made hm => exact fit _ made hm
    · split
      · next first hf => exact fit _ first hf
      · exact ihl room ribbon st h
  | marked mark inner given ih =>
    intro room ribbon st h
    simp only [Box.chooseBy]
    exact ih room ribbon st h
  | slot i asks least margin =>
    intro room ribbon st h x hx
    simp only [Box.chooseBy, Asked.push, List.mem_cons] at hx
    rcases hx with rfl | hx
    · split
      · exact hkid _ _ _
      · cases margin <;> exact hkid _ _ _
    · exact h x hx

end asked

/-! ## Placing, asking the kids -/

section placing

variable {P : Type} (placed : P → Placed M) (kid : Nat → Extent → P)

mutual
/-- A value's own boxes placed in the room they're given, as `Box.place`
places them, each slot's kid asked for itself placed in the room the
slot is given: `kid` answers, by where among what was asked the slot
says its kid is, and `placed` says what an answer has placed. The
answers are kept as they come, each with where it was asked, the last
first. -/
def Box.placeBy (given : Extent) : Box M → List (Nat × P) → Placed M × List (Nat × P)
  | .leaf _ draw, acc => (.shapes given (draw given), acc)
  | .row .baseline gap kids, acc =>
    let made := Box.placeEachBy (.row gap (.beside .baseline gap (Box.naturals kids))) 0 kids acc
    (.grouped made.1, made.2)
  | .row .center gap kids, acc =>
    let made := Box.placeEachBy (.centred gap (.beside .center gap (Box.naturals kids))) 0 kids acc
    (.grouped made.1, made.2)
  | .rowTop gap before on after, acc =>
    let size := Extent.besideTops gap (Box.naturals before) on.natural (Box.naturals after)
    let places := Places.tops gap size
    let here := places.along 0 (Box.naturals before)
    let a := Box.placeEachBy places 0 before acc
    let b := on.placeBy (places.give on.natural) a.2
    let c := Box.placeEachBy places (here + places.step on.natural) after b.2
    (.grouped (a.1 ++ (places.point on.natural here, b.1) :: c.1), c.2)
  | .column gap above on below, acc =>
    let places := Places.column gap (.under gap (Box.naturals above) on.natural (Box.naturals below))
    let here := places.along 0 (Box.naturals above)
    let a := Box.placeEachBy places 0 above acc
    let b := on.placeBy (places.give on.natural) a.2
    let c := Box.placeEachBy places (here + places.step on.natural) below b.2
    (.grouped (a.1 ++ (places.point on.natural here, b.1) :: c.1), c.2)
  | .layers kids, acc =>
    let made := Box.placeEachBy (.over (.over (Box.naturals kids))) 0 kids acc
    (.grouped made.1, made.2)
  | .pad left top right bottom inner, acc =>
    let made := inner.placeBy ⟨given.width - left - right, given.ascent - top, given.descent - bottom⟩ acc
    (.grouped [(⟨left, 0⟩, made.1)], made.2)
  | .center inner, acc =>
    let made := inner.placeBy ⟨inner.natural.width, given.ascent, given.descent⟩ acc
    (.grouped [(⟨(given.width - inner.natural.width).half, 0⟩, made.1)], made.2)
  | .flow gap _ kids, acc =>
    let made := Box.placeEachBy (.row gap (.beside .baseline gap (Box.naturals kids))) 0 kids acc
    (.grouped made.1, made.2)
  | .either [] last, acc => last.placeBy given acc
  | .either (first :: _) _, acc => first.placeBy given acc
  | .marked mark inner whole, acc =>
    let made := inner.placeBy given acc
    (.mark mark (if whole then given else inner.natural) made.1, made.2)
  | .slot k _ _ _, acc =>
    let p := kid k given
    (placed p, (k, p) :: acc)

/-- Some boxes placed one after another. -/
def Box.placeEachBy (places : Places) : Pixels → List (Box M) → List (Nat × P) → List (Point × Placed M) × List (Nat × P)
  | _, [], acc => ([], acc)
  | along, b :: rest, acc =>
    let made := b.placeBy (places.give b.natural) acc
    let more := Box.placeEachBy places (along + places.step b.natural) rest made.2
    ((places.point b.natural along, made.1) :: more.1, more.2)
end

variable (F : Nat → Option (Box M))

theorem Box.placeEachBy_fill (places : Places) : ∀ (bs : List (Box M)) (along : Pixels) (acc : List (Nat × P)),
    (∀ b ∈ bs, ∀ given acc, (b.placeBy placed kid given acc).1 = (b.fill F).place given) →
    (∀ b ∈ bs, (b.fill F).natural = b.natural) →
    (Box.placeEachBy placed kid places along bs acc).1 = Box.placeEach places along (Box.fillEach F bs)
  | [], _, _, _, _ => rfl
  | b :: rest, along, acc, h, hn => by
    simp only [Box.placeEachBy, Box.fillEach, Box.placeEach, hn b (by simp), h b (by simp)]
    rw [Box.placeEachBy_fill places rest _ _ (fun c hc => h c (by simp [hc])) (fun c hc => hn c (by simp [hc]))]

/-- Placing a value's own boxes by asking its kids gives what placing
gives of the boxes with the kids' in their slots: where each slot says
truly what its kid asks for, and each answer is the kid placed in the
room it was asked for. -/
theorem Box.placeBy_fill (hk : ∀ k x, F k = some x → ∀ given, placed (kid k given) = x.place given) (b : Box M) :
    b.Asks F → ∀ given acc, (b.placeBy placed kid given acc).1 = (b.fill F).place given := by
  induction b using Box.induct with
  | leaf asks draw => intro _ given acc; simp [Box.placeBy, Box.fill, Box.place]
  | row align gap kids ih =>
    intro h given acc
    have hs : ∀ k ∈ kids, k.Asks F := Box.every_row.mp h
    have hn : ∀ k ∈ kids, (k.fill F).natural = k.natural := fun k hk => k.fill_natural F (hs k hk)
    have each := fun places along acc =>
      Box.placeEachBy_fill placed kid F places kids along acc (fun b hb => ih b hb (hs b hb)) hn
    cases align <;>
      simp only [Box.placeBy, Box.fill, Box.place, Box.fillEach_naturals F kids hn, each]
  | rowTop gap before on after ihb iho iha =>
    intro h given acc
    obtain ⟨hb, ho, ha⟩ := Box.every_rowTop.mp h
    have nb : ∀ k ∈ before, (k.fill F).natural = k.natural := fun k hk => k.fill_natural F (hb k hk)
    have na : ∀ k ∈ after, (k.fill F).natural = k.natural := fun k hk => k.fill_natural F (ha k hk)
    have no := on.fill_natural F ho
    simp only [Box.placeBy, Box.fill, Box.place, Box.fillEach_naturals F before nb, Box.fillEach_naturals F after na,
      no, iho ho,
      Box.placeEachBy_fill placed kid F _ before _ _ (fun b hm => ihb b hm (hb b hm)) nb,
      Box.placeEachBy_fill placed kid F _ after _ _ (fun b hm => iha b hm (ha b hm)) na]
  | column gap above on below iha iho ihb =>
    intro h given acc
    obtain ⟨ha, ho, hb⟩ := Box.every_column.mp h
    have na : ∀ k ∈ above, (k.fill F).natural = k.natural := fun k hk => k.fill_natural F (ha k hk)
    have nb : ∀ k ∈ below, (k.fill F).natural = k.natural := fun k hk => k.fill_natural F (hb k hk)
    have no := on.fill_natural F ho
    simp only [Box.placeBy, Box.fill, Box.place, Box.fillEach_naturals F above na, Box.fillEach_naturals F below nb,
      no, iho ho,
      Box.placeEachBy_fill placed kid F _ above _ _ (fun b hm => iha b hm (ha b hm)) na,
      Box.placeEachBy_fill placed kid F _ below _ _ (fun b hm => ihb b hm (hb b hm)) nb]
  | layers kids ih =>
    intro h given acc
    have hs : ∀ k ∈ kids, k.Asks F := Box.every_layers.mp h
    have hn : ∀ k ∈ kids, (k.fill F).natural = k.natural := fun k hk => k.fill_natural F (hs k hk)
    simp only [Box.placeBy, Box.fill, Box.place, Box.fillEach_naturals F kids hn,
      Box.placeEachBy_fill placed kid F _ kids _ _ (fun b hb => ih b hb (hs b hb)) hn]
  | pad left top right bottom inner ih =>
    intro h given acc
    simp only [Box.placeBy, Box.fill, Box.place, ih (Box.every_pad.mp h)]
  | center inner ih =>
    intro h given acc
    have hs := Box.every_center.mp h
    simp only [Box.placeBy, Box.fill, Box.place, inner.fill_natural F hs, ih hs]
  | flow gap lineGap kids ih =>
    intro h given acc
    have hs : ∀ k ∈ kids, k.Asks F := Box.every_flow.mp h
    have hn : ∀ k ∈ kids, (k.fill F).natural = k.natural := fun k hk => k.fill_natural F (hs k hk)
    simp only [Box.placeBy, Box.fill, Box.place, Box.fillEach_naturals F kids hn,
      Box.placeEachBy_fill placed kid F _ kids _ _ (fun b hb => ih b hb (hs b hb)) hn]
  | either preferred last ihp ihl =>
    intro h given acc
    obtain ⟨hp, hl⟩ := Box.every_either.mp h
    cases preferred with
    | nil => simp only [Box.placeBy, Box.fill, Box.fillEach, Box.place, ihl hl]
    | cons first rest => simp only [Box.placeBy, Box.fill, Box.fillEach, Box.place, ihp first (by simp) (hp first (by simp))]
  | marked mark inner whole ih =>
    intro h given acc
    have hi := Box.every_marked.mp h
    simp only [Box.placeBy, Box.fill, Box.place, ih hi, inner.fill_natural F hi]
  | slot i asks least margin =>
    intro h given acc
    obtain ⟨x, hx, _⟩ := Box.every_slot.mp h
    simp only at hx
    simp only [Box.placeBy, Box.fill, hx, Option.getD_some, hk i x hx]

variable (R : Nat × P → Prop)

theorem Box.placeEachBy_kids (places : Places) : ∀ (bs : List (Box M)) (along : Pixels),
    (∀ b ∈ bs, ∀ given acc, (∀ x ∈ acc, R x) → ∀ x ∈ (b.placeBy placed kid given acc).2, R x) →
    ∀ acc, (∀ x ∈ acc, R x) → ∀ x ∈ (Box.placeEachBy placed kid places along bs acc).2, R x
  | [], _, _, acc, h => by simpa [Box.placeEachBy] using h
  | b :: rest, along, ih, acc, h => by
    simp only [Box.placeEachBy]
    exact Box.placeEachBy_kids places rest _ (fun c hc => ih c (by simp [hc])) _ (ih b (by simp) _ acc h)

/-- Everything a walk has kept is an answer of `kid`'s, or was kept
before it. -/
theorem Box.placeBy_kids (hkid : ∀ k given, R (k, kid k given)) (b : Box M) :
    ∀ given acc, (∀ x ∈ acc, R x) → ∀ x ∈ (b.placeBy placed kid given acc).2, R x := by
  induction b using Box.induct with
  | leaf asks draw => intro given acc h; simpa [Box.placeBy] using h
  | row align gap kids ih =>
    intro given acc h
    cases align <;> simp only [Box.placeBy] <;> exact Box.placeEachBy_kids placed kid R _ kids _ ih acc h
  | rowTop gap before on after ihb iho iha =>
    intro given acc h
    simp only [Box.placeBy]
    exact Box.placeEachBy_kids placed kid R _ after _ iha _
      (iho _ _ (Box.placeEachBy_kids placed kid R _ before _ ihb acc h))
  | column gap above on below iha iho ihb =>
    intro given acc h
    simp only [Box.placeBy]
    exact Box.placeEachBy_kids placed kid R _ below _ ihb _
      (iho _ _ (Box.placeEachBy_kids placed kid R _ above _ iha acc h))
  | layers kids ih =>
    intro given acc h
    simp only [Box.placeBy]
    exact Box.placeEachBy_kids placed kid R _ kids _ ih acc h
  | pad left top right bottom inner ih => intro given acc h; simp only [Box.placeBy]; exact ih _ acc h
  | center inner ih => intro given acc h; simp only [Box.placeBy]; exact ih _ acc h
  | flow gap lineGap kids ih =>
    intro given acc h
    simp only [Box.placeBy]
    exact Box.placeEachBy_kids placed kid R _ kids _ ih acc h
  | either preferred last ihp ihl =>
    intro given acc h
    cases preferred with
    | nil => simp only [Box.placeBy]; exact ihl given acc h
    | cons first rest => simp only [Box.placeBy]; exact ihp first (by simp) given acc h
  | marked mark inner whole ih => intro given acc h; simp only [Box.placeBy]; exact ih given acc h
  | slot i asks least margin =>
    intro given acc h x hx
    simp only [Box.placeBy, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hkid _ _
    · exact h x hx

/-- Placing a box that ignores the room it is given gives the exact same
result and kid puts for any given extent. -/
theorem Box.placeBy_ignoresGiven (b : Box M) (h : b.ignoresGiven = true) (g1 g2 : Extent) (acc : List (Nat × P)) :
    b.placeBy placed kid g1 acc = b.placeBy placed kid g2 acc := by
  induction b using Box.induct with
  | leaf _ _ => simp [Box.ignoresGiven] at h
  | row align _ _ _ => cases align <;> rfl
  | rowTop _ _ _ _ _ _ _ => rfl
  | column _ _ _ _ _ _ _ => rfl
  | layers _ _ => rfl
  | pad _ _ _ _ _ _ => simp [Box.ignoresGiven] at h
  | center _ _ => simp [Box.ignoresGiven] at h
  | flow _ _ _ _ => rfl
  | either preferred last ihp ihl =>
    cases preferred with
    | nil => exact ihl h
    | cons first _ => exact ihp first (by simp) h
  | marked mark inner whole ih =>
    cases whole with
    | true => simp [Box.ignoresGiven] at h
    | false =>
      simp only [Box.placeBy, Bool.false_eq_true, ↓reduceIte]
      rw [ih h]
  | slot _ _ _ _ => simp [Box.ignoresGiven] at h

end placing

end Deui.Boxes
