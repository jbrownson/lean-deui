import Std.Data.ExtTreeMap

namespace Progred

/-- A binary fraction in byte order. A final zero would let two different
keys denote the same fraction and leave no room for an insertion. -/
abbrev Position := { bytes : List UInt8 // bytes.getLast?.getD 0 ≠ 0 }

namespace Position

instance : Inhabited Position := ⟨⟨[128], by decide⟩⟩

instance : Std.TransCmp (compare : Position → Position → Ordering) where
  eq_swap {a b} := Std.OrientedCmp.eq_swap (a := a.val) (b := b.val)
  isLE_trans {a b c} := Std.TransCmp.isLE_trans (a := a.val) (b := b.val) (c := c.val)

instance : Std.LawfulEqCmp (compare : Position → Position → Ordering) where
  compare_self {a} := Std.ReflCmp.compare_self (a := a.val)
  eq_of_compare {a b} h := Subtype.ext (Std.LawfulEqCmp.eq_of_compare (a := a.val) (b := b.val) h)

def lt (a b : Position) : Bool := compare a b == .lt

private theorem byte_lt (a b : UInt8) : compare a b = .lt ↔ a.toNat < b.toNat := by
  change compareOfLessAndEq a b = .lt ↔ _
  unfold compareOfLessAndEq
  split <;> rename_i h <;> simp [← UInt8.lt_iff_toNat_lt, h] <;> split <;> simp

private theorem earlier {a b : UInt8} {as bs : List UInt8} (h : a.toNat < b.toNat) :
    compare (a :: as) (b :: bs) = .lt := by
  rw [List.compare_cons_cons, (byte_lt _ _).mpr h]; rfl

private def prepend (b : UInt8) (p : Position) : Position :=
  ⟨b :: p.val, by
    have h := p.property
    cases e : p.val.getLast? <;> simp_all [List.getLast?_cons]⟩

private def single (b : UInt8) (h : b ≠ 0) : Position := ⟨[b], by simpa using h⟩

private def above : List UInt8 → Position
  | [] => default
  | a :: as =>
    if a.toNat = 255 then prepend 255 (above as)
    else single ((a.toNat + 256) / 2).toUInt8 (by have := a.toNat_lt; simp [Ne, ← UInt8.toNat_inj]; omega)

private theorem above_lt (xs : List UInt8) : compare xs (above xs).val = .lt := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [above]; split
    · have : a = 255 := UInt8.toNat_inj.mp (by assumption)
      subst a; simp [prepend, List.compare_cons_cons, ih]
    · have := a.toNat_lt; apply earlier; simp; omega

private def gap : List UInt8 → List UInt8 → Position
  | _, [] => default
  | [], b :: bs =>
    if h : b.toNat ≥ 2 then single (b.toNat / 2).toUInt8 (by have := b.toNat_lt; simp [Ne, ← UInt8.toNat_inj]; omega)
    else if b.toNat = 1 then prepend 0 default
    else prepend 0 (gap [] bs)
  | a :: as, b :: bs =>
    if h : b.toNat ≥ a.toNat + 2 then single ((a.toNat + b.toNat) / 2).toUInt8 (by have := a.toNat_lt; have := b.toNat_lt; simp [Ne, ← UInt8.toNat_inj]; omega)
    else if b.toNat = a.toNat + 1 then prepend a (above as)
    else prepend a (gap as bs)

private theorem gap_lt (xs ys : List UInt8) (valid : ys.getLast?.getD 0 ≠ 0)
    (h : compare xs ys = .lt) :
    compare xs (gap xs ys).val = .lt ∧ compare (gap xs ys).val ys = .lt := by
  induction ys generalizing xs with
  | nil => simp at valid
  | cons b bs ih =>
    have tail (h : bs ≠ []) : bs.getLast?.getD 0 ≠ 0 := by
      cases bs <;> simp_all
    have bound := b.toNat_lt
    cases xs with
    | nil =>
      rw [gap]
      split
      · exact ⟨rfl, earlier (by simp; omega)⟩
      split
      · have : b = 1 := UInt8.toNat_inj.mp (by assumption)
        subst b; exact ⟨rfl, earlier (by decide)⟩
      have z : b = 0 := UInt8.toNat_inj.mp (by simp; omega)
      subst b
      have ne : bs ≠ [] := by intro e; subst bs; simp at valid
      have small : compare [] bs = .lt := by cases bs <;> simp_all
      have lower := (ih [] (tail ne) small).2
      exact ⟨rfl, by simp [prepend, List.compare_cons_cons, lower]⟩
    | cons a as =>
      rw [gap]
      split
      · exact ⟨earlier (by simp; omega), earlier (by simp; omega)⟩
      split
      · exact ⟨by simp [prepend, List.compare_cons_cons, above_lt], earlier (by omega)⟩
      have eq : a = b := by
        apply UInt8.toNat_inj.mp
        apply Classical.byContradiction; intro different
        have back : compare (b :: bs) (a :: as) = .lt := earlier (by omega)
        rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := a :: as), back] at h
        contradiction
      subst b
      simp [List.compare_cons_cons] at h
      have ne : bs ≠ [] := by intro e; subst bs; cases as <;> simp at h
      obtain ⟨l, r⟩ := ih as (tail ne) h
      simp [prepend, List.compare_cons_cons, l, r]

/-- A new address between neighboring keys, with either end open. -/
def between (low high : Option Position) : Position :=
  let xs := (low.map Subtype.val).getD []
  match high with
  | none => above xs
  | some p => gap xs p.val

/-- Inserting between any two ordered neighbors, even at either end,
gives a strictly interior position. Neither neighbor can be overwritten. -/
theorem between_strict (low high : Option Position)
    (ordered : ∀ l ∈ low, ∀ h ∈ high, compare l h = .lt) :
    (∀ l ∈ low, compare l (between low high) = .lt) ∧
    (∀ h ∈ high, compare (between low high) h = .lt) := by
  cases low <;> cases high <;> simp at ordered ⊢
  · rename_i p
    exact (gap_lt [] p.val p.property (by
      have h := p.property
      cases e : p.val <;> simp_all)).2
  · exact above_lt _
  · rename_i x y; exact gap_lt x.val y.val y.property ordered

-- Encode the numerator in exactly k places, omitting only trailing zeros.
private def digits : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, v => if v = 0 then [] else (v / 256^k).toUInt8 :: digits k (v % 256^k)

private theorem digits_valid (k v : Nat) (pos : 0 < v) (bound : v < 256^k) :
    (digits k v).getLast?.getD 0 ≠ 0 := by
  induction k generalizing v with
  | zero => simp at bound; omega
  | succ k ih =>
    have pow : 0 < 256^k := Nat.pow_pos (by decide)
    rw [Nat.pow_succ, Nat.mul_comm] at bound
    have small := (Nat.div_lt_iff_lt_mul pow).mpr bound
    rw [digits, ite_eq_right (by omega)]
    by_cases h : v % 256^k = 0
    · have nz : v / 256^k ≠ 0 := by
        intro e; have := Nat.div_add_mod v (256^k); rw [e, h] at this; simp at this; omega
      have zero : digits k 0 = [] := by cases k <;> simp [digits]
      simp [h, zero, ← UInt8.toNat_inj, Nat.mod_eq_of_lt small, nz]
    · have ok := ih (v % 256^k) (by omega) (Nat.mod_lt _ pow)
      cases e : (digits k (v % 256^k)).getLast? <;> simp_all [List.getLast?_cons]

private theorem digits_lt (k a b : Nat) (h : a < b) (bound : b < 256^k) :
    compare (digits k a) (digits k b) = .lt := by
  induction k generalizing a b with
  | zero => simp at bound; omega
  | succ k ih =>
    have pow : 0 < 256^k := Nat.pow_pos (by decide)
    rw [Nat.pow_succ, Nat.mul_comm] at bound
    have small := (Nat.div_lt_iff_lt_mul pow).mpr bound
    have le := Nat.div_le_div_right (c := 256^k) (Nat.le_of_lt h)
    rw [digits, digits, ite_eq_right (show b ≠ 0 by omega)]
    split
    · rfl
    by_cases eq : a / 256^k = b / 256^k
    · have rem : a % 256^k < b % 256^k := by
        have ha := Nat.div_add_mod a (256^k)
        have hb := Nat.div_add_mod b (256^k)
        rw [eq] at ha; omega
      simp [eq, List.compare_cons_cons, ih _ _ rem (Nat.mod_lt _ pow)]
    · apply earlier; simp [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt le small)]; omega

private def width (n : Nat) := max 2 (n.log2 / 8 + 1)

private theorem room (n : Nat) : n < 256 ^ width n := by
  rw [show 256 = 2^8 by decide, ← Nat.pow_mul]
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by unfold width; omega))

private def scaled (n i : Nat) := 256 ^ width n * (i + 1) / (n + 1)

private theorem scaled_lt (n i j : Nat) (h : i < j) : scaled n i < scaled n j := by
  unfold scaled
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  rw [Nat.succ_mul, Nat.mul_comm _ (n+1)]
  have le := Nat.mul_le_mul_left (256 ^ width n) (show i + 1 + 1 ≤ j + 1 by omega)
  rw [Nat.mul_succ] at le
  exact Nat.le_trans (Nat.add_le_add (Nat.mul_div_le _ _) (room n)) le

private def address (n : Nat) (i : Fin n) : Position :=
  ⟨digits (width n) (scaled n i), digits_valid _ _ (by
    unfold scaled
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by
      rw [Nat.one_mul, Nat.mul_succ]; have := room n; omega))
    ((Nat.div_lt_iff_lt_mul (by omega : 0 < n+1)).mpr
      (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))))⟩

/-- Spread across the available interval. Use more bytes as the list grows. -/
def spread (n : Nat) : List Position := (List.finRange n).map (address n)

/-- Every requested entry gets an address. -/
@[simp] theorem spread_length (n : Nat) : (spread n).length = n := by simp [spread]

/-- The addresses are in input order and no two can coincide. -/
theorem spread_ordered (n : Nat) : (spread n).Pairwise (fun p q => compare p q = .lt) := by
  rw [spread, List.pairwise_map, List.pairwise_iff_getElem]
  intro i j hi hj h
  simp only [List.getElem_finRange]
  simp only [List.length_finRange] at hi hj
  exact digits_lt (width n) _ _ (scaled_lt n i j h)
    ((Nat.div_lt_iff_lt_mul (by omega : 0 < n+1)).mpr
      (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))))

end Position
end Progred
