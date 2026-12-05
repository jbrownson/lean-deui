import Progred.Gid

/-!
Hex digits, written and read back. A cell's id is written as 32 hex digits
and a blob as two for each byte; these laws say that reading what was
written gives back what was there.
-/

namespace Progred.Hex

open Progred

/-- A character a bare word is made of: a letter, a digit or an underscore. -/
def wordChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-! ## One digit -/

/-- A digit read back is the number it was written from. -/
theorem digit?_hexDigit : ∀ n : Nat, n < 16 → CellId.digit? (CellId.hexDigit n.toUInt64) = some n.toUInt64 := by
  decide

/-- A digit is a character a word is made of, and isn't `x`. -/
theorem hexDigit_word : ∀ n : Nat, n < 16 →
    wordChar (CellId.hexDigit n.toUInt64) = true ∧ CellId.hexDigit n.toUInt64 ≠ 'x' := by
  decide

/-- A number under 16, held in 64 bits, is one of the sixteen. -/
theorem under16 (n : UInt64) (h : n.toNat < 16) : n = n.toNat.toUInt64 := by
  apply UInt64.toNat_inj.mp
  show n.toNat = n.toNat % 2 ^ 64
  omega

/-! ## A number and its digits

The digits of a number, most significant first, are put back together by
taking them one at a time: what's been read so far times 16, and the next
digit. `digits` and `join` are those two directions, on plain numbers. -/

/-- The `k` hex digits of a number, most significant first. -/
def digits (k : Nat) (v : Nat) : List Nat := (List.range k).map fun i => v / 16 ^ (k - 1 - i) % 16

/-- Digits put back together, onto what's been read so far. -/
def join (ds : List Nat) (acc : Nat := 0) : Nat := ds.foldl (fun acc d => acc * 16 + d) acc

/-- One more digit is the digits of the number without its last digit, and
then its last digit. -/
theorem digits_succ (k v : Nat) : digits (k + 1) v = digits k (v / 16) ++ [v % 16] := by
  simp only [digits, List.range_succ, List.map_append, List.map_cons, List.map_nil]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hi := List.mem_range.mp hi
    have e : k + 1 - 1 - i = (k - 1 - i) + 1 := by omega
    rw [e, Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
  · simp

/-- The digits of a number, put back together, are the number: as much of
it as `k` digits hold. -/
theorem join_digits (k v : Nat) : join (digits k v) = v % 16 ^ k := by
  induction k generalizing v with
  | zero => simp [digits, join, Nat.mod_one]
  | succ k ih =>
    have step : join (digits k (v / 16) ++ [v % 16]) = join (digits k (v / 16)) * 16 + v % 16 := by
      simp [join, List.foldl_append]
    rw [digits_succ, step, ih, Nat.pow_succ, Nat.mul_comm (16 ^ k) 16, Nat.mod_mul]
    omega

/-! ## 64 bits and their sixteen digits -/

/-- The `i`th of a 64-bit number's sixteen digits, most significant first:
what `CellId.hex64` writes. -/
def nibble (v : UInt64) (i : Nat) : UInt64 := (v >>> (60 - 4 * i).toUInt64) &&& 15

/-- A 64-bit number's digit is the plain number's digit. -/
theorem nibble_toNat (v : UInt64) (i : Nat) (h : i < 16) : (nibble v i).toNat = v.toNat / 16 ^ (16 - 1 - i) % 16 := by
  have shift : (60 - 4 * i).toUInt64.toNat % 64 = 4 * (15 - i) := by
    show (60 - 4 * i) % 2 ^ 64 % 64 = 4 * (15 - i)
    omega
  have fifteen : (15 : UInt64).toNat = 2 ^ 4 - 1 := rfl
  rw [nibble, UInt64.toNat_and, UInt64.toNat_shiftRight, shift, fifteen, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, Nat.pow_mul]

/-- A digit is under 16. -/
theorem nibble_lt (v : UInt64) (i : Nat) (h : i < 16) : (nibble v i).toNat < 16 := by
  rw [nibble_toNat v i h]
  exact Nat.mod_lt _ (by decide)

/-- Putting digits together in 64 bits is putting them together as plain
numbers, as much as 64 bits hold. -/
theorem fold_toNat (ns : List UInt64) (acc : UInt64) :
    (ns.foldl (fun acc n => acc * 16 + n) acc).toNat = join (ns.map (·.toNat)) acc.toNat % 2 ^ 64 := by
  induction ns generalizing acc with
  | nil => simp [join, Nat.mod_eq_of_lt (UInt64.toNat_lt acc)]
  | cons n ns ih =>
    have sixteen : (16 : UInt64).toNat = 16 := rfl
    have head : join (List.map (·.toNat) (n :: ns)) acc.toNat = join (ns.map (·.toNat)) (acc.toNat * 16 + n.toNat) := rfl
    have carry : ∀ (ds : List Nat) (a : Nat), join ds (a % 2 ^ 64) % 2 ^ 64 = join ds a % 2 ^ 64 := by
      intro ds
      induction ds with
      | nil => intro a; simp [join]
      | cons d ds ihd =>
        intro a
        show join ds (a % 2 ^ 64 * 16 + d) % 2 ^ 64 = join ds (a * 16 + d) % 2 ^ 64
        rw [← ihd (a % 2 ^ 64 * 16 + d), ← ihd (a * 16 + d)]
        congr 2
        omega
    rw [List.foldl_cons, ih, head, UInt64.toNat_add, UInt64.toNat_mul, sixteen, carry,
      ← carry _ (acc.toNat * 16 % 2 ^ 64 + n.toNat), ← carry _ (acc.toNat * 16 + n.toNat)]
    congr 2
    omega

/-- Sixteen digits read back are the 64 bits they were written from. -/
theorem word?_hex64 (v : UInt64) : CellId.word? (CellId.hex64 v).toList = some v := by
  have read : ∀ (ns : List UInt64) (acc : UInt64), (∀ n ∈ ns, n.toNat < 16) →
      (ns.map CellId.hexDigit).foldlM (fun acc c => (CellId.digit? c).map (acc * 16 + ·)) acc =
        some (ns.foldl (fun acc n => acc * 16 + n) acc) := by
    intro ns
    induction ns with
    | nil => intro acc _; rfl
    | cons n ns ih =>
      intro acc small
      have hn := small n (List.mem_cons_self ..)
      rw [List.map_cons, List.foldlM_cons, under16 n hn, digit?_hexDigit _ hn, ← under16 n hn]
      exact ih _ fun m hm => small m (List.mem_cons_of_mem _ hm)
  have written : (CellId.hex64 v).toList = ((List.range 16).map (nibble v)).map CellId.hexDigit := by
    simp [CellId.hex64, nibble, String.toList_ofList]
  rw [CellId.word?, written, read _ 0 (by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
    exact nibble_lt v i (List.mem_range.mp hi))]
  congr 1
  apply UInt64.toNat_inj.mp
  have same : ((List.range 16).map (nibble v)).map (·.toNat) = digits 16 v.toNat := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    exact nibble_toNat v i (List.mem_range.mp hi)
  have zero : (0 : UInt64).toNat = 0 := rfl
  rw [fold_toNat, same, zero, show join (digits 16 v.toNat) 0 = join (digits 16 v.toNat) from rfl, join_digits]
  have := UInt64.toNat_lt v
  omega

/-! ## A cell's id -/

/-- The characters of 64 bits written are sixteen digits. -/
theorem hex64_chars (v : UInt64) : (CellId.hex64 v).toList = (List.range 16).map fun i => CellId.hexDigit (nibble v i) := by
  simp [CellId.hex64, nibble, String.toList_ofList]

/-- **A cell's id, written and read back, is the id.** -/
theorem ofHex?_hex (c : CellId) : CellId.ofHex? c.hex = some c := by
  have len : ∀ v, (CellId.hex64 v).toList.length = 16 := by intro v; simp [hex64_chars]
  have chars : c.hex.toList = (CellId.hex64 c.hi).toList ++ (CellId.hex64 c.lo).toList := by
    simp [CellId.hex, String.toList_append]
  simp only [CellId.ofHex?, chars, List.length_append, len, List.take_left' (len c.hi), List.drop_left' (len c.hi),
    word?_hex64]
  rfl

/-- Every character of a cell's id written is a digit: a character a word
is made of, and not `x`. -/
theorem hex_chars (c : CellId) : ∀ ch ∈ c.hex.toList, wordChar ch = true ∧ ch ≠ 'x' := by
  intro ch h
  simp only [CellId.hex, String.toList_append, hex64_chars, List.mem_append, List.mem_map, List.mem_range] at h
  rcases h with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · rw [under16 _ (nibble_lt c.hi i hi)]; exact hexDigit_word _ (nibble_lt c.hi i hi)
  · rw [under16 _ (nibble_lt c.lo i hi)]; exact hexDigit_word _ (nibble_lt c.lo i hi)

/-- A cell's id is written as 32 characters. -/
theorem hex_length (c : CellId) : c.hex.toList.length = 32 := by
  simp [CellId.hex, String.toList_append, hex64_chars]

/-! ## A blob's bytes -/

/-- A byte as its two digits. -/
def byteChars (b : UInt8) : List Char := [CellId.hexDigit (b.toUInt64 >>> 4), CellId.hexDigit (b.toUInt64 &&& 15)]

/-- Bytes as their digits, two each. -/
def bytesChars (bs : List UInt8) : List Char := bs.flatMap byteChars

/-- Digits read as bytes, two each: none if one isn't a digit, or one is
left over. -/
def bytes? : List Char → Option (List UInt8)
  | [] => some []
  | a :: b :: rest => do
    let x ← CellId.digit? a
    let y ← CellId.digit? b
    return (x * 16 + y).toUInt8 :: (← bytes? rest)
  | [_] => none

/-- A byte's first digit: the byte over 16. -/
theorem high_toNat (b : UInt8) : (b.toUInt64 >>> 4).toNat = b.toNat / 16 := by
  rw [UInt64.toNat_shiftRight, UInt8.toNat_toUInt64, Nat.shiftRight_eq_div_pow]
  rfl

/-- A byte's second digit: what's left of the byte over 16. -/
theorem low_toNat (b : UInt8) : (b.toUInt64 &&& 15).toNat = b.toNat % 16 := by
  rw [UInt64.toNat_and, show (15 : UInt64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    UInt8.toNat_toUInt64]

theorem high_lt (b : UInt8) : (b.toUInt64 >>> 4).toNat < 16 := by
  have := UInt8.toNat_lt b
  rw [high_toNat]
  omega

theorem low_lt (b : UInt8) : (b.toUInt64 &&& 15).toNat < 16 := by
  rw [low_toNat]
  omega

/-- **Bytes, written and read back, are the bytes.** -/
theorem bytes?_bytesChars (bs : List UInt8) : bytes? (bytesChars bs) = some bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have back : ((b.toUInt64 >>> 4) * 16 + (b.toUInt64 &&& 15)).toUInt8 = b := by
      apply UInt8.toNat_inj.mp
      have := UInt8.toNat_lt b
      rw [UInt64.toNat_toUInt8, UInt64.toNat_add, UInt64.toNat_mul, high_toNat, low_toNat]
      show (b.toNat / 16 * 16 % 2 ^ 64 + b.toNat % 16) % 2 ^ 64 % 2 ^ 8 = b.toNat
      omega
    show bytes? (byteChars b ++ bytesChars bs) = some (b :: bs)
    simp only [byteChars, List.cons_append, List.nil_append, bytes?]
    rw [under16 _ (high_lt b), digit?_hexDigit _ (high_lt b), under16 _ (low_lt b), digit?_hexDigit _ (low_lt b),
      ← under16 _ (high_lt b), ← under16 _ (low_lt b), ih]
    show some (((b.toUInt64 >>> 4) * 16 + (b.toUInt64 &&& 15)).toUInt8 :: bs) = some (b :: bs)
    rw [back]

/-- Every character of bytes written is a digit. -/
theorem bytesChars_word (bs : List UInt8) : ∀ ch ∈ bytesChars bs, wordChar ch = true := by
  intro ch h
  simp only [bytesChars, List.mem_flatMap, byteChars, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨b, _, rfl | rfl⟩ := h
  · rw [under16 _ (high_lt b)]; exact (hexDigit_word _ (high_lt b)).1
  · rw [under16 _ (low_lt b)]; exact (hexDigit_word _ (low_lt b)).1

end Progred.Hex
