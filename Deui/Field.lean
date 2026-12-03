/-!
A line of text being edited: the text, a caret in it, and an anchor, the
other end of what's selected (where the caret is, when nothing is). Places
are counted in characters from the text's start.

The steps here are told where to go (`to`), and what's selected is replaced
(`put`) or taken away (`erase`): which places a caret can stand at, and
where words are, is asked elsewhere (`Deui/Breaks.lean`), and no law here
depends on the answer.
-/

namespace Deui

structure Field where
  text : String
  caret : Nat
  /-- The other end of what's selected. -/
  anchor : Nat := caret
  deriving DecidableEq, Inhabited, Repr

namespace Field

/-- A text with the caret at its end, and nothing selected. -/
def of (text : String) : Field := { text, caret := text.length }

/-- A field's caret and anchor are in its text. -/
def ok (f : Field) : Prop := f.caret ≤ f.text.length ∧ f.anchor ≤ f.text.length

/-- Where what's selected starts, and where it ends. -/
def lo (f : Field) : Nat := min f.caret f.anchor
def hi (f : Field) : Nat := max f.caret f.anchor

def selecting (f : Field) : Bool := f.caret != f.anchor

/-- What's selected. -/
def selected (f : Field) : String := String.ofList ((f.text.toList.drop f.lo).take (f.hi - f.lo))

/-- The caret moved to a place, kept in the text; what's selected reaches
from where it was anchored if `extend`, and else is nothing. -/
def to (f : Field) (i : Nat) (extend : Bool := false) : Field :=
  let caret := min i f.text.length
  { f with caret, anchor := if extend then f.anchor else caret }

/-- All of the text selected, the caret at its end. -/
def all (f : Field) : Field := { f with caret := f.text.length, anchor := 0 }

/-- What's selected replaced by a text, the caret after it: with nothing
selected, the text goes in at the caret. -/
def put (f : Field) (s : String) : Field :=
  { text := String.ofList (f.text.toList.take f.lo ++ s.toList ++ f.text.toList.drop f.hi),
    caret := f.lo + s.length, anchor := f.lo + s.length }

/-- What's selected taken away; with nothing selected, what's between the
caret and a place. -/
def erase (f : Field) (to : Nat) : Field :=
  if f.selecting then f.put "" else ({ f with anchor := min to f.text.length }).put ""

/-- A text with its caret at the end is in order. -/
theorem of_ok (text : String) : (of text).ok := ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- Moving the caret keeps it and the anchor in the text. -/
theorem to_ok (f : Field) (i : Nat) (extend : Bool) (h : f.ok) : (f.to i extend).ok := by
  refine ⟨Nat.min_le_right _ _, ?_⟩
  show (if extend then f.anchor else min i f.text.length) ≤ f.text.length
  split
  · exact h.2
  · exact Nat.min_le_right _ _

theorem all_ok (f : Field) : f.all.ok := ⟨Nat.le_refl _, Nat.zero_le _⟩

/-- What a replacement leaves: the text before what was selected, the text
put, and the text after. -/
theorem put_text (f : Field) (s : String) :
    (f.put s).text.toList = f.text.toList.take f.lo ++ s.toList ++ f.text.toList.drop f.hi := by
  simp [put]

/-- After a replacement nothing is selected. -/
theorem put_selecting (f : Field) (s : String) : (f.put s).selecting = false := by
  simp [put, selecting]

/-- A replacement keeps the caret in the text: it's right after what was
put. -/
theorem put_ok (f : Field) (s : String) (h : f.ok) : (f.put s).ok := by
  have lo_le : f.lo ≤ f.text.toList.length := by
    have := h.1; simp only [String.length_toList] at *; exact Nat.le_trans (Nat.min_le_left _ _) this
  have : (f.put s).caret ≤ (f.put s).text.length := by
    rw [← String.length_toList, put_text]
    simp only [put, List.length_append, List.length_take, String.length_toList] at *
    omega
  exact ⟨this, this⟩

/-- What's selected, put where it is, leaves the text as it was. -/
theorem put_selected (f : Field) : (f.put f.selected).text = f.text := by
  have lo_hi : f.lo ≤ f.hi := Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_left _ _)
  have rest : f.text.toList.drop f.hi = (f.text.toList.drop f.lo).drop (f.hi - f.lo) := by
    rw [List.drop_drop]; congr 1; omega
  apply String.toList_injective
  rw [put_text]
  simp only [selected, String.toList_ofList]
  rw [List.append_assoc, rest, List.take_append_drop, List.take_append_drop]

/-- Taking away keeps the caret in the text. -/
theorem erase_ok (f : Field) (to : Nat) (h : f.ok) : (f.erase to).ok := by
  unfold erase
  split
  · exact put_ok f "" h
  · exact put_ok _ "" ⟨h.1, Nat.min_le_right _ _⟩

end Field

end Deui
