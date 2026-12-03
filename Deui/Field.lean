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

/-- Nothing selected, the caret where it is. -/
def collapse (f : Field) : Field := { f with anchor := f.caret }

/-- From one place to another selected, the caret at the second. -/
def span (f : Field) (anchor caret : Nat) : Field := (f.to anchor).to caret true

/-- A press at a place, with the word that's there, as its start and its
end. The first press of a row puts the caret there, or with `extend`
(Shift) reaches what's selected to there; the second selects the word, and
the third all the text. A press after the third is a first again. -/
def pressed (f : Field) (i : Nat) (word : Nat × Nat) (clicks : Nat) (extend : Bool := false) : Field :=
  if clicks == 2 then f.span word.1 word.2
  else if clicks == 3 then f.all
  else f.to i extend

/-- The pointer moved while held down, to a place with the word that's
there. `from_` is where the press was and the word there, and `clicks`
which press of a row it was. After a first press, what's selected reaches
from where it was anchored to the pointer; after a second, it's the word
pressed and every word as far as the pointer's, the caret at the far end;
after a third it stays all the text. -/
def dragged (f : Field) (from_ : Nat × Nat) (i : Nat) (word : Nat × Nat) (clicks : Nat) : Field :=
  if clicks == 2 then
    if i < from_.1 then f.span from_.2 (min word.1 from_.1) else f.span from_.1 (max word.2 from_.2)
  else if clicks == 3 then f.all
  else f.to i true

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

theorem collapse_ok (f : Field) (h : f.ok) : f.collapse.ok := ⟨h.1, h.1⟩

theorem span_ok (f : Field) (anchor caret : Nat) (h : f.ok) : (f.span anchor caret).ok :=
  to_ok _ _ _ (to_ok _ _ _ h)

/-- A press, of any place and any word, keeps the caret and the anchor in
the text. -/
theorem pressed_ok (f : Field) (i : Nat) (word : Nat × Nat) (clicks : Nat) (extend : Bool) (h : f.ok) :
    (f.pressed i word clicks extend).ok := by
  unfold pressed
  split
  · exact span_ok _ _ _ h
  · split
    · exact all_ok f
    · exact to_ok _ _ _ h

/-- The second press of a row selects the word there, and only that. -/
theorem pressed_word (f : Field) (i : Nat) (word : Nat × Nat) (extend : Bool)
    (h : word.1 ≤ word.2) (h' : word.2 ≤ f.text.length) :
    (f.pressed i word 2 extend).lo = word.1 ∧ (f.pressed i word 2 extend).hi = word.2 := by
  simp only [pressed, span, to, lo, hi]
  constructor <;> simp <;> omega

/-- The third selects all of the text. -/
theorem pressed_all (f : Field) (i : Nat) (word : Nat × Nat) (extend : Bool) :
    (f.pressed i word 3 extend).lo = 0 ∧ (f.pressed i word 3 extend).hi = f.text.length := by
  simp [pressed, all, lo, hi]

/-- The pointer moved while held after a second press, wherever it's
moved to, leaves the word that was pressed selected, with whatever more. -/
theorem dragged_word (f : Field) (from_ : Nat × Nat) (i : Nat) (word : Nat × Nat)
    (h : from_.1 ≤ from_.2) (h' : from_.2 ≤ f.text.length) :
    (f.dragged from_ i word 2).lo ≤ from_.1 ∧ from_.2 ≤ (f.dragged from_ i word 2).hi := by
  by_cases c : i < from_.1 <;> simp [dragged, span, to, lo, hi, c] <;> omega

/-- And to the pointer's word, when that's a word of the text: back to
its start, or on to its end. -/
theorem dragged_reach (f : Field) (from_ : Nat × Nat) (i : Nat) (word : Nat × Nat)
    (h : from_.1 ≤ from_.2) (h' : from_.2 ≤ f.text.length) (w : word.2 ≤ f.text.length) :
    (f.dragged from_ i word 2).lo ≤ word.1 ∨ word.2 ≤ (f.dragged from_ i word 2).hi := by
  by_cases c : i < from_.1 <;> simp [dragged, span, to, lo, hi, c] <;> omega

/-- So does the pointer moved while held. -/
theorem dragged_ok (f : Field) (from_ : Nat × Nat) (i : Nat) (word : Nat × Nat) (clicks : Nat) (h : f.ok) :
    (f.dragged from_ i word clicks).ok := by
  unfold dragged
  split
  · split <;> exact span_ok _ _ _ h
  · split
    · exact all_ok f
    · exact to_ok _ _ _ h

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
