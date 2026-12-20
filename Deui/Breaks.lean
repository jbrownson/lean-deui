import Deui.Font

/-!
Where a caret can stand, where words are and where a line can break.
Unicode has rules for these (a letter and its accents are one place to a reader, and so
is an emoji made of several characters), and ICU, which the native side
asks (native/text.c), follows them. Places are counted in characters from
the text's start.

What's built on ICU's answers here is clamped, so that the laws below hold
whatever it says: a step back doesn't go forward, and a step forward goes
forward and stays in the text.
-/

namespace Deui.Breaks

@[extern "deui_text_breaks"]
private opaque textBreaks (kind : UInt8) (text : @& String) : Array Nat

/-- The places a caret can stand in a text, in order. -/
def stops (text : String) : List Nat := (textBreaks 0 text).toList

/-- A text's words, each from its start to its end, in order: what's
between them, spaces and punctuation, is left out. -/
def words (text : String) : List (Nat × Nat) :=
  let rec pairs : List Nat → List (Nat × Nat)
    | a :: b :: rest => (a, b) :: pairs rest
    | _ => []
  pairs (textBreaks 1 text).toList

private def cutLine : List Nat → Nat → List Char → List String
  | [], _, rest => [String.ofList rest]
  | stop :: stops, start, rest =>
    let n := stop - start
    String.ofList (rest.take n) :: cutLine stops stop (rest.drop n)

/-- The pieces of one hard line between Unicode line breaks. Keep spaces
with the preceding word and indentation with the first word. Even a
blank line has a piece, so it keeps its height. -/
def linePieces (text : String) : List String :=
  let indent := (text.takeWhile Char.isWhitespace).positions.length
  let cuts := (textBreaks 2 text).toList.filter fun i => indent < i && i < text.length
  cutLine cuts 0 text.toList

/-- Wrapping can use any breaks ICU supplies without losing, duplicating
or reordering the text. -/
theorem linePieces_complete (text : String) :
    (linePieces text).flatMap String.toList = text.toList := by
  have split : ∀ cuts start rest, (cutLine cuts start rest).flatMap String.toList = rest := by
    intro cuts
    induction cuts with
    | nil => simp [cutLine]
    | cons i cuts ih => simp [cutLine, ih]
  exact split _ _ _

/-- The next place a caret can stand after `i`: the text's end, if none. -/
def next (text : String) (i : Nat) : Nat :=
  min text.length (max (i + 1) (((stops text).find? (i < ·)).getD text.length))

/-- The place a caret can stand before `i`: the text's start, if none. -/
def prev (text : String) (i : Nat) : Nat :=
  min (i - 1) ((((stops text).filter (· < i)).getLast?).getD 0)

/-- The end of the word `i` is in or before: the text's end, if none. -/
def wordEnd (text : String) (i : Nat) : Nat :=
  min text.length (max (i + 1) ((((words text).map (·.2)).find? (i < ·)).getD text.length))

/-- The start of the word `i` is in or after: the text's start, if none. -/
def wordStart (text : String) (i : Nat) : Nat :=
  min (i - 1) (((((words text).map (·.1)).filter (· < i)).getLast?).getD 0)

/-- The word at `i`, from its start to its end; between words, what's
between them. -/
def wordAt (text : String) (i : Nat) : Nat × Nat :=
  let i := min i text.length
  match (words text).find? fun w => w.1 ≤ i && i < w.2 with
  | some w => (w.1, min text.length w.2)
  | none =>
    let from_ := ((((words text).map (·.2)).filter (· ≤ i)).getLast?).getD 0
    let to := (((words text).map (·.1)).find? (i ≤ ·)).getD text.length
    (min i from_, min text.length (max i to))

/-- The place a caret can stand nearest to `x`, by where carets stand
(`Font.carets`): the first of them, between two as near. -/
def nearest (text : String) (carets : Array Nat) (x : Nat) : Nat :=
  let far (i : Nat) : Nat := let c := carets.getD i 0; if c ≤ x then x - c else c - x
  let best := (stops text).foldl (fun best i => if far i < far best then i else best) 0
  min text.length best

/-- A step back doesn't go forward. -/
theorem prev_le (text : String) (i : Nat) : prev text i ≤ i :=
  Nat.le_trans (Nat.min_le_left _ _) (Nat.sub_le i 1)

/-- A step back from past the start goes back. -/
theorem prev_lt (text : String) (i : Nat) (h : 0 < i) : prev text i < i :=
  Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by omega)

/-- A step forward stays in the text. -/
theorem next_le (text : String) (i : Nat) : next text i ≤ text.length := Nat.min_le_left _ _

/-- A step forward from before the end goes forward. -/
theorem lt_next (text : String) (i : Nat) (h : i < text.length) : i < next text i := by
  unfold next; omega

theorem wordStart_le (text : String) (i : Nat) : wordStart text i ≤ i :=
  Nat.le_trans (Nat.min_le_left _ _) (Nat.sub_le i 1)

theorem wordEnd_le (text : String) (i : Nat) : wordEnd text i ≤ text.length := Nat.min_le_left _ _

theorem nearest_le (text : String) (carets : Array Nat) (x : Nat) : nearest text carets x ≤ text.length :=
  Nat.min_le_left _ _

end Deui.Breaks
