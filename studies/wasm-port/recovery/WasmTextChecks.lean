import Progred.Form
import Deui.Field
import Lean.Data.Json

/-! Runtime checks through the actual browser externs and Lean field/layout
operations. The original Font/Breaks definitions and theorems remain intact.
Width-aware overlong-piece fallback is a candidate Lean helper, not a JS
replacement for Form.box selection; the current guarded wrapped-line law
applies when each chosen piece fits. -/
open Lean Deui Progred
namespace Progred.WasmTextChecks

private def cuts : List Nat → Nat → List Char → List String
  | [], _, rest => [String.ofList rest]
  | stop :: stops, start, rest =>
    let n := stop - start
    String.ofList (rest.take n) :: cuts stops stop (rest.drop n)

private theorem cuts_complete (stops : List Nat) (start : Nat) (rest : List Char) :
    (cuts stops start rest).flatMap String.toList = rest := by
  induction stops generalizing start rest with
  | nil => simp [cuts]
  | cons stop stops ih => simp [cuts, ih]

/-- If a preferred word piece cannot fit, split it at actual grapheme
boundaries. A later width-aware flow may pack those pieces without ever
splitting an accent or emoji. Any one grapheme wider than room necessarily
overflows. No assumption about the FFI is needed for text preservation. -/
def piecesWithin (font : Font) (size room : UInt32) (s : String) : List String :=
  (Breaks.linePieces s).flatMap fun p =>
    if font.width size p ≤ room.toNat then [p]
    else cuts ((Breaks.stops p).filter fun i => 0 < i && i < p.length) 0 p.toList

private theorem within_complete (font : Font) (size room : UInt32) (s : String) :
    (piecesWithin font size room s).flatMap String.toList = s.toList := by
  have same : ∀ ps : List String,
      (ps.flatMap fun p => if font.width size p ≤ room.toNat then [p]
        else cuts ((Breaks.stops p).filter fun i => 0 < i && i < p.length) 0 p.toList).flatMap String.toList =
      ps.flatMap String.toList := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p rest ih =>
      by_cases h : font.width size p ≤ room.toNat
      · simp [h, ih]
      · simp [h, cuts_complete, ih, List.flatMap_append]
  unfold piecesWithin
  rw [same]
  exact Breaks.linePieces_complete s

def check : Json := Id.run do
  let text := "Aé👩‍💻Z"
  let stops := Breaks.stops text
  let carets := Font.sans.carets 25 text
  let width := Font.sans.width 25 text
  let field := (Deui.Field.of text).to 6
  let noEmoji := field.erase (Breaks.prev text field.caret)
  let noAccent := noEmoji.erase (Breaks.prev noEmoji.text noEmoji.caret)
  let near := Breaks.nearest text carets (carets.getD 3 0)
  let wrapped := "one superlongword 👩‍💻 é end"
  let pieces := piecesWithin .sans 25 100 wrapped
  let joined := pieces.flatMap String.toList == wrapped.toList
  let fit := pieces.all fun p =>
    Font.sans.width 25 p ≤ 100 || (Breaks.stops p).length ≤ 2
  let graphemes := stops == [0, 1, 3, 6, 7] && Breaks.stops "a\r\nb" == [0, 1, 3, 4]
  let caretOK := carets.size == 8 && carets.getD 0 1 == 0 &&
    carets.getD 7 0 == width && near == 3
  let fieldOK := noEmoji.text == "AéZ" && noAccent.text == "AZ"
  return Json.mkObj [
    ("verified", toJson (graphemes && caretOK && fieldOK && joined && fit)),
    ("stops", toJson stops), ("carets", toJson carets),
    ("fieldOK", toJson fieldOK), ("wrappedPieces", toJson pieces),
    ("wrappedComplete", toJson joined), ("wrappedFits", toJson fit),
    ("width", toJson width)]
end Progred.WasmTextChecks
