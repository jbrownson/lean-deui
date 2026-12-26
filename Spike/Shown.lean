import Progred.Window

/-! What a window draws of its document, as plain text: for looking at a
page with no window. -/

open Deui Deui.Boxes Progred

/-- The text something placed draws, each piece with where its baseline
starts: a text, a delimiter as its character, and `_` for a leaf that
draws an outline and no text, which is an empty frame. -/
def bitsOf (placed : Boxes.Placed Mark) : List (Point × String) :=
  placed.leaves.flatMap fun (origin, _, shapes) =>
    let said := shapes.filterMap fun
      | .text start _ _ _ text =>
        if text.isEmpty then none
        -- A subscript shares its box's baseline in plain text. A drawing
        -- contains other shapes and keeps its labels' own coordinates.
        else if start.y.count > 0 && shapes.tail.isEmpty then some (origin, " " ++ text)
        else some (origin + start, text)
      | .delimiter start delim closing .. =>
        some (origin + start, match delim, closing with
          | .paren, false => "(" | .paren, true => ")"
          | .bracket, false => "[" | .bracket, true => "]"
          | .brace, false => "{" | .brace, true => "}")
      | _ => none
    let outlined := shapes.any fun | .fill .. | .stroke .. | .raster .. => true | _ => false
    if said.isEmpty && outlined then [(origin, "_")] else said

/-- Pieces of text as lines: those on a baseline are a line, left to
right, after a space for each 9 pixels the first is in by. -/
def linesOf (bits : List (Point × String)) : List String :=
  let sorted := bits.mergeSort fun a b =>
    a.1.y.count < b.1.y.count || (a.1.y.count == b.1.y.count && a.1.x.count ≤ b.1.x.count)
  let rec go : List (Point × String) → Option Int → String → List String
    | [], _, line => [line]
    | (at_, text) :: rest, some y, line =>
      if at_.y.count == y then go rest (some y) (line ++ text)
      else line :: go rest (some at_.y.count) ("".pushn ' ' (at_.x.count.toNat / 9) ++ text)
    | (at_, text) :: rest, none, _ => go rest (some at_.y.count) ("".pushn ' ' (at_.x.count.toNat / 9) ++ text)
  if sorted.isEmpty then [] else go sorted none ""

/-- What's placed, as lines of plain text. -/
def plainOf (placed : Boxes.Placed Mark) : List String := linesOf (bitsOf placed)

/-- The text drawn in the rooms of the values evaluations' errors are
about. -/
def failedIn (placed : Boxes.Placed Mark) : List String :=
  let bits := bitsOf placed
  placed.rooms.filterMap fun (mark, at_, room) =>
    match mark with
    | .occ o _ =>
      if o.failed then
        some (String.join ((bits.filter fun (p, _) => room.holds (p - at_)).map (·.2)))
      else none
    | _ => none
