import Deui.Placed
import Deui.Stops
import Deui.Screen

/-!
Boxes in a window: a heading, a paragraph that wraps, and a list of lists
that's on one line where it fits and stacked where it doesn't. The arrows
and Tab move what's chosen, a click chooses, and the window's width
settles the forms. The window measures in pixels, and every length here
is stated in units and scaled by the window's density.

It's drawn from nothing after each event: boxes, the forms chosen for the
width, their places, and the scene. Nothing is kept between events but
the state.
-/

namespace Examples.Boxes

open Deui Deui.Boxes

inductive Item where
  | word (text : String)
  | list (name : String) (items : List Item)

def sample : Item :=
  .list "notebook" [
    .list "points" [.word "origin", .word "corner", .word "middle"],
    .list "sizes" [.word "width", .word "ascent", .word "descent"],
    .word "baseline",
    .list "forms" [.list "row" [.word "baseline", .word "center", .word "top"], .word "column", .word "layers",
      .word "flow", .word "either"]]

def ink : UInt32 := 0xE6E6E6
def dim : UInt32 := 0x9AA0A6
def name : UInt32 := 0x8AB4F8
def chosenColor : UInt32 := 0x8AB4F8
def background : UInt32 := 0x202124

/-- A box with room around it, and an outline in that room when it's the
one chosen. The outline is a leaf that asks for nothing and draws around
the room it's given. -/
def outlined (d : Density) (on : Bool) (b : Box (List Nat)) : Box (List Nat) :=
  let room := d.px 3
  .layers [
    .leaf ⟨0, 0, 0⟩ fun given =>
      if on then [frame 0 (-(given.ascent : Offset)) given.width given.height (d.px 4) (d.px 1) chosenColor] else [],
    .pad room room room room b]

mutual
/-- An item's box, marked with its path. A list is on one line, or its
name over its items, indented. -/
def view (d : Density) (chosen : List Nat) (path : List Nat) : Item → Box (List Nat)
  | .word t => .marked path (outlined d (chosen == path) (.text .sans (d.px 15) ink t))
  | .list n items =>
    let kids := views d chosen path 0 items
    let head := Box.text .sans (d.px 15) name n
    let mark t := Box.text .mono (d.px 15) dim t
    .marked path (outlined d (chosen == path) (.either
      [.row .baseline (d.px 2) ([head, mark " ["] ++ kids.intersperse (mark ",") ++ [mark "]"])]
      (.column (d.px 2) [] head (kids.map (.pad (d.px 18) 0 0 0)))))

def views (d : Density) (chosen : List Nat) (path : List Nat) : Nat → List Item → List (Box (List Nat))
  | _, [] => []
  | i, item :: rest => view d chosen (path ++ [i]) item :: views d chosen path (i + 1) rest
end

def words : List String :=
  "Asking goes up and giving goes down: a leaf asks for room, what's built of leaves asks for what they come to, and the width there is settles every choice of form.".splitOn " "

/-- The page: a heading in two sizes on one baseline, a paragraph, and the
items. -/
def page (d : Density) (chosen : List Nat) : Box (List Nat) :=
  .column (d.px 14) []
    (.row .baseline (d.px 10) [.text .sans (d.px 28) ink "Boxes", .text .sans (d.px 13) dim "two sizes, one baseline"])
    [.flow (d.px 4) (d.px 3) (words.map (.text .sans (d.px 14) dim)),
     view d chosen [] sample]

structure State where
  chosen : List Nat
  width : Pixels
  d : Density

def margin (s : State) : Pixels := s.d.px 20

def laid (s : State) : Chosen (List Nat) :=
  (page s.d s.chosen).chosen (s.width - margin s - margin s) (s.d.px 640)

/-- Where the page's baseline starts in the window. -/
def origin (s : State) : Point := ⟨margin s, margin s + (laid s).extent.ascent⟩

def scene (s : State) : Scene :=
  (laid s).place.scene.translate (origin s).x.count.toInt32 (origin s).y.count.toInt32

/-- The stop after `p` among `stops`, or before it; the first if `p`
isn't one. -/
def next (back : Bool) (stops : List (List Nat)) (p : List Nat) : List Nat :=
  let stops := if back then stops.reverse else stops
  match stops.dropWhile (· != p) with
  | _ :: q :: _ => q
  | _ => stops.headD p

def step (s : State) : App.Event → State
  | .resize width _ => { s with width := .ofDevice width.toNat }
  | .density d => { s with d }
  | .press x y _ true _ _ =>
    let at_ : Point := ⟨.ofDevice x.floor.toInt64.toInt, .ofDevice y.floor.toInt64.toInt⟩
    match (laid s).place.marksAt (at_ - origin s) with
    | m :: _ => { s with chosen := m }
    | [] => s
  | .key code true mods =>
    let stops := (laid s).stops some
    if code == 9 then
      { s with chosen := next (App.Mods.has mods App.Mods.shift) ((laid s).tabStops some) s.chosen }
    else
      match stops.arrows s.chosen with
      | some to =>
        let go := if code == 63232 then to.up else if code == 63233 then to.down
          else if code == 63234 then to.left else if code == 63235 then to.right else none
        { s with chosen := go.getD s.chosen }
      | none => s
  | _ => s

partial def loop (w : Screen.Window) (s : State) : IO Unit := do
  w.setScene (scene s)
  w.draw background
  let es ← w.events
  unless es.any (· matches .close) do
    loop w (es.foldl step s)

end Examples.Boxes

open Examples.Boxes in
def main : IO Unit := do
  let w ← Deui.Screen.Window.open "boxes" 560 420 (pixels := true)
  let (width, _) ← w.size
  loop w { chosen := [0], width, d := ← w.density }
  w.close
