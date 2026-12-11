import Progred.Boxed
import Progred.Moves
import Progred.Editor
import Spike.Selections
import Deui.Placed
import Deui.Stops
import Deui.Screen

/-!
The projection as boxes (`Progred/Boxed.lean`), tried. `progred_boxes`
with a file shows it in a window that measures in pixels: the arrow keys
and Tab move the selection through the stops of the layout chosen
(`Progred/Moves.lean`), a press selects what's under the pointer, what's
selected is outlined and scrolled to, the wheel scrolls, and the width
settles the forms. Nothing is edited.

With `check` and files, it says whether the boxes mark the occurrences
the text in lines does, with nothing selected and with each of the
selections their occurrences give (`widths` is the first of those alone,
for a long file). With `walk`, a file and a width, whether the keys go
through the selections they do by lines. With `time`, a file and a
width, what laying it out from nothing takes.
-/

open Deui Deui.Boxes Progred

def look (d : Density) : Look := { density := d, color := Editor.color }

/-- The occurrences the arrows stop at in a part, as text in lines has
them. -/
def oldStops (doc : Document) (entry : Display.Entry) (seen : Display.Seen) : List Occ :=
  (Display.part (Display.input seen (Display.item (fun c => doc.cells[c]?) entry))).flatMap fun l =>
    l.cells.filterMap fun s => if s.start then s.occ else none

/-- And as the boxes chosen for a width mark them. -/
def newStops (doc : Document) (entry : Display.Entry) (seen : Display.Seen) (width : Nat) : List Occ :=
  let d : Density := ⟨1, 1⟩
  let box := Boxed.part (look d) (Display.input seen (Display.item (fun c => doc.cells[c]?) entry))
  (box.chosen (d.px width) (d.px 720)).val.marks.filterMap fun m => if m.stop then some m.occ else none

/-- Whether two lists hold the same things as often. -/
def sameCounts (a b : List Occ) : Bool :=
  a.length == b.length && a.all fun o => a.count o == b.count o

def describe (o : Occ) : String := s!"{repr o.kind} at {o.path.length} steps"

def check (path : String) (selected : Bool := true) : IO Unit := do
  match ← GidText.parse (← IO.FS.readFile path) with
  | .error e => IO.println s!"{path}: {e}"
  | .ok doc =>
    let parts := Display.entries doc.root
    let mut same := 0
    let mut tried := 0
    let mut agreed := 0
    let mut shown := 0
    for part in parts do
      let old := oldStops doc part {}
      for width in [960, 240] do
        let new := newStops doc part {} width
        if sameCounts old new then same := same + 1
        else if shown < 4 then
          shown := shown + 1
          IO.println s!"    at {width}: only in lines: {(old.filter (!new.contains ·)).map describe}; only in boxes: {(new.filter (!old.contains ·)).map describe}"
      for o in (if selected then old.eraseDups.take 40 else []) do
        for sel in selectionsAt o do
          let seen : Display.Seen := { selection := some sel }
          let old := oldStops doc part seen
          let new := newStops doc part seen 960
          tried := tried + 1
          if sameCounts old new then agreed := agreed + 1
          else if shown < 8 then
            shown := shown + 1
            IO.println s!"    selected {repr sel.stage} at a {repr o.kind}: only in lines: {(old.filter (!new.contains ·)).map describe}; only in boxes: {(new.filter (!old.contains ·)).map describe}"
    IO.println s!"{path}: {same} of {2 * parts.length} parts at two widths mark the same stops; {agreed} of {tried} with something selected"

mutual
def count : Box Mark → Nat
  | .leaf .. => 1
  | .row _ _ kids => 1 + counts kids
  | .rowTop _ before on after => 1 + counts before + count on + counts after
  | .column _ above on below => 1 + counts above + count on + counts below
  | .layers kids => 1 + counts kids
  | .pad _ _ _ _ kid => 1 + count kid
  | .flow _ _ kids => 1 + counts kids
  | .either preferred last => 1 + counts preferred + count last
  | .marked _ kid => 1 + count kid
def counts : List (Box Mark) → Nat
  | [] => 0
  | b :: bs => count b + counts bs
end

mutual
def sceneSize : Scene → Nat
  | .group _ _ cs => 1 + sceneSizes cs
  | _ => 1
def sceneSizes : List Scene → Nat
  | [] => 0
  | c :: cs => sceneSize c + sceneSizes cs
end

def micros (a b : Nat) : String := s!"{(b - a) / 1000} µs"

def time (path : String) (width : Nat) : IO Unit := do
  match ← GidText.parse (← IO.FS.readFile path) with
  | .error e => IO.println s!"{path}: {e}"
  | .ok doc =>
    let d : Density := ⟨1, 1⟩
    for _ in [0, 1] do
      let t0 ← IO.monoNanosNow
      let box := Boxed.page (look d) doc {}
      IO.println s!"{path}: boxes that ask {box.natural.height.count} high"
      let t1 ← IO.monoNanosNow
      IO.println s!"  asks {box.natural.width.count} wide, at least {box.least.count}"
      let t2 ← IO.monoNanosNow
      let chosen := box.chosen (d.px width) (d.px 720)
      IO.println s!"  chosen: {count chosen.val} boxes, {chosen.extent.width.count} by {chosen.extent.height.count}"
      let t3 ← IO.monoNanosNow
      IO.println s!"  scene: {sceneSize chosen.place.scene} parts"
      let t4 ← IO.monoNanosNow
      IO.println s!"  stops: {(chosen.stops fun (m : Mark) => if m.stop then some m.occ else none).order.length}"
      let t5 ← IO.monoNanosNow
      IO.println s!"  boxes {micros t0 t1}, asking {micros t1 t2}, choosing {micros t2 t3}, placing and the scene {micros t3 t4}, stops {micros t4 t5}"

/-! ## The window -/

structure State where
  m : Model
  d : Density
  width : Pixels
  height : Pixels
  /-- How far down the page, with its margins, the window's top is. -/
  scroll : Offset := 0
  pointer : Option Point := none

def selectedOutline : Boxed.Outline := ⟨Editor.wash, Editor.accent, 5⟩
def hoverOutline : Boxed.Outline := ⟨Editor.hoverWash, Editor.hoverRing, 3⟩

def margin (s : State) : Pixels := s.d.px 20

def chosenFor (s : State) : Chosen Mark :=
  (Boxed.page (look s.d) s.m.doc s.m.seen).chosen (s.width - margin s - margin s) (s.d.px 720)

/-- Where the page's baseline starts, from the window's top left. -/
def origin (s : State) (c : Chosen Mark) : Point := ⟨margin s, (margin s : Offset) + c.extent.ascent - s.scroll⟩

/-- A scroll kept within the page. -/
def within (s : State) (c : Chosen Mark) (scroll : Offset) : Offset :=
  let most : Int := (c.extent.height + margin s + margin s).count - s.height.count
  .ofDevice (max 0 (min scroll.count most))

/-- The window scrolled so the selection shows, with a little room round
it. -/
def revealing (s : State) : State :=
  let c := chosenFor s
  match Boxed.selectedRoom s.m c.place with
  | none => s
  | some (at_, room) =>
    let room_ : Offset := s.d.px 8
    let baseline : Offset := (margin s : Offset) + c.extent.ascent + at_.y
    { s with scroll := within s c (revealed s.scroll s.height (baseline - room.ascent - room_) (baseline + room.descent + room_)) }

def pointAt (x y : Float) : Point := ⟨.ofDevice x.floor.toInt64.toInt, .ofDevice y.floor.toInt64.toInt⟩

def step (s : State) : App.Event → State
  | .resize width height => { s with width := .ofDevice width.toNat, height := .ofDevice height.toNat }
  | .density d => { s with d }
  | .move x y => { s with pointer := some (pointAt x y) }
  | .leave => { s with pointer := none }
  | .scroll _ _ _ dy =>
    { s with scroll := within s (chosenFor s) (s.scroll - .ofDevice (dy * (s.d.px 40).count.toFloat).toInt64.toInt) }
  | .press x y 0 true _ _ =>
    let c := chosenFor s
    revealing { s with m := (Boxed.pressed s.m c.place (pointAt x y - origin s c)).taken }
  | .key code true mods =>
    let c := chosenFor s
    let arrow : Option Boxed.Arrow :=
      if code == Model.keyLeft then some .left else if code == Model.keyRight then some .right
      else if code == Model.keyUp then some .up else if code == Model.keyDown then some .down else none
    match arrow with
    | some arrow => revealing { s with m := (Boxed.arrowed s.m c arrow).taken }
    | none =>
      if code == Model.keyTab then
        revealing { s with m := (Boxed.tabbed s.m c !(App.Mods.has mods App.Mods.shift)).taken }
      else if code == Model.keyEscape then { s with m := (s.m.change (.select none)).taken }
      else s
  | _ => s

/-- The page, with what's selected outlined under it, and what the
pointer is on. -/
def scene (s : State) : Scene :=
  let c := chosenFor s
  let placed := c.place
  let o := origin s c
  let hover :=
    match s.pointer.bind fun p => Boxed.under placed (p - o) with
    | some (mark, at_, room) => if Boxed.isSelected s.m mark.occ then [] else hoverOutline.shapes s.d at_ room
    | none => []
  let selected := Boxed.outlines selectedOutline s.d placed fun mark => mark.stop && Boxed.isSelected s.m mark.occ
  (Scene.group 0 0 ((hover ++ selected).map .shape ++ [placed.scene])).translate o.x.count.toInt32 o.y.count.toInt32

partial def loop (w : Screen.Window) (s : State) : IO Unit := do
  w.setScene (scene s)
  w.draw Editor.paper
  let es ← w.events
  unless es.any (· matches .close) do
    loop w (es.foldl step s)

/-! ## Walking, with no window -/

def named : Option Selection → String
  | none => "nothing"
  | some sel =>
    let steps := sel.path.map fun
      | .key c => c.short
      | .element _ => "#"
      | .follow => "→"
    let editing := match sel.editing with
      | some (.line caret _ rested) => s!" caret {caret}{if rested then " rested" else ""}"
      | some (.query ..) => " query"
      | some (.draft ..) => " draft"
      | none => ""
    s!"{repr sel.stage} {" ".intercalate steps}{editing}"

/-- The selections a key gives one after another, from nothing selected,
until it gives nothing new or `most` were given. -/
def walked (most : Nat) (key : Model → Model) (m : Model) : List (Option Selection) :=
  let rec go : Nat → Model → List (Option Selection) → List (Option Selection)
    | 0, _, seen => seen.reverse
    | n + 1, m, seen =>
      let next := (key m).taken
      if next.selection == m.selection || next.selection.isNone then seen.reverse
      else go n next (next.selection :: seen)
  go most m []

/-- Whether Right and Tab, pressed from nothing selected, go through the
same selections reading the boxes as reading the text in lines, and how
far in the same order (Right's isn't meant to be: by boxes a value comes
before what's in it, and by lines where its own text starts); and
whether Left from each takes Right back. -/
def walk (path : String) (width : Nat) : IO Unit := do
  match ← GidText.parse (← IO.FS.readFile path) with
  | .error e => IO.println s!"{path}: {e}"
  | .ok doc =>
    let d : Density := ⟨1, 1⟩
    let m : Model := { doc }
    let boxes (m : Model) : Chosen Mark := (Boxed.page (look d) m.doc m.seen).chosen (d.px width) (d.px 720)
    for (key, old, new) in [
        ("Right", fun (m : Model) => m.step Model.Layout.of true Model.isPlace true, fun (m : Model) => Boxed.arrowed m (boxes m) .right),
        ("Tab", fun (m : Model) => m.step Model.Layout.of true Model.isTabStop, fun (m : Model) => Boxed.tabbed m (boxes m) true)] do
      let lines := walked 5000 old m
      let boxed := walked 5000 new m
      let same := (lines.zip boxed).takeWhile (fun (a, b) => a == b) |>.length
      let both := lines.all (fun a => lines.count a == boxed.count a) && boxed.all (fun b => lines.contains b)
      IO.println s!"{path} at {width}: {key} goes through {boxed.length} selections by boxes, {lines.length} by lines; {if both then "the same ones" else "not the same ones"}, in the same order for the first {same}"
      if !both then
        for a in (lines.filter (!boxed.contains ·)).take 3 do IO.println s!"    only by lines: {named a}"
        for b in (boxed.filter (!lines.contains ·)).take 3 do IO.println s!"    only by boxes: {named b}"
    -- Left takes Right back, and Right takes Left back.
    let rights := walked 5000 (fun m => Boxed.arrowed m (boxes m) .right) m
    let mut back := 0
    let mut pairs := 0
    for (a, b) in rights.zip (rights.drop 1) do
      pairs := pairs + 1
      let at_ : Model := (m.change (.select b)).taken
      if (Boxed.arrowed at_ (boxes at_) .left).selection.map (·.path) == a.map (·.path) then back := back + 1
    IO.println s!"  Left takes Right back at {back} of {pairs}"
    -- Down and then Up, and where they differ from text in lines.
    let downs := walked 5000 (fun m => Boxed.arrowed m (boxes m) .down) m
    let oldDowns := walked 5000 (fun m => m.stepLine Model.Layout.of true) m
    IO.println s!"  Down goes through {downs.length} lines by boxes, {oldDowns.length} by lines"

def main (args : List String) : IO Unit := do
  match args with
  | ["time", path, width] => time path width.toNat!
  | "check" :: paths => for path in paths do check path
  | "widths" :: paths => for path in paths do check path (selected := false)
  | [path] =>
    match ← GidText.parse (← IO.FS.readFile path) with
    | .error e => IO.println e
    | .ok doc =>
      let w ← Screen.Window.open "progred boxes" 1000 720 (pixels := true)
      let (width, height) ← w.size
      loop w { m := { doc }, d := ← w.density, width, height }
      w.close
  | ["walk", path, width] => walk path width.toNat!
  | _ => IO.println "progred_boxes file.gid | check files | widths files | walk file.gid width | time file.gid width"
