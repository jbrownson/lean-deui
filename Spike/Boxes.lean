import Progred.Boxed
import Progred.Editor
import Spike.Selections
import Deui.Placed
import Deui.Stops
import Deui.Screen

/-!
The projection as boxes (`Progred/Boxed.lean`), tried: `progred_boxes`
with a file shows it in a window that measures in pixels, to look at; the
wheel scrolls and the width settles the forms. With `check` and files, it
says whether the boxes mark the occurrences the text in lines does, with
nothing selected and with each of the selections their occurrences give
(`widths` is the first of those alone, for a long file);
with `time`, a file and a width, what laying it out from nothing takes.
-/

open Deui Deui.Boxes Progred

def look (d : Density) : Look := { density := d, color := Editor.color }

def laid (d : Density) (doc : Document) (width : Pixels) : Chosen Mark :=
  (Boxed.page (look d) doc {}).chosen width (d.px 720)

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

partial def loop (w : Screen.Window) (doc : Document) (width : Pixels) (d : Density) (scroll : Int) : IO Unit := do
  let chosen := laid d doc (width - d.px 40)
  let top : Int := (d.px 20 + chosen.extent.ascent).count - scroll
  w.setScene (chosen.place.scene.translate (d.px 20).count.toInt32 top.toInt32)
  w.draw Editor.paper
  let es ← w.events
  let width := es.foldl (fun acc e => match e with | .resize x _ => .ofDevice x.toNat | _ => acc) width
  let d := es.foldl (fun acc e => match e with | .density d => d | _ => acc) d
  let scroll := es.foldl (fun acc e => match e with
    | .scroll _ _ _ dy => max 0 (acc - (dy * 40).toInt64.toInt)
    | _ => acc) scroll
  unless es.any (· matches .close) do
    loop w doc width d scroll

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
      let (width, _) ← w.size
      loop w doc width (← w.density) 0
      w.close
  | _ => IO.println "progred_boxes file.gid | check files | widths files | time file.gid width"
