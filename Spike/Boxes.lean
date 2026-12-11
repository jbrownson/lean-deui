import Progred.Boxed
import Progred.Moves
import Progred.Editor
import Progred.Window
import Progred.Outside
import Spike.Selections
import Spike.Script
import Spike.Notebook
import Deui.Placed
import Deui.Stops
import Deui.Screen

/-!
The editor drawn as boxes (`Progred/Window.lean`), tried. `progred_boxes`
with a file is the editor in a window that measures in pixels: the keys
and the pointer are answered by the editor's own handlers, reading the
boxes; what's typed has its caret, a picker its card of offers, and the
menu bar its menus and the cards they ask on. Files, the clipboard and
what Lean gives come from outside as they do for `progred`.

With `play`, a file and steps written out, it plays them with no window
and says what's selected after each. With `fuzz`, a file, a number of
runs and a seed, it plays forty steps at random each run and says where
a handler left the selection somewhere that isn't drawn, for settling to
land.

With `check` and files, it says whether the boxes mark the occurrences
the text in lines does, with nothing selected and with each of the
selections their occurrences give (`widths` is the first of those alone,
for a long file). With `walk`, a file and a width, whether the keys go
through the selections they do by lines. With `time`, a width and
files, or numbers for notebooks of that many entries, what laying each
out from nothing takes, and what each kind of event takes with the page
kept.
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
  let box := Boxed.part (look d) seen doc.cells entry
  (box.chosen (d.px width) (d.px 720)).val.marks.filterMap (·.stop?)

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
  | .marked _ kid _ => 1 + count kid
  | .slot .. => 1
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

/-- A window that isn't on a screen: a unit is a pixel. -/
def unseen (m : Model) (width : Nat := 1000) : Boxed.Window :=
  { m, d := ⟨1, 1⟩, width := .ofDevice width, height := .ofDevice 720 }

/-- A line said at once, so what's been timed shows while the rest runs. -/
def say (line : String) : IO Unit := do
  IO.println line
  (← IO.getStdout).flush

/-- The time events take, each. -/
def timed (name : String) (w : Boxed.Window) (events : List App.Event) : IO Boxed.Window := do
  let t0 ← IO.monoNanosNow
  let mut w := w
  for e in events do
    w := w.step e
  let t1 ← IO.monoNanosNow
  say s!"  {name}: {(t1 - t0) / events.length / 1000} µs an event"
  return w

/-- The time edits from outside take, each run of them. -/
def timedEdits (name : String) (w : Boxed.Window) (runs : List (List Model.Edit)) : IO Boxed.Window := do
  let t0 ← IO.monoNanosNow
  let mut w := w
  for es in runs do
    w := (w.edited es).settled
  let t1 ← IO.monoNanosNow
  say s!"  {name}: {(t1 - t0) / runs.length / 1000} µs each"
  return w

/-- How long a document takes: laid out from nothing, and for each kind
of event, with the page kept. -/
def time (path : String) (width : Nat) : IO Unit := do
  let parsed ← match path.toNat? with
    | some n => pure (.ok (notebook n))
    | none => do GidText.parse (← IO.FS.readFile path)
  match parsed with
  | .error e => say s!"{path}: {e}"
  | .ok doc =>
    let d : Density := ⟨1, 1⟩
    let s : Boxed.Setting := Boxed.settingOf d (.ofDevice width)
    let model : Model := { doc, ids := ← (List.range 64).mapM fun _ => CellId.new }
    let parts := Display.entries doc.root
    for _ in [0, 1] do
      let t0 ← IO.monoNanosNow
      let boxes := parts.map (Boxed.part s.look {} doc.cells)
      say s!"{path}: {parts.length} parts, that ask {(boxes.map (·.natural.height.count)).foldl (· + ·) 0} high"
      let t1 ← IO.monoNanosNow
      let chosen := boxes.map (·.chosen s.room s.ribbon)
      say s!"  chosen: {(chosen.map fun c => count c.val).foldl (· + ·) 0} boxes"
      let t2 ← IO.monoNanosNow
      let extents := chosen.map (·.extent)
      say s!"  {(extents.map (·.height.count)).foldl (· + ·) 0} high"
      let t3 ← IO.monoNanosNow
      let placed := chosen.map (·.place)
      say s!"  scene: {(placed.map fun p => sceneSize p.scene).foldl (· + ·) 0} parts"
      let t4 ← IO.monoNanosNow
      say s!"  stops: {(chosen.map fun c => (c.stops fun (m : Mark) => m.stop?).order.length).foldl (· + ·) 0}"
      let t5 ← IO.monoNanosNow
      say s!"  from nothing: boxes {micros t0 t1}, choosing {micros t1 t2}, asking what was chosen {micros t2 t3}, placing and the scene {micros t3 t4}, stops {micros t4 t5}"
    let t0 ← IO.monoNanosNow
    let w := unseen model width
    say s!"  the page is {w.page.height.count} high"
    let t1 ← IO.monoNanosNow
    say s!"  the first page: {micros t0 t1}"
    let t2 ← IO.monoNanosNow
    say s!"  the scene has {sceneSize w.scene} parts"
    let t3 ← IO.monoNanosNow
    say s!"  the window's scene: {micros t2 t3}"
    let key (code : UInt32) : App.Event := .key code true 0
    let w ← timed "the wheel" w (List.replicate 20 (.scroll 0 0 0 (-1)))
    let w ← timed "an arrow key" w (List.replicate 20 (key 63233))
    let w ← timed "the pointer moved" w ((List.range 40).map fun i =>
      App.Event.move (20 + 13 * i).toFloat (60 + 15 * i).toFloat)
    let w ← timed "a press" w ((List.range 20).flatMap fun i =>
      [App.Event.press (40 + 13 * i).toFloat (60 + 25 * i).toFloat 0 true 1 0,
       App.Event.press (40 + 13 * i).toFloat (60 + 25 * i).toFloat 0 false 1 0])
    let w ← timed "an arrow key, again" w (List.replicate 20 (key 63233))
    let w ← timed "a new entry, typed" w ([key 13] ++ ("\"some words".toList.map fun c => .text c.toString) ++ [key 13])
    let w ← timed "typing in it" w ("and more".toList.map fun c => App.Event.text c.toString)
    let w ← timed "a function added" w [key 13, .text "l", .text "a", .text "m", key 13]
    let w ← timed "typing in its definition" w ("named".toList.map fun c => App.Event.text c.toString)
    let w ← timed "undo, and redo" w ((List.range 10).flatMap fun _ =>
      [.key 'z'.toNat.toUInt32 true 2, .key 'z'.toNat.toUInt32 true 3])
    let w ← timed "the window made narrower, and wider" w ((List.range 10).flatMap fun _ =>
      [App.Event.resize (width.toUInt32 - 100) 720, App.Event.resize width.toUInt32 720])
    let w ← if path.toNat?.isSome then do
        let w ← timedEdits "a definition a tenth of the entries reach, written" w
          ((List.range 20).map fun j => [Model.Edit.change (.write ⟨.cell shared[3]!, []⟩ (some (sharedValue 3 (j + 1))))])
        timedEdits "every definition written at once" w
          ((List.range 5).map fun j => [Model.Edit.change (.document
            { w.m.doc with cells :=
                (List.range 10).foldl (fun cells k => cells.insert shared[k]! (sharedValue k (100 + j))) {} })])
      else pure w
    let t4 ← IO.monoNanosNow
    say s!"  the scene has {sceneSize w.scene} parts"
    let t5 ← IO.monoNanosNow
    say s!"  the window's scene: {micros t4 t5}"
    -- What's kept is what laying the model out from nothing gives.
    let fresh := Boxed.pieces w.setting w.m.doc w.m.seen w.m.selection
    let same := w.page.pieces.length == fresh.length &&
      (w.page.pieces.zip fresh).all fun (a, b) =>
        a.fitted.extent == b.fitted.extent && a.fitted.occs == b.fitted.occs && a.lines == b.lines &&
          a.selection == b.selection && a.at_ == b.at_ && a.room == b.room
    say s!"  {if same then "the pieces kept have the sizes and stops of the ones laid out from nothing" else "!! the pieces kept aren't the ones laid out from nothing"}"

/-! ## The window -/

/-- What the world outside gives a window's model: the edits it makes
(`Outside.edits`), applied and settled; and whether they left the
selection where nothing's drawn. -/
unsafe def outside (give : Model → IO (List Model.Edit)) (w : Boxed.Window) : IO (Boxed.Window × Bool) := do
  let edits ← give w.m
  if edits.isEmpty then return (w, false)
  let edited := w.edited edits
  return (edited.settled, edited.strands)

unsafe def loop (screen : Screen.Window) (give : Model → IO (List Model.Edit)) (titled : IO.Ref String)
    (w : Boxed.Window) : IO Unit := do
  -- Quit, asked from the menu or by its key, ends the program.
  if w.m.quitAsked then IO.Process.exit 0
  let (w, _) ← outside give w
  let title := s!"{if w.m.dirty then "* " else ""}{(w.m.file.map Model.nameOf).getD "untitled"} - progred boxes"
  if title != (← titled.get) then
    Screen.setTitle title
    titled.set title
  screen.setScene w.scene
  screen.draw Editor.paper
  let es ← screen.events
  unless es.any (· matches .close) do
    loop screen give titled (es.foldl Boxed.Window.step w)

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
    let boxes (m : Model) : Boxed.Page := ⟨Boxed.pieces ⟨d, d.px width, d.px 720⟩ m.doc m.seen m.selection⟩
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

/-! ## Played, with no window -/

/-- What's selected, with what's typed there and the caret in it. -/
def selected (w : Boxed.Window) : String :=
  let typing := w.m.selection.bind fun sel => sel.editing.map fun e =>
    let f := w.m.typedIn sel e
    s!" typing \"{(f.text.take f.lo).toString}[{((f.text.drop f.lo).take (f.hi - f.lo)).toString}]{(f.text.drop f.hi).toString}\"{if e.picker then " (query)" else ""}"
  let drawn := if w.m.selection.isSome && !w.reading.drawn w.m then " !! nowhere drawn" else ""
  s!"{named w.m.selection}{typing.getD ""}{drawn}"

/-- A window after a step written out, and whether a handler or the
world outside left the selection where nothing's drawn on the way. -/
unsafe def played (give : Model → IO (List Model.Edit)) (w : Boxed.Window) (word : String) :
    IO (Boxed.Window × Bool) := do
  let mut w := w
  let mut stranded := false
  for e in script word do
    let (answered, made) := w.respond e
    stranded := stranded || made.any fun m => (answered.edited m.emitted).strands
    let (next, left) ← outside give (w.step e)
    stranded := stranded || left
    w := next
  return (w, stranded)

unsafe def main (args : List String) : IO Unit := do
  let opened (path : String) (then_ : Document → IO Unit) : IO Unit := do
    match ← GidText.parse (← IO.FS.readFile path) with
    | .error e => IO.println s!"{path}: {e}"
    | .ok doc => then_ doc
  let giving (files : Outside.Files) (dialogs : Outside.Dialogs) (clipboard : Outside.Clipboard) :
      IO (Model → IO (List Model.Edit)) := do
    let rt ← Run.Runtime.load
    let memo ← IO.mkRef []
    let functions ← IO.mkRef []
    return Outside.edits rt memo functions files dialogs clipboard
  match args with
  | "time" :: width :: paths => for path in paths do time path width.toNat!
  | "check" :: paths => for path in paths do check path
  | "widths" :: paths => for path in paths do check path (selected := false)
  | ["walk", path, width] => walk path width.toNat!
  | "play" :: path :: words =>
    opened path fun doc => do
      let give ← giving (← Outside.Files.inMemory) .none (← Outside.Clipboard.inMemory)
      let mut w := (← outside give (unseen { doc })).1
      for word in words do
        let (next, stranded) ← played give w word
        w := next
        IO.println s!"{word}: {selected w}{if stranded then " !! left where nothing's drawn, and landed" else ""}"
  | ["fuzz", path, runs, seed] =>
    opened path fun doc => do
      let give ← giving (← Outside.Files.inMemory (some (GidText.write doc Builtin.library))) .none
        (← Outside.Clipboard.inMemory)
      let mut bad := 0
      for r in [0:runs.toNat!] do
        IO.setRandSeed (seed.toNat! + r)
        let mut w := (← outside give (unseen { doc })).1
        let mut done : List String := []
        for _ in [0:40] do
          let word ← fuzzWord
          done := done ++ [word]
          let (next, stranded) ← played give w word
          w := next
          if stranded || (w.m.selection.isSome && !w.reading.drawn w.m) then
            bad := bad + 1
            IO.println s!"seed {seed.toNat! + r}: the selection was left where nothing's drawn, after: {" ".intercalate done}"
            break
      IO.println s!"{runs} runs of forty steps, {bad} with the selection left where nothing's drawn"
  | [path] =>
    let doc ← if ← (System.FilePath.mk path).pathExists then
        match ← GidText.parse (← IO.FS.readFile path) with
        | .ok d => pure d
        | .error e => throw (IO.userError s!"{path}: {e}")
      else pure {}
    let dialogs : Outside.Dialogs := {
      file := fun saving from_ => do
        let here ← IO.currentDir
        let start := if from_.isEmpty || from_.startsWith "/" then from_ else (here / from_).toString
        Screen.askFile saving "GID" "gid" start
      answer := Screen.fileAnswer
      ask := fun question accept => Screen.ask "Progred" question accept "Cancel" }
    let give ← giving Outside.Files.onDisk dialogs ⟨Screen.clipboardSet, Screen.clipboardGet⟩
    let screen ← Screen.Window.open "progred boxes" 1000 720 (pixels := true)
    let (width, height) ← screen.size
    loop screen give (← IO.mkRef "progred boxes") { m := { doc, file := some path }, d := ← screen.density, width, height }
    screen.close
  | _ =>
    IO.println "progred_boxes file.gid | play file.gid steps | fuzz file.gid runs seed | check files | widths files | walk file.gid width | time width files"
