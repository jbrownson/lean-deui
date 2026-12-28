import Progred.Window
import Spike.Notebook
import Deui.Stops
import Deui.Screen

/-! Times the editor with no window: `progred_measure width files`, where
a number in place of a file is a notebook of that many entries, and after
`one` the same entries as one part. For each, what laying it out from
nothing takes, and what each kind of event takes with the page kept, and
the frame after it that tells the screen what changed. -/

open Deui Deui.Boxes Progred

mutual
def count : Box Mark → Nat
  | .leaf .. => 1
  | .row _ _ kids => 1 + counts kids
  | .rowTop _ before on after => 1 + counts before + count on + counts after
  | .column _ above on below => 1 + counts above + count on + counts below
  | .layers kids => 1 + counts kids
  | .pad _ _ _ _ kid => 1 + count kid
  | .center kid => 1 + count kid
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
  | .group _ cs | .clip _ cs .. => 1 + sceneSizes cs
  | _ => 1
def sceneSizes : List Scene → Nat
  | [] => 0
  | c :: cs => sceneSize c + sceneSizes cs
end

def micros (a b : Nat) : String := s!"{(b - a) / 1000} µs"

/-- A window that isn't on a screen: a unit is a pixel. -/
def unseen (m : Model) (width : Nat := 1000) : Boxed.Window :=
  { m := m.taken, d := ⟨1, 1⟩, width := .ofDevice width, height := .ofDevice 720 }

/-- A line said at once, so what's been timed shows while the rest runs. -/
def say (line : String) : IO Unit := do
  IO.println line
  (← IO.getStdout).flush

/-- How much an edit of the scene says: the shapes, targets and groups it
carries. -/
def editSize : SceneEdit → Nat
  | .insert _ s => sceneSize s
  | .update _ e => editSize e
  | _ => 1

/-- How much a window's frame says. -/
def frameSize (w : Boxed.Window) : Nat := (w.frame.map editSize).foldl (· + ·) 0

/-- The time steps take, each, and then the time the frame after each
takes: what tells the screen what changed. And how much such a frame says.
Each step is from a window that was sent. -/
def timedSteps (name each : String) (w : Boxed.Window) (steps : List (Boxed.Window → Boxed.Window)) :
    IO Boxed.Window := do
  let t0 ← IO.monoNanosNow
  let mut w := w
  let mut after : Array Boxed.Window := #[]
  for step in steps do
    let next := step w
    after := after.push next
    w := next.sent
  let t1 ← IO.monoNanosNow
  let mut said := 0
  for next in after do
    said := said + frameSize next
  let t2 ← IO.monoNanosNow
  -- The windows are held till here, so that letting them go isn't in a frame's time.
  let n := after.size
  say s!"  {name}: {(t1 - t0) / n / 1000} µs {each}, and {(t2 - t1) / n / 1000} µs for its frame, which says {said / n} parts"
  return w

/-- The time events take, each. -/
def timed (name : String) (w : Boxed.Window) (events : List App.Event) : IO Boxed.Window :=
  timedSteps name "an event" w (events.map fun e w => w.step e)

/-- The time edits from outside take, each run of them. -/
def timedEdits (name : String) (w : Boxed.Window) (runs : List (List Model.Edit)) : IO Boxed.Window :=
  timedSteps name "each" w (runs.map fun es w => (w.edited es).settled)

/-- How long a document takes: laid out from nothing, and for each kind
of event, with the page kept. -/
def time (path : String) (width : Nat) (one : Bool := false) : IO Unit := do
  let parsed ← match path.toNat? with
    | some n => pure (.ok (if one then single n else notebook n))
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
    let scene := w.scene
    say s!"  the scene has {sceneSize scene} parts"
    let t3 ← IO.monoNanosNow
    say s!"  the window's scene: {micros t2 t3}"
    let t3a ← IO.monoNanosNow
    let mut cmds : UInt64 := 0
    for _ in List.range 10 do
      cmds ← Screen.measureScene scene
    let t3b ← IO.monoNanosNow
    say s!"  native outlines (HarfBuzz + delims): {(t3b - t3a) / 10 / 1000} µs ({cmds} path cmds)"
    let key (code : UInt32) : App.Event := .key code true 0
    let w ← timed "the wheel" w (List.replicate 20 (.scroll 0 0 0 (-1)))
    let w ← timed "the first arrow key" w [key 63233]
    let w ← timed "the next arrow keys" w (List.replicate 19 (key 63233))
    if let (true, some n) := (one, path.toNat?) then
      if let some last := (Position.spread n).getLast? then
        let loc : Location := ⟨.root, [.element last, .key Kinds.name]⟩
        let changed ← timedEdits "renaming the last entry" w [[.change (.write loc (some (Value.text "renamed")))]]
        let _ ← timed "the first Down after the rename" changed [key 63233]
    let w ← timed "the pointer moved" w ((List.range 40).map fun i =>
      App.Event.move (20 + 13 * i).toFloat (60 + 15 * i).toFloat)
    let w ← timed "a press" w ((List.range 20).flatMap fun i =>
      [App.Event.press (40 + 13 * i).toFloat (60 + 25 * i).toFloat 0 true 1 0,
       App.Event.press (40 + 13 * i).toFloat (60 + 25 * i).toFloat 0 false 1 0])
    let w ← timed "the first arrow key after the presses" w [key 63233]
    let w ← timed "the next arrow keys after the presses" w (List.replicate 19 (key 63233))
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
                (List.range 10).foldl (fun cells k => cells.insert shared[k]! (sharedValue k (100 + j))) {} } w.m.extraLib w.m.documentSources)])
      else pure w
    let t4 ← IO.monoNanosNow
    say s!"  the scene has {sceneSize w.scene} parts"
    let t5 ← IO.monoNanosNow
    say s!"  the window's scene: {micros t4 t5}"
    -- What's kept is what laying the model out from nothing gives.
    let fresh := Boxed.pieces w.setting w.m.doc w.m.seen w.m.selection
    let same := w.page.pieces.length == fresh.length &&
      (w.page.pieces.zip fresh).all fun (a, b) =>
        a.fitted.extent == b.fitted.extent && a.fitted.occs == b.fitted.occs && a.lines == b.fitted.lines b.selection &&
          a.selection == b.selection && a.at_ == b.at_ && a.room == b.room
    say s!"  {if same then "the pieces kept have the sizes and stops of the ones laid out from nothing" else "!! the pieces kept aren't the ones laid out from nothing"}"
    -- The ordinary walk starts at the top. Give the single part the
    -- same test from its last entry, with a fresh page of its own.
    if let (true, some n) := (one, path.toNat?) then
      if let some last := (Position.spread n).getLast? then
        let sel : Selection := { path := [.element last] }
        let nearEnd := unseen (model.change (.select (some sel))) width
        let nearEnd ← timed "the first Up near the end" nearEnd [key 63232]
        let _ ← timed "repeated Up near the end" nearEnd (List.replicate 19 (key 63232))

def main (args : List String) : IO Unit := do
  match args.filter (· != "one") with
  | width :: paths => for path in paths do time path width.toNat! (args.contains "one")
  | [] => IO.println "progred_measure width [one] files, or numbers for notebooks of that many entries"
