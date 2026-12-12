import Progred.Outside
import Spike.Script
import Spike.Shown

/-! Plays keys through the editor with no window, printing what it would
show: what's drawn, as text, the selection, and the offers; and what's
wrong with it, if anything is (`wrong`). With `fuzz`, plays steps picked
at random, and says only what went wrong, and after which steps. -/

open Progred Deui

/-- A window that isn't on a screen: a unit is a pixel. -/
def unseen (m : Model) (width : Nat := 1000) : Boxed.Window :=
  { m := m.taken, d := ⟨1, 1⟩, width := .ofDevice width, height := .ofDevice 720 }

/-- Whether the page a window keeps reads as the one laid out from
nothing for its model: the laws say it's that one (`Boxed.paged_pieces`),
and this looks. -/
def keptRight (w : Boxed.Window) : Bool :=
  let fresh := Boxed.pieces w.setting w.m.doc w.m.seen w.m.selection
  w.page.pieces.length == fresh.length &&
    (w.page.pieces.zip fresh).all fun (a, b) =>
      a.fitted.extent == b.fitted.extent && a.fitted.occs == b.fitted.occs && a.lines == b.lines &&
        a.selection == b.selection && a.at_ == b.at_ && a.room == b.room &&
        plainOf a.fitted.placed == plainOf b.fitted.placed

/-- What's wrong with a window as it stands, if anything. The page kept
is what laying the model out again gives. The edits said every change
that was noted: none is left. And the selection is somewhere that's
drawn. -/
def wrong (w : Boxed.Window) : List String :=
  (if !keptRight w then ["the page kept isn't the model's page"] else []) ++
    (if !w.m.log.isEmpty then ["changes noted that no edit said"] else []) ++
    (if w.m.selection.isSome && !w.reading.drawn w.m then ["the selection is nowhere drawn"] else [])

/-- A selection, said: its stage, the steps to it, and what's being typed. -/
def named : Option Selection → String
  | none => "none"
  | some sel =>
    let steps := sel.path.map fun
      | .key c => c.short
      | .element _ => "#"
      | .follow => "→"
    s!"{repr sel.stage} at {" ".intercalate steps}"

def show_ (w : Boxed.Window) : IO Unit := do
  let model := w.m
  for piece in w.page.pieces do
    for line in plainOf piece.fitted.placed do IO.println ("  | " ++ line)
    for failed in failedIn piece.fitted.placed do IO.println ("  ! " ++ failed)
  for problem in wrong w do IO.println ("  !! " ++ problem)
  match model.menu with
  | some (menu, cursor) =>
    let name := ((Menu.all[menu]?).map (·.label)).getD "?"
    let on := (cursor.bind fun k => (Menu.all[menu]?).bind fun x => x.commands[k]?).map (·.label)
    IO.println s!"  menu: {name}{(on.map (" > " ++ ·)).getD ""}"
  | none => pure ()
  match model.prompt with
  | some (.path saving typed problem) =>
    IO.println s!"  prompt: {if saving then "save as" else "open"} \"{(typed.text.take typed.caret).toString}|{(typed.text.drop typed.caret).toString}\"{(problem.map (" (" ++ · ++ ")")).getD ""}"
  | some (.discard then_ _) => IO.println s!"  prompt: discard the changes, for {then_.label}?"
  | some (.file saving from_ _) => IO.println s!"  prompt: the platform's dialog, to {if saving then "save" else "open"}, from \"{from_}\""
  | none => pure ()
  if let some file := model.file then
    IO.println s!"  file: {file}{if model.dirty then ", changed" else ""}"
  match model.selection with
  | some sel =>
    let typing := sel.editing.map fun e =>
      let f := model.typedIn sel e
      let (lo, hi) := (f.lo, f.hi)
      let shown := if f.selecting then
          s!"{(f.text.take lo).toString}[{((f.text.drop lo).take (hi - lo)).toString}]{(f.text.drop hi).toString}"
        else f.text
      s!" typing \"{shown}\"{if e.picker then " (query)" else ""}"
    IO.println s!"  selection: {named model.selection}{typing.getD ""}"
    let offers := Model.offers model
    if !offers.isEmpty then
      IO.println ("  offers: " ++ ", ".intercalate ((offers.take 6).map fun o => (if o.isNew then "new " else "") ++ o.text ++ " (" ++ o.detail ++ ")"))
  | none => IO.println "  selection: none"

/-- A window after events, and what went wrong on the way. A handler or
the world outside left the selection where nothing's drawn: settling
lands it, on the nearest thing above, and a handler does better to leave
it somewhere itself. Or the scene a screen would hold, taken along by
each frame's edits, isn't the window's: the laws say it is
(`Boxed.Window.play_frame`), and this looks. The window given is one
that was sent, and so is the one given back. -/
unsafe def played (give : Model → IO (List Model.Edit)) (w : Boxed.Window) (es : List App.Event) :
    IO (Boxed.Window × List String) := do
  let mut w := w
  let mut stranded := false
  let mut unsent := false
  for e in es do
    let (answered, made) := w.respond e
    stranded := stranded || made.any fun m => (answered.edited m.emitted).strands
    let (next, left) ← Outside.given give (w.step e)
    stranded := stranded || left
    unsent := unsent || run sceneEdits next.frame w.scene != next.scene
    w := next.sent
  return (w, (if stranded then ["the selection was left where nothing's drawn, and landed"] else []) ++
    (if unsent then ["the scene the screen would hold isn't the window's"] else []))

def enter := key 13
def tab := key 9
def back := key 127

/-- Whether two documents are the same: their roots, and every cell
either defines. -/
def sameDocument (a b : Document) : Bool :=
  equal a.root b.root && ((a.cells.toList ++ b.cells.toList).map (·.1)).all fun c => equal a.cells[c]? b.cells[c]?

/-- With arguments, plays each as a step, from an empty document, or from
the file that's the first argument; with none, plays the walk below. With
`fuzz`, a number of runs and a seed, plays forty steps at random each run,
then takes every step back, and says what went wrong. With `unwind`, plays
the steps after it, takes every step back, and says whether that's the
document it began from. -/
unsafe def main (args : List String) : IO Unit := do
  let rt ← Run.Runtime.load
  let memo ← IO.mkRef []
  let functions ← IO.mkRef []
  let clipboard ← Outside.Clipboard.inMemory
  -- A first argument that's a file is the document to start from.
  let (doc, args) ← match args with
    | path :: rest =>
      if path.endsWith ".gid" then
        match ← GidText.parse (← IO.FS.readFile path) with
        | .ok d => pure (d, rest)
        | .error e => throw (IO.userError s!"{path}: {e}")
      else pure (({} : Document), args)
    | [] => pure (({} : Document), args)
  let words := args.filter (· != "")
  -- Files that are only in memory. In a fuzz, one that was never written reads as the document begun
  -- from, so that what's opened is a document.
  let files ← Outside.Files.inMemory
    (if words.head? == some "fuzz" then some (GidText.write doc Builtin.library) else none)
  let give := Outside.edits rt memo functions files .none clipboard
  let start : IO Boxed.Window := do return (← Outside.given give (unseen { doc })).1.sent
  -- Every step taken back: Escape leaves a menu or a prompt, and again leaves what's being typed.
  let unwound (w : Boxed.Window) : IO Boxed.Window := do
    let mut w := w
    let mut steps := 0
    while steps < 200 && (steps < 2 || !w.m.undo.isEmpty) do
      w := (← played give w (script (if steps < 2 then "<esc>" else "<c-z>"))).1
      steps := steps + 1
    return w
  if words.head? == some "fuzz" then
    let numbers := words.filterMap (·.toNat?)
    let runs := numbers.headD 100
    let seed := (numbers.drop 1).headD 1
    let mut bad := 0
    for r in [0:runs] do
      IO.setRandSeed (seed + r)
      let mut w ← start
      let mut done : List String := []
      let mut failed := false
      -- The document the steps are of: the one begun from, or the last one opened.
      let mut base := doc
      for _ in [0:40] do
        let word ← fuzzWord
        done := done ++ [word]
        let mut onTheWay : List String := []
        for e in script word do
          let (next, went) ← played give w [e]
          onTheWay := (onTheWay ++ went).eraseDups
          w := next
          -- A document opened has no steps to take back or make again.
          if w.m.undo.isEmpty && w.m.redo.isEmpty then base := w.m.doc
        let ws := wrong w ++ onTheWay
        if !ws.isEmpty then
          bad := bad + 1
          failed := true
          IO.println s!"seed {seed + r}: {", ".intercalate ws}, after: {" ".intercalate done}"
          break
      -- What's written is read back the same: `GidText.load_write`, seen in the built program.
      if !failed then
        let d := w.m.doc
        match ← GidText.parse (GidText.write d w.m.library) with
        | .ok back =>
          if !equal back.root d.root || back.cells.toList != d.cells.toList then
            bad := bad + 1
            failed := true
            IO.println s!"seed {seed + r}: the document written isn't read back the same, after: {" ".intercalate done}"
        | .error e =>
          bad := bad + 1
          failed := true
          IO.println s!"seed {seed + r}: the document written can't be read ({e}), after: {" ".intercalate done}"
      -- Every step taken back gives the document the run began from.
      if !failed then
        w ← unwound w
        if !sameDocument w.m.doc base then
          bad := bad + 1
          IO.println s!"seed {seed + r}: every step taken back doesn't give the document back, after: {" ".intercalate done}"
    IO.println s!"{runs} runs of forty steps, {bad} with something wrong"
    return
  let mut w ← start
  if words.head? == some "unwind" then
    for word in words.drop 1 do
      w := (← played give w (script word)).1
    w ← unwound w
    let same := sameDocument w.m.doc doc
    IO.println (if same then "back" else "not back")
    if !same && words.contains "say" then
      IO.println (GidText.write w.m.doc w.m.library)
    return
  if !words.isEmpty then
    for step in words do
      -- A step that starts with `>` writes the document to the file named after it.
      if step.startsWith ">" then
        IO.FS.writeFile (step.drop 1).toString (GidText.write w.m.doc w.m.library)
        continue
      let (next, went) ← played give w (script step)
      w := next
      IO.println s!"-- {step}"
      show_ w
      for problem in went do IO.println ("  !! " ++ problem)
    return
  let up := key 63232
  let steps : List (String × List App.Event) := [
    ("a notebook; a text entry", tab ++ type "note" ++ enter ++ type "\"hello" ++ enter),
    ("typing on the text edits it in place", type " world"),
    ("Enter ends typing; Enter again adds an entry after; a record", enter ++ enter ++ type "{"),
    ("a new label, size, and its value", type "size" ++ enter ++ type "12" ++ enter),
    ("Enter on the value adds a field: color, red", enter ++ type "color" ++ enter ++ type "\"red" ++ enter),
    ("all of the text selected and deleted; Backspace on the empty text deletes the value, leaving the record",
      key 'a'.toNat.toUInt32 2 ++ back ++ back),
    ("Ctrl+Enter on the record adds a field within", key 13 2 ++ type "tags" ++ enter ++ type "["
      ++ type "1" ++ enter ++ enter ++ type "2" ++ enter),
    ("Shift+Enter adds before; Backspace on the hole removes it", key 13 1 ++ type "0" ++ enter ++ enter ++ back),
    ("up to the first entry; its text selected and deleted, then it: a hole, then gone",
      up ++ key 'a'.toNat.toUInt32 2 ++ back ++ back ++ back),
    ("Enter adds an entry: an evaluation of a call", enter ++ type "eva" ++ enter ++ type "add" ++ enter
      ++ type "1" ++ enter ++ tab ++ type "2" ++ enter),
    ("the second argument replaced by a text: the error, and what it's about", back ++ back ++ type "\"no" ++ enter),
    ("undo", key 'z'.toNat.toUInt32 2),
    ("copy the first argument, and paste it as the second", key 63234 ++ key 63234 ++ key 'c'.toNat.toUInt32 2 ++ tab ++ key 'v'.toNat.toUInt32 2),
    ("up to the record, and right to its 12; that cut, and pasted as an entry after the record",
      up ++ key 63235 ++ key 'x'.toNat.toUInt32 2 ++ up ++ enter ++ key 'v'.toNat.toUInt32 2),
    ("a function that calls itself, with its types", script
      "<enter> lam <enter> fact <enter> <tab> n <enter> : Nat <enter> <left> <left> : Nat <enter> <tab> if <enter> equ <enter> n <enter> <tab> 0 <enter> <tab> 1 <enter> <tab> mul <enter> n <enter> <tab> fact <enter> sub <enter> n <enter> <tab> 1 <enter>"),
    ("and an evaluation of it", script "<up> <enter> eva <enter> fact <enter> 10 <enter>")]
  for (name, es) in steps do
    w := (← played give w es).1
    IO.println s!"-- {name}"
    show_ w
  clipboard.set "from elsewhere"
  w := (← played give w (enter ++ key 'v'.toNat.toUInt32 2)).1
  IO.println "-- text from elsewhere pasted as a new entry"
  show_ w
  IO.println "-- as a file"
  IO.println (GidText.write w.m.doc w.m.library)
