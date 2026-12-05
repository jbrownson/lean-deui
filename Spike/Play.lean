import Progred.Outside

/-! Plays keys through the editor with no window, printing what it would
show: the lines, the selection, and the offers; and what's wrong with it,
if anything is (`wrong`). With `fuzz`, plays keys picked at random, and
says only what went wrong, and after which keys. -/

open Progred Deui

abbrev M := App.Model Editor.app

/-- What's wrong with an editor as it stands, if anything. What's kept is
what working it all out again gives: the laws say so, and this looks. The
edits said every change that was noted: none is left. And the selection
is always somewhere that's drawn. -/
def wrong (m : M) : List String :=
  let model := m.state
  let l : Model.Layout := ⟨(Editor.laidOf m.shown.2).2⟩
  (if l.plain != (Model.Layout.of model).plain then ["the layout kept isn't the model's layout"] else []) ++
    (if !(m.shown.1 == (Editor.view.f model).1) then ["the scene kept isn't the model's view"] else []) ++
    (if !model.log.isEmpty then ["changes noted that no edit said"] else []) ++
    (if model.selection.isSome && (l.here model).isNone then ["the selection is nowhere drawn"] else [])

/-- Whether edits, before they're settled, leave the selection where
nothing's drawn. Settling lands it (`applied_grounded`), on the nearest
thing above; a handler does better to leave it somewhere itself. -/
def strands (m : M) (es : List Model.Edit) : Bool :=
  let t := (App.edited Editor.app m es).1
  let l : Model.Layout := ⟨(Editor.laidOf t.shown.2).2⟩
  t.state.selection.isSome && (l.here t.state).isNone

def show_ (m : M) : IO Unit := do
  let model := m.state
  -- The layout the view keeps, which is what the editor reads.
  let l : Model.Layout := ⟨(Editor.laidOf m.shown.2).2⟩
  for lines in l.parts do
    for line in lines do
      IO.println ("  | " ++ line.plain)
      let failed := line.cells.filter fun s => (s.occ.map (·.failed)).getD false
      if !failed.isEmpty then IO.println ("  ! " ++ String.join (failed.map (·.text)))
  for w in wrong m do IO.println ("  !! " ++ w)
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
    let at_ := (l.here model).map fun (b, here) => s!"line {l.lineOf b + here.line} col {here.col}"
    let typing := sel.editing.map fun e =>
      let f := model.typedIn sel e
      let (lo, hi) := (f.lo, f.hi)
      let shown := if f.selecting then
          s!"{(f.text.take lo).toString}[{((f.text.drop lo).take (hi - lo)).toString}]{(f.text.drop hi).toString}"
        else f.text
      s!" typing \"{shown}\"{if e.picker then " (query)" else ""}"
    IO.println s!"  selection: {repr sel.stage} at {at_.getD "?"}{typing.getD ""}"
    let offers := Model.offers model
    if !offers.isEmpty then
      IO.println ("  offers: " ++ ", ".intercalate ((offers.take 6).map fun o => (if o.isNew then "new " else "") ++ o.text ++ " (" ++ o.detail ++ ")"))
  | none => IO.println "  selection: none"

def play (m : M) (es : List App.Event) : M := App.play Editor.app m es

def type (s : String) : List App.Event := [.text s]
def key (code : UInt32) (mods : UInt32 := 0) : List App.Event := [.key code true mods]
def enter := key 13
def tab := key 9
def back := key 127

/-- The pointer, written out: `@x,y` is a press and its release at a point
of the window, `@2:x,y` the second press of a row and `@3:x,y` the third,
`@s:x,y` a press with Shift, `@c:x,y` one with the command key, and with
`h` among those the press is held;
`~x,y` moves the pointer, and `^` lets go. -/
def pointer (word : String) : Option (List App.Event) :=
  let point (s : String) : Option (Float × Float) :=
    match (s.splitOn ",").map (·.toNat?) with
    | [some x, some y] => some (x.toFloat, y.toFloat)
    | _ => none
  if word == "^" then some [.press 0 0 0 false]
  else if word.startsWith "~" then (point (word.drop 1).toString).map fun (x, y) => [.move x y]
  else if word.startsWith "@" then
    let (flags, at_) := match ((word.drop 1).toString.splitOn ":") with
      | [flags, at_] => (flags, at_)
      | parts => ("", parts.headD "")
    (point at_).map fun (x, y) =>
      let clicks : UInt32 := if flags.contains '3' then 3 else if flags.contains '2' then 2 else 1
      let mods : UInt32 := (if flags.contains 's' then 1 else 0) ||| (if flags.contains 'c' then 8 else 0)
      [.press x y 0 true clicks mods] ++ (if flags.contains 'h' then [] else [.press x y 0 false clicks mods])
  else none

/-- A step written out: words apart by spaces, each typed as it is, or a
key in angle brackets: `<enter>`, `<tab>`, `<c-z>`, `<s-enter>`; or the
pointer (`pointer`). -/
def script (s : String) : List App.Event :=
  (s.splitOn " ").flatMap fun word =>
    match pointer word with
    | some events => events
    | none =>
    if word.startsWith "<" && word.endsWith ">" && word.length > 2 then
      let inner := ((word.drop 1).dropEnd 1).toString
      let (mods, name) : UInt32 × String :=
        if inner.startsWith "c-s-" then (3, (inner.drop 4).toString)
        else if inner.startsWith "c-" then (2, (inner.drop 2).toString)
        else if inner.startsWith "s-" then (1, (inner.drop 2).toString)
        else (0, inner)
      match name with
      | "enter" => key 13 mods
      | "tab" => key 9 mods
      | "back" => key 127 mods
      | "esc" => key 27 mods
      | "up" => key 63232 mods
      | "down" => key 63233 mods
      | "left" => key 63234 mods
      | "right" => key 63235 mods
      | "f10" => key 63245 mods
      | "del" => key 63272 mods
      | "home" => key 63273 mods
      | "end" => key 63275 mods
      | "space" => type " "
      | other => match other.toList with
        | [c] => key c.toNat.toUInt32 mods
        | _ => []
    else type word

/-- The keys a fuzz picks from: moving, places opened and left, values
made and deleted, steps taken back and made again, the clipboard. -/
def fuzzKeys : List String :=
  ["<down>", "<up>", "<left>", "<right>", "<right>", "<tab>", "<s-tab>", "<back>", "<back>", "<enter>", "<enter>",
   "<c-z>", "<c-z>", "<c-s-z>", "<space>", "x", "1", "<esc>", ":", "[", "{", "(", "lam", "eva", "\"hi", "rec",
   "<c-enter>", "<s-enter>", "<c-c>", "<c-v>", "<c-x>", "<f10>", "<c-n>", "<c-o>", "<c-s>",
   "<s-left>", "<s-left>", "<s-right>", "<home>", "<end>", "<s-home>", "<c-left>", "<c-s-right>", "<c-a>", "<del>",
   "<c-back>", "two words"]

/-- A fuzz's next step: one of the keys, or now and then the pointer,
pressed somewhere in the window, once or twice or three times, with Shift
or held, or moved, or let go. -/
def fuzzWord : IO String := do
  let pick ← IO.rand 0 (fuzzKeys.length + 9)
  if h : pick < fuzzKeys.length then return fuzzKeys[pick]
  let x ← IO.rand 0 600
  let y ← IO.rand 30 330
  match pick - fuzzKeys.length with
  | 0 | 1 => return s!"@{x},{y}"
  | 2 => return s!"@2h:{x},{y}"
  | 3 => return s!"@3:{x},{y}"
  | 4 => return s!"@sh:{x},{y}"
  | 5 | 6 => return s!"~{x},{y}"
  | 7 | 8 => return s!"@c:{x},{y}"
  | _ => return "^"

/-- With arguments, plays each as a step, from an empty document, or from
the file that's the first argument; with none, plays the walk below. With
`fuzz`, a number of runs and a seed, plays forty keys at random each run,
then takes every step back, and says what went wrong. With `unwind`, plays
the keys after it, takes every step back, and says whether that's the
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
        | .ok d => pure (d, "" :: rest)
        | .error e => throw (IO.userError s!"{path}: {e}")
      else pure (({} : Document), args)
    | [] => pure (({} : Document), args)
  let mut m : M := App.start Editor.app { doc }
  let words := args.filter (· != "")
  -- Files that are only in memory. In a fuzz, one that was never written reads as the document begun
  -- from, so that what's opened is a document.
  let files ← Outside.Files.inMemory
    (if words.head? == some "fuzz" then some (GidText.write doc Builtin.library) else none)
  if words.head? == some "fuzz" then
    let numbers := words.filterMap (·.toNat?)
    let runs := numbers.headD 100
    let seed := (numbers.drop 1).headD 1
    let mut bad := 0
    for r in [0:runs] do
      IO.setRandSeed (seed + r)
      let mut f : M := App.start Editor.app { doc }
      let mut played : List String := []
      let mut failed := false
      -- The document the steps are of: the one begun from, or the last one opened.
      let mut base := doc
      for _ in [0:40] do
        let word ← fuzzWord
        played := played ++ [word]
        let mut stranded := false
        for e in script word do
          stranded := stranded || strands f (Editor.app.respond f.state f.scene f.shown.2 e)
          f := App.step Editor.app f e
          let outside ← Outside.edits rt memo functions files .none clipboard f.state
          stranded := stranded || strands f outside
          f := (App.applied Editor.app f outside).1
          -- A document opened has no steps to take back or make again.
          if f.state.undo.isEmpty && f.state.redo.isEmpty then base := f.state.doc
        let ws := wrong f ++ (if stranded then ["the selection was left where nothing's drawn, and landed"] else [])
        if !ws.isEmpty then
          bad := bad + 1
          failed := true
          IO.println s!"seed {seed + r}: {", ".intercalate ws}, after: {" ".intercalate played}"
          break
      -- The document is one a file can hold: what `GidText.load_write` asks.
      if !failed && !f.state.doc.storable then
        bad := bad + 1
        failed := true
        IO.println s!"seed {seed + r}: the document isn't one a file can hold, after: {" ".intercalate played}"
      -- And so what's written is read back the same: the law, seen in the built program.
      if !failed then
        let d := f.state.doc
        match ← GidText.parse (GidText.write d f.state.library) with
        | .ok back =>
          if !equal back.root d.root || back.cells.toList != d.cells.toList then
            bad := bad + 1
            failed := true
            IO.println s!"seed {seed + r}: the document written isn't read back the same, after: {" ".intercalate played}"
        | .error e =>
          bad := bad + 1
          failed := true
          IO.println s!"seed {seed + r}: the document written can't be read ({e}), after: {" ".intercalate played}"
      -- Every step taken back gives the document the run began from.
      if !failed then
        let mut steps := 0
        while steps < 200 && (steps < 2 || !f.state.undo.isEmpty) do
          -- Escape leaves a menu or a prompt, and again leaves what's being typed.
          for e in script (if steps < 2 then "<esc>" else "<c-z>") do
            f := App.step Editor.app f e
            f := (App.applied Editor.app f (← Outside.edits rt memo functions files .none clipboard f.state)).1
          steps := steps + 1
        let now := f.state.doc
        let cells := (now.cells.toList ++ base.cells.toList).map (·.1)
        if !equal now.root base.root || cells.any (fun c => !equal now.cells[c]? base.cells[c]?) then
          bad := bad + 1
          IO.println s!"seed {seed + r}: every step taken back doesn't give the document back, after: {" ".intercalate played}"
    IO.println s!"{runs} runs of forty keys, {bad} with something wrong"
    return
  if words.head? == some "unwind" then
    -- Plays the keys given, takes every step back, and says whether that's the document it began from.
    let mut f : M := m
    for word in words.drop 1 do
      for e in script word do
        f := App.step Editor.app f e
        f := (App.applied Editor.app f (← Outside.edits rt memo functions files .none clipboard f.state)).1
    let mut steps := 0
    while steps < 200 && (steps < 2 || !f.state.undo.isEmpty) do
      for e in script (if steps < 2 then "<esc>" else "<c-z>") do
        f := App.step Editor.app f e
        f := (App.applied Editor.app f (← Outside.edits rt memo functions files .none clipboard f.state)).1
      steps := steps + 1
    let now := f.state.doc
    let cells := (now.cells.toList ++ doc.cells.toList).map (·.1)
    let same := equal now.root doc.root && cells.all (fun c => equal now.cells[c]? doc.cells[c]?)
    IO.println (if same then "back" else "not back")
    if !same && words.contains "say" then
      IO.println (GidText.write now f.state.library)
    return
  if !args.isEmpty then
    for step in args do
      -- A step that starts with `>` writes the document to the file named after it.
      if step.startsWith ">" then
        IO.FS.writeFile (step.drop 1).toString (GidText.write m.state.doc m.state.library)
        continue
      let mut stranded := false
      for e in script step do
        stranded := stranded || strands m (Editor.app.respond m.state m.scene m.shown.2 e)
        m := App.step Editor.app m e
        let outside ← Outside.edits rt memo functions files .none clipboard m.state
        stranded := stranded || strands m outside
        m := (App.applied Editor.app m outside).1
      IO.println s!"-- {step}"
      show_ m
      if stranded then IO.println "  !! the selection was left where nothing's drawn, and landed"
    return
  let _right := key 63235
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
    ("up into the record; its 12 cut, and pasted as an entry after the record", up ++ key 'x'.toNat.toUInt32 2
      ++ enter ++ key 'v'.toNat.toUInt32 2)]
  let steps := steps ++ [
    ("a function that calls itself, with its types", script
      "<enter> lam <enter> fact <enter> <tab> n <enter> : Nat <enter> <left> <left> : Nat <enter> <tab> if <enter> equ <enter> n <enter> <tab> 0 <enter> <tab> 1 <enter> <tab> mul <enter> n <enter> <tab> fact <enter> sub <enter> n <enter> <tab> 1 <enter>"),
    ("and an evaluation of it", script "<up> <enter> eva <enter> fact <enter> 10 <enter>")]
  for (name, es) in steps do
    for e in es do
      m := App.step Editor.app m e
      m := (App.applied Editor.app m (← Outside.edits rt memo functions files .none clipboard m.state)).1
    IO.println s!"-- {name}"
    show_ m
  clipboard.set "from elsewhere"
  for e in enter ++ key 'v'.toNat.toUInt32 2 do
    m := App.step Editor.app m e
    m := (App.applied Editor.app m (← Outside.edits rt memo functions files .none clipboard m.state)).1
  IO.println "-- text from elsewhere pasted as a new entry"
  show_ m
  IO.println "-- as a file"
  IO.println (GidText.write m.state.doc m.state.library)
