import Embedded.Examples
import Embedded.OddSquares
import Embedded.PlayFixtures
import Spike.Walk
import Progred.Outside
import Progred.NativeExport
import Spike.Script
import Spike.Shown
import Spike.PortableProjectionCheck
import Spike.PortableLibraryCheck
import Deui.WebWire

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
  let agrees := fun (page : Boxed.Page) (m : Model) =>
    let fresh := Boxed.pieces w.setting m.doc m.seen m.selection
    page.pieces.length == fresh.length &&
      (page.pieces.zip fresh).all fun (a, b) =>
        a.fitted.extent == b.fitted.extent && a.fitted.occs == b.fitted.occs && a.lines == b.lines &&
          a.selection == b.selection && a.at_ == b.at_ && a.room == b.room &&
          plainOf a.fitted.placed == plainOf b.fitted.placed
  agrees w.page w.m && match w.other with
    | some k => agrees ⟨k.pieces⟩ (Editor.otherModel w.m)
    | none => w.m.split.isNone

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
  for piece in w.presented.pieces do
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
  | some (.browse b) =>
    let rows := model.browseRows b
    if let .rename c := b.view then IO.println s!"  rename {model.doc.shown model.library c} to {b.query.text}"
    else if b.view matches .defineKind _ _ _ then IO.println s!"  create kind {b.query.text}"
    else IO.println s!"  browser: {b.query.text} ({rows.length})"
    for (row, i) in (rows.drop (b.choice - 3) |>.take 8).zipIdx (b.choice - 3) do
      let detail := match row.target with
        | .showUse u =>
          let p := u.preview model
          s!"{p.before}⟦{p.hit}⟧{p.after}"
        | _ => row.detail
      IO.println s!"  {if i == b.choice then ">" else " "} {row.name}   {detail}"
  | some (.path saving typed problem) =>
    IO.println s!"  prompt: {saving.verb} \"{(typed.text.take typed.caret).toString}|{(typed.text.drop typed.caret).toString}\"{(problem.map (" (" ++ · ++ ")")).getD ""}"
  | some (.appendNat draft) =>
    IO.println s!"  prompt: append Nat {draft.name.text}; {if draft.mode == .number then "literal" else "successor"} {draft.body.text}{(draft.problem.map (" (" ++ · ++ ")")).getD ""}"
  | some (.discard then_ _) => IO.println s!"  prompt: discard the changes, for {then_.label}?"
  | some (.file saving from_ _) => IO.println s!"  prompt: the platform's dialog, to {saving.verb}, from \"{from_}\""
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
      if let some hints := model.pickerHints then IO.println s!"  {hints.heading}"
      let labels := (offers.take 6).map fun o =>
        let detail := match model.pickerHints.bind o.hint? with
          | some info => (if info.preferred then "✓ " else "") ++ info.text
          | none => o.detail
        o.label ++ (if detail.isEmpty then "" else " (" ++ detail ++ ")")
      IO.println ("  offers: " ++ ", ".intercalate labels)
  | none => IO.println "  selection: none"

/-- A window after events, and what went wrong on the way. A handler or
the world outside left the selection where nothing's drawn: settling
lands it, on the nearest thing above, and a handler does better to leave
it somewhere itself. Or the scene a screen would hold, taken along by
each frame's edits, isn't the window's: the laws say it is
(`Boxed.Window.play_frame`), and this looks. The window given is one
that was sent, and so is the one given back. -/
unsafe def played (give : Outside.Effects) (w : Boxed.Window) (es : List App.Event) :
    IO (Boxed.Window × List String) := do
  let mut w := w
  let mut stranded := false
  let mut unsent := false
  for e in es do
    let (answered, made) := w.respond e
    stranded := stranded || made.any fun m => (answered.edited m.emitted).strands
    let (next, left) ← Outside.given give (← give.input w e)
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


/-- Exercise explicitly bound drawing choices through actual pointer events,
using their placed graphics rather than fixed coordinates. The known count
also checks unbound/invalid controls did not create hit regions. -/
private unsafe def checkChoices (give : Outside.Effects) (start : Boxed.Window)
    (wanted : Nat) : IO Unit := do
  let verify (ok : Bool) (message : String) : IO Unit :=
    unless ok do throw (IO.userError message)
  let (w, problems) ← played give start (script "%1440,900")
  verify (problems.isEmpty && (wrong w).isEmpty) "Choice fixture layout"
  let controls := w.presented.placed.flatMap fun (at_, piece) =>
    piece.fitted.placed.rooms.flatMap fun (mark, origin, _) =>
      match mark with
      | .drawing links => links.filterMap fun link => do
        let .choice path current values := link.target | none
        let spot := origin + at_ + link.origin +
          (⟨link.room.width.half, link.room.height.half⟩ : Point)
        let screen := w.origin + spot
        guard (screen.x.count >= 0 && screen.y.count >= 0 &&
          screen.x.count < w.width.count && screen.y.count < w.height.count)
        guard ((Boxed.linkUnder w.presented spot).any (fun (target, _, _) => target == link.target))
        return (path, current, values, screen)
      | _ => []
  verify (controls.length == wanted && wanted > 0)
    s!"Expected {wanted} hittable choices, found {controls.length}"
  -- For large diagrams exercise distinct positions rather than recomputing
  -- an expensive projection twice for every single tile.
  let sample := if controls.length <= 8 then controls else
    controls.take 1 ++ (controls.drop (controls.length / 2)).take 1 ++ controls.drop (controls.length - 1)
  for (path, current, values, screen) in sample do
    let some next := Choice.next values current | throw (IO.userError "Invalid bound choice")
    let some expected := w.m.doc.set path next | throw (IO.userError "Missing choice field")
    let at_ := s!"{screen.x.count},{screen.y.count}"
    verify (w.m.at? path == some current && (w.m.cycleAt path next values).isNone)
      "A stale choice must not write"
    let (made, problems) ← played give w (script ("@" ++ at_))
    verify (problems.isEmpty && (wrong made).isEmpty && made.m.selection.isNone &&
      made.m.undo.length == w.m.undo.length + 1 && made.m.dirty &&
      sameDocument made.m.doc expected) "A choice writes exactly the bound stored field"
    let (back, problems) ← played give made (script "<c-z>")
    verify (problems.isEmpty && sameDocument back.m.doc w.m.doc && (wrong back).isEmpty)
      "One Undo restores the complete prior document"
    let (again, problems) ← played give back (script "<c-s-z>")
    verify (problems.isEmpty && sameDocument again.m.doc expected && (wrong again).isEmpty)
      "Redo restores the chosen document"
    let (pointed, problems) ← played give w (script ("@c:" ++ at_))
    verify (problems.isEmpty && sameDocument pointed.m.doc w.m.doc &&
      pointed.m.undo.length == w.m.undo.length &&
      pointed.m.selection.any (·.path == path)) "Command-click follows without writing"
  IO.println s!"Choice controls passed: {controls.length} bound regions, {sample.length} distinct field edits with undo, redo and source navigation"


/-- Actual authored append control regression. No fixed coordinates or
domain-specific write path: resolve the runtime link from the placed drawing. -/
private unsafe def checkAppend (give : Outside.Effects) (files : Outside.Files)
    (start : Boxed.Window) (domain : String) : IO Unit := do
  let verify (ok : Bool) (message : String) : IO Unit :=
    unless ok do throw (IO.userError message)
  let (field,item,oldCount,repeatable) ← match domain with
    | "evidence" => pure (cell! "ac29c43da9a6f39218863cfcd5317f35", .cell (cell! "c95d68f3c3a1cde6ada19c0548aa6bd1"), 0, false)
    | "layers" => pure (cell! "d186b3778f9946d18abbce21932b1a12", Value.u64 2, 2, true)
    | _ => throw (IO.userError "append-test expects evidence or layers")
  let controls (w : Boxed.Window) :=
    w.presented.placed.flatMap fun (at_, piece) =>
      piece.fitted.placed.rooms.flatMap fun (mark, origin, _) =>
        match mark with
        | .drawing links => links.filterMap fun link => do
          let .choice path current values := link.target | none
          let spot := origin + at_ + link.origin +
            (⟨link.room.width.half, link.room.height.half⟩ : Point)
          let screen := w.origin + spot
          guard (screen.x.count >= 0 && screen.y.count >= 0 &&
            screen.x.count < w.width.count && screen.y.count < w.height.count)
          guard ((Boxed.linkUnder w.presented spot).any (fun (target, _, _) => target == link.target))
          return (path,current,values,screen)
        | _ => []
  let play (w : Boxed.Window) (keys : String) := do
    let (next,problems) ← played give w (script keys)
    verify (problems.isEmpty && (wrong next).isEmpty) s!"Actual editor event/layout failed: {keys} {problems} {wrong next}"
    return next
  let w ← play start "%1440,900"
  let [(path,current,values,screen)] := controls w
    | throw (IO.userError s!"Expected one actual placed append button, got {(controls w).length}")
  verify (path.getLast? == some (.key field) && w.m.at? path == some current)
    "Authored control points at wrong stored field"
  let some next := Choice.next values current | throw (IO.userError "Invalid bound append")
  let .list a := current | throw (IO.userError "Append expects an actual list")
  let .list b := next | throw (IO.userError "Append produced wrong value")
  let some (position,added) := b.toList.getLast? | throw (IO.userError "Append produced empty list")
  verify (a.toList.length == oldCount && added == item &&
    b.toList == a.toList ++ [(position,item)] && !(a.toList.any fun (p,_) => p == position))
    "Append changed pre-existing list positions/values or wrong item"
  let some expected := w.m.doc.set path next | throw (IO.userError "Unwritable actual append field")
  let click := s!"@{screen.x.count},{screen.y.count}"
  let pointed ← play w s!"@c:{screen.x.count},{screen.y.count}"
  verify (sameDocument pointed.m.doc w.m.doc && pointed.m.selection.any (·.path == path))
    "Command-click did not follow the source without changing it"
  let made ← play w click
  verify (made.m.selection.isNone && made.m.undo.length == w.m.undo.length+1 && made.m.dirty &&
    sameDocument made.m.doc expected && made.m.doc.cells.toList.map Prod.fst == w.m.doc.cells.toList.map Prod.fst &&
    (made.m.cycleAt path current values).isNone)
    "Append was not one exact stale-guarded normal write"
  let back ← play made "<c-z>"
  verify (sameDocument back.m.doc w.m.doc) "Undo did not restore complete graph"
  let again ← play back "<c-s-z>"
  verify (sameDocument again.m.doc expected) "Redo did not restore exact appended graph"
  let saved ← play again "<c-s> <enter>"
  verify (!saved.m.dirty) "Save did not clear dirty"
  let .ok raw ← files.read "untitled.gid" | throw (IO.userError "Ordinary Save did not write")
  let .ok loaded ← GidText.parse raw | throw (IO.userError "Saved GID malformed")
  verify (sameDocument loaded expected) "Saved graph lost list position or identity"
  let reopened ← play saved "<c-n> <c-o> untitled.gid <enter>"
  verify (sameDocument reopened.m.doc expected && !reopened.m.dirty && reopened.m.undo.isEmpty)
    "Ordinary reopen did not recover exact saved document"
  if repeatable then
    let [(p,old,opts,point)] := controls reopened
      | throw (IO.userError "Reopened layer queue did not rebind its action")
    let some updated := Choice.next opts old | throw (IO.userError "Rebound append invalid")
    let .list more := updated | throw (IO.userError "Rebound append not a list")
    let some (np,ni) := more.toList.getLast? | throw (IO.userError "Rebound append empty")
    verify (p == path && old == next && ni == item && more.toList == b.toList ++ [(np,item)])
      "Rebound control did not allocate after the saved list"
    let second ← play reopened s!"@{point.x.count},{point.y.count}"
    verify (second.m.at? p == some updated && second.m.undo.length == 1)
      "Second actual append after reopening failed"
  else
    verify ((controls reopened).isEmpty) "Authored Evidence control did not disable after relation recorded"
  -- Unbound, missing or non-list targets are inert; a nonrepresentable
  -- scalar does not become control data. These use actual parsing/binding.
  let shape : Graphic := .rect 0 0 100 50 0 0
  let missing := cell! "00b19adeb26c314690b997c2f2706199"
  verify ((Boxed.bindControl path [] (shape.withLink (.fieldAppend [] item))).linkOf.isNone &&
    (Boxed.bindControl path [] (shape.withLink (.fieldAppend [missing] item))).linkOf.isNone &&
    (Boxed.bindControl path [(missing,Value.text "not a list")] (shape.withLink (.fieldAppend [missing] item))).linkOf.isNone &&
    (ListAction.append? (Value.text "not a list") item).isNone)
    "Invalid append bound a control"
  let rawShape := Progred.Prelude.rect 0 0 10 10 0
  let malformed := Progred.Prelude.appendItem [Value.text "not a field key"] item rawShape
  verify ((Graphic.read malformed).isNone &&
    Progred.Prelude.appendItem [Value.cell missing] UInt64.size rawShape == rawShape)
    "Malformed keys or nonrepresentable item produced action data"
  IO.println s!"{domain}: exact real authored append button, stable old positions and item, stale refusal, source navigation, one undo/redo, Save and ordinary reopen; invalid targets inert."

/-! ## Candidate laws, looked at

`docs/laws.md` lists laws the editor might be held to. With `candidates`
after `fuzz`, each that can be looked at is, at every step of the fuzz,
and what's said at the end is how often each was tried and failed, with
the steps before the first failure. These are numbered as they are there.
Looking proves nothing: it finds the ones that are false. -/

/-- Each candidate looked at: how often it was tried and failed, and the
steps before its first failure. -/
abbrev Tally := IO.Ref (List (String × Nat × Nat × String))

def Tally.note (t : Tally) (name : String) (ok : Bool) (trail : String) : IO Unit :=
  t.modify fun rows =>
    match rows.find? (·.1 == name) with
    | some (_, tried, failed, first) =>
      (name, tried + 1, (if ok then failed else failed + 1), (if !ok && first.isEmpty then trail else first)) ::
        rows.filter (·.1 != name)
    | none => (name, 1, (if ok then 0 else 1), (if ok then "" else trail)) :: rows

/-- Compare every document reached through the two stacks, nearest first. -/
def sameHistory : List Document → List Document → Bool
  | [], [] => true
  | a :: as, b :: bs => sameDocument a b && sameHistory as bs
  | _, _ => false

/-- Check the documents reachable by undo and redo after one event. -/
def accounted (a b : Model) : Bool :=
  let past := a.past
  let future := a.future
  let past' := b.past
  let future' := b.future
  (sameDocument a.doc b.doc && sameHistory past' past && sameHistory future' future) ||
  (b.redo.isEmpty && sameHistory past' (a.doc :: past)) ||
  (a.typingRun && !a.undo.isEmpty && b.redo.isEmpty && sameHistory past' past) ||
  (sameHistory past (b.doc :: past') && sameHistory future' (a.doc :: future)) ||
  (sameHistory future (b.doc :: future') && sameHistory past' (a.doc :: past)) ||
  (b.undo.isEmpty && b.redo.isEmpty && sameDocument b.doc {} &&
    (!a.dirty || a.prompt matches some (.discard .new _)))

/-- Where a window's selection is: its path and stage. -/
def whereAt (w : Boxed.Window) : Option (Path × Stage) := w.m.selection.map fun s => (s.path, s.stage)

/-- A window's selection, said in full. -/
def full (w : Boxed.Window) : String :=
  match w.m.selection with
  | some s => s!"[{repr s.stage} {fullPath s.path} anchor {(s.anchor.map fullPath).getD "-"}]"
  | none => "[none]"

/-- The places Tab stops at that a window draws. -/
def tabStops (w : Boxed.Window) : List Occ :=
  w.page.pieces.flatMap fun p => p.fitted.occs.filter fun o => Model.isTabStop o.kind

/-- The candidates looked at for one event, from the window before it to
the window after. Some are of a step or two tried from the window before,
which is left as it was. The clipboard's are tried one time in six, with
evaluations kept apart from the run's own (`give2`). -/
unsafe def candidates (t : Tally) (give2 : Outside.Effects) (clipboard : Outside.Clipboard)
    (w : Boxed.Window) (e : App.Event) (next : Boxed.Window) (trail : String) : IO Unit := do
  let quiet := w.m.menu.isNone && w.m.prompt.isNone
  let stepped := w.step e
  let ctrl (c : Char) : App.Event := .key c.toNat.toUInt32 true 2
  -- Moving never changes the document.
  let moving : Bool := match e with
    | .key code true _ => [63232, 63233, 63234, 63235, 63273, 63275, 27].contains code
    | .move .. | .scroll .. | .leave | .resize .. | .density .. => true
    | .press _ _ _ false _ _ => true
    | _ => false
  if moving then t.note "1.2 moving leaves the document" (sameDocument w.m.doc stepped.m.doc) trail
  -- Every change of the document is one undo knows of.
  let atoms : List App.Event := match e with
    | .text s => s.toList.map fun c => .text c.toString
    | e => [e]
  let mut a := w
  for atom in atoms do
    let b := a.step atom
    t.note "1.1 every event is accounted for" (accounted a.m b.m) trail
    a := b
  if w.m.dirty && w.m.prompt.isNone && !w.m.quitAsked then
    t.note "1.7 no quitting with changes, unasked" (!stepped.m.quitAsked) trail
  -- Undo then redo.
  if quiet && !w.m.undo.isEmpty then
    let back := (w.step (ctrl 'z')).step (.key 'z'.toNat.toUInt32 true 3)
    t.note "1.3 undo, then redo" (sameDocument back.m.doc w.m.doc) trail
  -- What a selection's stage says of what's there.
  if let some sel := next.m.selection then
    let there := next.m.at? sel.path
    if sel.stage == .edge then t.note "3.1a resting, there's a value" there.isSome (trail ++ " | " ++ full next)
    if sel.stage == .pending then t.note "3.1b open for a value, there's none" there.isNone (trail ++ " | " ++ full next)
    if sel.stage == .label then
      t.note "3.1c a label's place is a record" (match there with | some (.record _) => true | _ => false) (trail ++ " | " ++ full next)
    match sel.editing with
    | some (.line ..) | some (.draft _) =>
      t.note "3.1d a caret is in a line" (there.bind Model.lineOf).isSome (trail ++ " | " ++ full next)
    | _ => pure ()
  t.note "3.1e a menu and a prompt aren't both open" (!(next.m.menu.isSome && next.m.prompt.isSome)) trail
  t.note "1.1b a run of typing has a step to join" (!next.m.typingRun || !next.m.undo.isEmpty) trail
  -- The scroll stays in the page.
  t.note "3.8 the scroll is within the page" (next.scroll == next.within next.page next.scroll) trail
  -- After a key, the selection shows.
  match e with
  | .key _ true _ | .text _ =>
    if quiet && next.m.menu.isNone && next.m.prompt.isNone then
      if let some (at_, room) := next.presented.selectedRoom then
        let top : Offset := (next.margin : Offset) + at_.y - room.ascent
        let bottom : Offset := (next.margin : Offset) + at_.y + room.descent
        let view : Offset := ((next.height - next.bar : Pixels) : Offset)
        if (bottom - top).count + 2 * ((next.d.px 8 : Pixels) : Offset).count ≤ view.count then
          t.note "3.9 after a key the selection shows"
            (next.scroll.count ≤ top.count && bottom.count ≤ next.scroll.count + view.count) trail
  | _ => pure ()
  -- The library's cells aren't written.
  t.note "1.5 the library's cells aren't written"
    (w.m.library.all fun (c, _) => equal next.m.doc.cells[c]? w.m.doc.cells[c]?) trail
  if quiet then
    if let some sel := w.m.selection then
      -- A character typed in a line, then Backspace.
      if let some (.line c anchor _) := sel.editing then
        if c == anchor then
          let text := (w.m.typedIn sel (.line c anchor)).text
          let w2 := (w.step (.text "x")).step (.key 127 true 0)
          let text2 := w2.m.selection.bind fun s => s.editing.map fun e => (w2.m.typedIn s e).text
          t.note "2.1 a character typed, then Backspace" (sameDocument w2.m.doc w.m.doc && text2 == some text) trail
      -- Right then Left.
      if sel.stage == .edge then
        let w1 := w.step (.key 63235 true 0)
        if whereAt w1 != whereAt w && (whereAt w1).isSome then
          t.note "3.2 Right, then Left" (whereAt (w1.step (.key 63234 true 0)) == whereAt w)
            (trail ++ s!" | from {full w} to {full w1} back to {full (w1.step (.key 63234 true 0))}")
        let w1 := w.step (.key 63234 true 0)
        if whereAt w1 != whereAt w && (whereAt w1).isSome then
          t.note "3.2b Left, then Right" (whereAt (w1.step (.key 63235 true 0)) == whereAt w)
            (trail ++ s!" | from {full w} to {full w1} back to {full (w1.step (.key 63235 true 0))}")
      -- Tab then Shift+Tab, from a place Tab stops at with nothing typed.
      let empty := match sel.editing with
        | some (.query typed _) => typed.text.isEmpty
        | none => true
        | _ => false
      if sel.stage != .edge && empty then
        let w1 := w.step (.key 9 true 0)
        -- Only of a place that's still there once the selection has left it.
        let still := (tabStops w1).any fun o =>
          if o.kind == .entryPoint then sel.anchor == some o.path else o.path == sel.path
        if whereAt w1 != whereAt w && (whereAt w1).isSome then
          let w2 := w1.step (.key 9 true 1)
          if still then
            let place (w : Boxed.Window) := w.m.selection.map fun s => (s.stage, (s.anchor.map fun a => (true, a)).getD (false, s.path))
            t.note "3.5 Tab, then Shift+Tab" (place w2 == place w)
              (trail ++ s!" | from {full w} to {full w1} back to {full w2}")
          else t.note "3.5b Tab, then Shift+Tab, from a place that's gone once left" (whereAt w2 == whereAt w) trail
  -- A press selects what's under it.
  match e with
  | .press x y 0 true clicks mods =>
    if quiet && clicks == 1 && mods == 0 then
      let laid := w.laid
      if (laid.targetAt (App.pointAt x y)).isNone && !w.inOtherPane (App.pointAt x y) then
        let over := w.pointed (some (App.pointAt x y))
        if let some (.occurrence o _ _) := over.hovered laid then
          t.note "3.6c a click selects the hover preview" (stepped.m.selection.map (·.path) == some o.path) trail
        let p := App.pointAt x y - laid.origin
        match (laid.page.pieceAt p).bind fun (at_, piece) => Boxed.occAt piece (p - at_) with
        | some o =>
          if o.kind != .entryPoint then
            match Model.selectionOf o with
            | some s =>
              t.note "3.6 a press selects what's under it" (stepped.m.selection.map (·.path) == some s.path) trail
            | none => pure ()
        | none => t.note "3.6b a press on nothing selects nothing" stepped.m.selection.isNone trail
  | _ => pure ()
  -- The clipboard, now and then: these go through the world outside.
  if quiet && (← IO.rand 0 5) == 0 then
    let held ← clipboard.get
    if w.m.can .cut then
      let (w1, _) ← played give2 w [ctrl 'x']
      let (w2, _) ← played give2 w1 [ctrl 'v']
      let kind := match w.m.selection.bind (·.editing) with
        | some (.query ..) => if w.m.typedSelected.isSome then "4.3c cut, then paste: a query's text" else "4.3a cut, then paste: a value"
        | some _ => if w.m.typedSelected.isSome then "4.3b cut, then paste: a line's text" else "4.3a cut, then paste: a value"
        | none => "4.3a cut, then paste: a value"
      t.note kind (sameDocument w2.m.doc w.m.doc) trail
    if w.m.typedSelected.isNone then
      if let some sel := w.m.selection then
        if let some v := w.m.at? sel.path then
          let (w1, _) ← played give2 w [ctrl 'c']
          let (w2, _) ← played give2 w1 [.key 9 true 0]
          if let some hole := w2.m.selection then
            if hole.stage == .pending && hole.path != sel.path && w2.m.doc.writable w2.m.library hole.path then
              let (w3, _) ← played give2 w2 [ctrl 'v']
              t.note "4.2 copy, then paste in an empty place" (equal (w3.m.at? hole.path) (some v)) trail
    discard <| clipboard.set held

/-- Tab, from nothing selected, goes through every place it stops at, and ends with nothing selected. -/
unsafe def tabsVisit (t : Tally) (w : Boxed.Window) (trail : String) : IO Unit := do
  let mut w := w
  for _ in [0:4] do w := w.step (.key 27 true 0)
  if w.m.selection.isSome || w.m.menu.isSome || w.m.prompt.isSome then
    t.note "3.7 Escape, four times, leaves everything" false trail
    return
  t.note "3.7 Escape, four times, leaves everything" true trail
  let stops := tabStops w
  let mut seen : List Selection := []
  let mut n := 0
  w := w.step (.key 9 true 0)
  while n < 400 && w.m.selection.isSome do
    seen := w.m.selection.toList ++ seen
    w := w.step (.key 9 true 0)
    n := n + 1
  let all := stops.all fun o => seen.any fun s =>
    if o.kind == .entryPoint then s.anchor == some o.path else s.path == o.path
  t.note "3.3 Tab ends with nothing selected" (n < 400)
    (trail ++ s!" ({n} tabs, {stops.length} stops; the last: {(seen.take 5).map fun s => named (some s)})")
  if n < 400 then
    let missed := stops.filter fun o => !seen.any fun s =>
      if o.kind == .entryPoint then s.anchor == some o.path else s.path == o.path
    t.note "3.4 Tab goes through every place" all
      (trail ++ s!" ({n} tabs, {stops.length} stops; missed {missed.map fun o => (named (some { path := o.path }), repr o.kind)})")

private def checkOpenLibraries (check : Bool → String → IO Unit)
    (text : Boxed.Window → String)  : IO Unit := do
  let files ← Outside.Files.inMemory
  let clipboard ← Outside.Clipboard.inMemory
  let shared ← CellId.new
  let fixed ← CellId.new
  let sessionLib := [(fixed, Builtin.named "Session")]
  let book : Document := { root := some (Value.ofKind Kinds.notebook
    [(Kinds.libraries, Value.listOf [Value.text "parts.gid"]), (Kinds.entries, Value.listOf [.cell shared])]) }
  let load := fun (w : Boxed.Window) (path : String) => do
    let (opened, _) ← Outside.syncPass files .none clipboard { w.m with openAsked := some (.file path) }
    pure (w.edited opened.emitted).settled
  let initial := unseen { sessionLib, extraLib := ⟨sessionLib⟩ }
  let mut current := initial
  for folder in ["first/", "second/"] do
    let lib : Document := { cells := ({} : Std.ExtTreeMap CellId Value).insert shared (Builtin.named folder) }
    discard <| files.write (folder ++ "parts.gid") (GidText.write lib Builtin.library)
    discard <| files.write (folder ++ "book.gid") (GidText.write book Builtin.library)
    current ← load current (folder ++ "book.gid")
    check (keptRight current && !current.m.dirty && (text current).contains folder &&
      current.m.doc.name? current.m.library fixed == some "Session")
      "Each opened document resolves libraries relative to its own folder and retains --lib"
    let rows := Graph.rows current.m (.libraryFile (folder ++ "parts.gid"))
    check (rows.map (·.cell) == [some shared] && rows.map (·.name) == [folder])
      "The browser lists the file loaded beside the current document"
  let failed ← load current "missing.gid"
  check (failed.m.doc.name? failed.m.library shared == some "second/") "Failed open retains libraries"
  let cleared := current.m.opened {} none
  check ((cleared.doc.name? cleared.library shared).isNone && cleared.doc.name? cleared.library fixed == some "Session")
    "New keeps only the session library"

  for (paths, localName, expected) in [
      ([], none, none),
      (["first/parts.gid", "second/parts.gid"], none, some "second/"),
      (["second/parts.gid", "first/parts.gid"], none, some "first/"),
      (["second/parts.gid", "first/parts.gid"], some "Here", some "Here"),
      (["second/parts.gid", "first/parts.gid"], none, some "first/")] do
    let cells := match localName with
      | some name => book.cells.insert shared (Builtin.named name)
      | none => book.cells
    let doc := {book with cells, root := some (Value.ofKind Kinds.notebook
      [(Kinds.libraries, Value.listOf (paths.map Value.text)), (Kinds.entries, Value.listOf [.cell shared])])}
    discard <| files.write "order.gid" (GidText.write doc Builtin.library)
    current ← load current "order.gid"
    check (keptRight current && current.m.doc.name? current.m.library shared == expected &&
      expected.all (fun name => (text current).contains name)) "Recompute a missing, shadowed or restored definition"

/-- Click a field by the label the chosen layout actually placed. -/
private def labelPoint (w : Boxed.Window) (path : Path) : IO Point := do
  for (base, piece) in w.presented.placed do
    for (mark, at_, room) in piece.fitted.placed.rooms do
      if let some o := mark.stop? then
        if o.kind == .label && o.path == path then
          let point : Point := ⟨at_.x + room.width.half, at_.y⟩
          if (Boxed.hitAt piece point).any (fun h => h.target.path == path && h.target.kind == .value) then
            return w.origin + base + point
  throw (IO.userError s!"No clickable label at {fullPath path}")

private def firstTextPoint (w : Boxed.Window) (value : Value) (inPath : Path → Bool := fun _ => true) : IO Point := do
  for (base, piece) in w.presented.placed do
    for (mark, origin, room) in piece.fitted.placed.rooms do
      if let .text path := mark then
        if inPath path && w.m.at? path == some value then
          return w.origin + base + origin + (⟨room.width.half, 0⟩ : Point)
  throw (IO.userError "Missing editable value")


/-- Use the actual placed text for pointer tests, including captions that
deliberately do not own a selection target. -/
private def shownPointIn (page : Boxed.Page) (origin : Point) (wanted : String → Bool) : IO Point := do
  for (base, piece) in page.placed do
    for (at_, _, shapes) in piece.fitted.placed.leaves do
      for shape in shapes do
        if let .text p font size _ words := shape then
          if wanted words then
            return origin + base + at_ + p + ⟨(font.advance size words).half,0⟩
  throw (IO.userError "Missing drawn caption")

private def shownPoint (w : Boxed.Window) (wanted : String → Bool) : IO Point :=
  shownPointIn w.presented w.origin wanted

private def placedMarkPoint (w : Boxed.Window) (wanted : Mark → Bool) : IO Point := do
  for (base, piece) in w.presented.placed do
    for (mark, at_, room) in piece.fitted.placed.rooms do
      if wanted mark then return w.origin + base + at_ + ⟨room.width.half,0⟩
  throw (IO.userError "Missing actual marked control")

private def overPoint (w : Boxed.Window) (target : Boxed.Target) : IO Point := do
  let some (at_, room) := w.laid.roomOf target | throw (IO.userError "Missing overlay control")
  return at_ + ⟨room.width.half,0⟩

private def tap (p : Point) : String := s!"@{p.x.count},{p.y.count}"

private unsafe def checkRefusedCut (give : Outside.Effects) (check : Bool → String → IO Unit)
    (play : Boxed.Window → String → IO Boxed.Window) (blank : Boxed.Window) : IO Unit := do
  let attempts ← IO.mkRef 0
  let refuse : Outside.Effects := { give with copy := fun _ => do
    attempts.modify (· + 1)
    return false }
  for keys in ["<tab> [ 42 <tab> [ 1 <enter> <c-u>",
               "<tab> \"hello <enter> ! <c-z> <c-a>",
               "<tab> <enter> add <c-a>", "<tab> 1 <enter> <c-s> <c-a>"] do
    let w ← play blank keys
    attempts.set 0
    let cut ← Outside.batch refuse w (App.batches (script "<c-x>"))
    check ((← attempts.get) == 1 && cut.m.copied.isNone &&
      sameDocument cut.m.doc w.m.doc && cut.m.selection == w.m.selection &&
      cut.m.prompt == w.m.prompt && cut.m.dirty == w.m.dirty &&
      sameHistory cut.m.past w.m.past && sameHistory cut.m.future w.m.future &&
      cut.scene == w.scene && wrong cut == []) s!"A refused cut preserves the window after {keys}"
  let both ← Outside.batch refuse blank (App.batches (script "<tab> [ 42 <enter> <c-u> <c-x> <c-c>"))
  check ((← attempts.get) == 3 && both.m.copied.isNone && both.m.doc.root.any
    (fun v => v matches .list _)) "Deliver each copy before the next event in a batch"

private def checkCutTargets (check : Bool → String → IO Unit)
    (play : Boxed.Window → String → IO Boxed.Window) (blank : Boxed.Window) : IO Unit := do
  for start in ["<tab> { other <enter> 42 <enter> <enter> width <enter> ",
                "<tab> <enter> { other <enter> 42 <enter> <enter> width <enter> ",
                "<tab> [ 42 <tab> ", "<tab> "] do
    for value in ["5 <enter>", "\"wide <enter>", "[ 1 <enter> <c-u>"] do
      for preset in ["", " <c-2>", " <c-3>"] do
        let keys := start ++ value ++ preset
        let original ← play blank keys
        let some target := original.m.selection | throw (IO.userError keys)
        let cut ← play original "<c-x>"
        check (cut.m.selection.any (fun s => s.path == target.path && s.stage == .pending) &&
          cut.m.at? target.path == none) s!"Keep the cut target after {keys}"
        let pasted ← play cut "<c-v>"
        check (sameDocument original.m.doc pasted.m.doc) s!"Restore the entire document after {keys}"
        for history in ["<c-z>", "<c-z> <c-z> <c-s-z>"] do
          let reopened ← play pasted history
          check (sameDocument cut.m.doc reopened.m.doc &&
            reopened.m.selection.any (fun s => s.path == target.path && s.stage == .pending) &&
            sameDocument original.m.doc (← play reopened "<c-v>").m.doc)
            s!"Preserve the paste target after {keys} and {history}"
        if value.startsWith "[" then
          let some expected := original.m.doc.set target.path (Value.u64 7) | throw (IO.userError keys)
          let restored ← play cut "7 <enter> <c-z> <c-v>"
          check (sameDocument original.m.doc restored.m.doc) s!"Undo replacement then paste after {keys}"
          let replaced ← play original "<back> 7 <enter>"
          check (sameDocument expected replaced.m.doc) s!"Replace only the deleted value after {keys}"

private def checkFields (check : Bool → String → IO Unit) (text : Boxed.Window → String)
    (play : Boxed.Window → String → IO Boxed.Window) : IO Unit := do
  let kind ← CellId.new
  let part := fun k => Progred.Prelude.call Builtin.Layout.part [(Builtin.Layout.partField, .cell k)]
  let wide := Progred.Prelude.row [Progred.Prelude.words "Wide presentation of the two supplied values   ",
    part Kinds.name, part Kinds.value]
  let small := Progred.Prelude.row [Progred.Prelude.words "Small ", part Kinds.name]
  let layout := Progred.Prelude.border (Progred.Prelude.column [
    Progred.Prelude.either [wide, small], Progred.Prelude.words "End"])
  let definition := Value.ofKind Kinds.def_ [(Kinds.projection, layout)]
  let cells := ({} : Std.ExtTreeMap CellId Value).insert kind definition
  let record := Value.ofKind kind [(Kinds.name, Value.text "A"), (Kinds.value, Value.u64 17),
    (Kinds.body, Value.text "extra")]
  let w := unseen {doc := {root := some record, cells}} 1200
  let one (w : Boxed.Window) (key : CellId) :=
    (w.page.pieces.flatMap (·.fitted.occs)).countP (fun o => o.path == [.key key] && o.kind == .value) == 1
  let small := w.step (.resize 300 720)
  check ((text w).contains "Wide" && (text small).contains "Small") "The fixture must switch alternatives"
  for window in [w, small] do
    check ([Kinds.name, Kinds.value, Kinds.body].all (one window) && wrong window == [])
      "Keep each field once through a nested choice"
  let p ← labelPoint small [.key Kinds.value]
  let edited ← play small s!"@{p.x.count},{p.y.count} <c-a> 23 %1200,720"
  check (edited.m.at? [.key Kinds.value] == some (Value.u64 23) && one edited Kinds.value &&
    (text edited).contains "Wide" && sameDocument (← play edited "<c-z>").m.doc w.m.doc)
    "Edit a fallback field through its label, resize and undo"
  let book := Value.ofKind Kinds.notebook [(Kinds.entries, Value.listOf [Value.text "first"]),
    (Kinds.name, Value.text "Project"), (Kinds.body, record)]
  let notebook := unseen {doc := {root := some book, cells}}
  check (notebook.page.pieces.length == 2 && (text notebook).contains "Project" &&
    (text notebook).contains "+ Add entry") "Keep extra notebook fields beside the entry control"
  let label ← labelPoint notebook [.key Kinds.name]
  let changed ← play notebook s!"@{label.x.count},{label.y.count} <c-a> Renamed"
  check (changed.m.at? [.key Kinds.name] == some (Value.text "Renamed") &&
    changed.m.at? Display.entriesPath == notebook.m.at? Display.entriesPath &&
    sameDocument (← play changed "<c-z>").m.doc notebook.m.doc) "Edit and undo a notebook field"
  let inserted ← play notebook "<tab> \"second <enter>"
  check (inserted.page.pieces.length == 3 && (text inserted).contains "second" &&
    inserted.m.at? [.key Kinds.body] == some record &&
    sameDocument (← play inserted "<c-z>").m.doc notebook.m.doc) "Append an entry without changing notebook fields"
  let more ← play notebook "<s-tab> priority <enter> 9 <enter>"
  check ((text more).contains "priority: 9" && sameDocument (← play more "<c-z>").m.doc notebook.m.doc)
    "Add a field to the notebook and undo its definition"
  let restored ← play more "<c-z> <c-s-z>"
  check (sameDocument restored.m.doc more.m.doc) "Redo the notebook field and its definition"
  let only := Value.ofKind Kinds.notebook [(Kinds.entries, .list .nil), (Kinds.name, Value.text "Only")]
  let empty := unseen {doc := {root := some only}}
  let name ← labelPoint empty [.key Kinds.name]
  let removed ← play empty s!"@{name.x.count},{name.y.count} <home> <c-x>"
  check (removed.m.selection.any (fun sel => sel.stage == .pending && sel.path == [.key Kinds.name]) &&
    (text removed).contains "name: _" && text (← play removed "<esc>") == "+ Add entry" &&
    sameDocument (← play removed "<c-z>").m.doc empty.m.doc)
    "Keep a visible hole for the last cut field and hide it on Escape"
  check (sameDocument empty.m.doc (← play removed "<c-v>").m.doc)
    "Paste into that exact field without replacing the notebook"
  Walk.presets notebook
  let flagged := Value.ofKind Kinds.bool [(Kinds.bytes, .blob [1]), (Kinds.name, Value.text "detail")]
  check ((text (unseen {doc := {root := some flagged}})).contains "detail")
    "A boolean with additional fields cannot collapse to a single word"

private def checkFocusedPane (check : Bool → String → IO Unit)
    (text : Boxed.Window → String) (play : Boxed.Window → String → IO Boxed.Window)
    (blank byTab : Boxed.Window) : IO Unit := do
  let side ← play byTab "<c-e>"
  check (side.m.otherFocus.isSome && sameDocument side.m.doc byTab.m.doc &&
    side.m.undo.length == byTab.m.undo.length) "Inspect the second operand without an edit"
  let some sideLayout := side.other | throw (IO.userError "Missing focused secondary pane")
  let sidePage : Boxed.Page := ⟨sideLayout.pieces⟩
  let p ← shownPointIn (sidePage.presented (side.viewAt side.otherOrigin)) side.otherOrigin (· == "3")
  let zoomed ← play side (tap p ++ " <c-a> 36 <enter> <enter>")
  check (text zoomed == "36" && zoomed.m.selection.isSome)
    "Edit the focused operand without opening a sibling outside its pane"
  let updated ← play zoomed "<c-s-\\>"
  check ((text updated).contains "2 + 36 ↦ 38 : Nat") "Read the edit through the original expression"
  let original ← play updated "<c-z> <c-s-\\>"
  check (text original == "3" && sameDocument original.m.doc byTab.m.doc)
    "Undo in the document updates the other pane"
  let gone ← play original "<c-z>"
  check ((text gone).contains "no longer available" && gone.m.selection.isNone)
    "Undoing the insertion leaves the focused pane explicitly empty"
  let whole ← play gone "<c-[>"
  check (whole.m.focus.isNone && !whole.m.can .goBack &&
    sameDocument whole.m.doc gone.m.doc && whole.m.can .redo)
    "A focused pane can return to the document after its only destination disappears"
  let returnedValue ← play gone "<c-s-z>"
  check (text returnedValue == "3" && sameDocument returnedValue.m.doc byTab.m.doc)
    "Redo restores the same location"
  let unsplit ← play returnedValue "<c-\\>"
  check (unsplit.m.focus.isNone && unsplit.m.split.isNone && text unsplit == text byTab)
    "Closing a focused split returns to the document"
  let fruit ← play blank "%1200,600 <enter> <enter> section <enter> Fruit <enter>"
  let fruitPanes ← play fruit "<c-\\> <c-s-\\> <c-1> <c-s-\\>"
  let arrow ← placedMarkPoint fruitPanes (· == .target .disclosure)
  let folded ← play fruitPanes (tap arrow)
  Walk.navigation folded
  let expanded ← play folded "<c-s-\\>"
  let again ← play expanded "<c-s-\\>"
  check ((text folded).contains "▸ Fruit" && (text expanded).contains "▾ Fruit" &&
    text again == text folded) "Folding a section in one pane leaves the other pane open"


private unsafe def checkStorage (check : Bool → String → IO Unit) : IO Unit := do
  for n in [0, 1, 255, 256, 65535, 65536, 65537, 70000] do
    let vs := (List.range n).map (fun i => Value.blob (Value.bytes8 i.toUInt64))
    let v := Value.listOf vs
    let .list xs := v | throw (IO.userError "List construction")
    check (xs.size == n && xs.toList.map Prod.snd == vs) s!"Preserve all {n} values in order"
    let m : Model := {doc := {root := some v}}
    let opened := m.within [] true
    let some sel := opened.selection | throw (IO.userError "Missing insertion")
    check ((opened.at? sel.path).isNone) s!"An insertion must be fresh at {n}"
    let added := opened.put sel.path (.blob [42])
    let some (.list ys) := added.doc.root | throw (IO.userError "Insertion lost list")
    check (ys.size == n+1 && ys.toList.drop 1 == xs.toList &&
      sameDocument added.undone.doc m.doc) s!"Insert first without replacement at {n}"
  for input in ["{} {}", "{\"root\":\"A\",\"root\":\"B\"}", "{\"root\":[0x00:\"A\",0x0080:\"B\"]}",
      "{\"root\":[0x:\"A\"]}", "{\"root\":[0x01:\"A\",0x01:\"B\"]}",
      s!"\{\"binders\":\{\"a\":{Kinds.isa.hex},\"a\":{Kinds.bytes.hex}}}"] do
    check (!(← GidText.parse input).isOk) s!"Reject ambiguous input {input}"
  let pair := [(Kinds.name, Value.text "first"), (Kinds.name, Value.text "last")]
  let fields : Record := Ordered.ofList pair
  check (fields.get? Kinds.name == some (.text "first")) "Bulk construction retains the first duplicate"
  let a := Position.between none none
  let b := Position.between (some a) none
  check (!sameDocument {root := some (.listOne a (.text "same"))} {root := some (.listOne b (.text "same"))})
    "Stored list positions distinguish equal contents"
  let binders := s!"\"binders\":\{\"a\":{Kinds.name.hex},\"b\":{Kinds.name.hex}}"
  for key in ["root", "cells"] do
    let single := "{" ++ binders ++ ",\"" ++ key ++ "\":{a:0x01}}"
    check (← GidText.parse single).isOk "Two binders may name the same identity"
    let input := "{" ++ binders ++ ",\"" ++ key ++ "\":{a:0x01,b:0x02}}"
    check (!(← GidText.parse input).isOk) "Reject two spellings of a duplicate identity"
  for length in [0, 1, 7, 8, 9, 16] do
    let bytes := List.replicate length 255
    let u := Value.literal Kinds.u64 bytes
    let f := Value.literal Kinds.f64 bytes
    check (u.u64?.isSome == (length == 8) && f.f64?.isSome == (length == 8)) "Require exact numeric size"
    if length != 8 then
      check ((Model.lineWrites [] u "2").isNone && (Model.lineWrites [] f "2").isNone)
        "A numeric edit cannot truncate a malformed payload"
  let raw := "before\x00after"
  let doc : Document := {root := some (Value.text raw)}
  let gid := GidText.write doc []
  let m := ({} : Model).openAt []
  let c ← Outside.Clipboard.inMemory
  let files ← Outside.Files.inMemory
  for (clip, expected) in [(Clip.plain gid, some gid), (.gid gid, some raw), (.gid (gid ++ gid), none)] do
    discard <| c.set clip
    let (pasted, _) ← Outside.syncPass files .none c {m with pasteAsked := true}
    check (pasted.doc.root.bind Value.text? == expected) "Paste according to format and reject broken copies"

  let give := fun (m : Model) => do
    let (made, changed) ← Outside.syncPass files .none c m
    pure (if changed then made.emitted else [])
  let base : Model := {doc := {root := some (Value.text "before")}, file := some "batch.gid"}
  let w := unseen (base.select {path := [], kind := .value})
  let batch ← Outside.batch ⟨c.set, give⟩ w (App.batches [.key 's'.toNat.toUInt32 true App.Mods.control, .text "!"])
  let .ok saved ← files.read "batch.gid" | throw (IO.userError "Missing save in batch")
  check (saved == Protocol.savePayload w.m && batch.m.dirty &&
    batch.m.doc.root.bind Value.text? == some "before!") "Save the snapshot at Ctrl+S before the next edit"
  let selected := w.input (.key 'a'.toNat.toUInt32 true App.Mods.control)
  let one := selected.input (.preedit "ni" 0 2)
  let two := (one.input (.key 8 true 0)).input (.preedit "日本" 0 2)
  check (one.compositionScene.isSome && two.compositionScene.isSome &&
    sameDocument two.m.doc w.m.doc && two.m.selection == selected.m.selection &&
    (two.input (.preedit "" 0 0)).composition.isNone && (two.input (.focus false)).composition.isNone)
    "Composition previews, cancellation and focus loss preserve the selected text"
  let committed := two.input (.text "日本")
  check (committed.composition.isNone && committed.m.doc.root.bind Value.text? == some "日本" &&
    committed.m.undo.length == 1 && sameDocument committed.m.undone.doc w.m.doc)
    "Commit composed text exactly once"
  let path := unseen {prompt := some (.path .save (.of "x") none)}
  for target in [path, unseen m] do
    let preview := target.input (.preedit "日" 1 0)
    check (preview.inputAt.isSome && preview.compositionScene.isSome &&
      (preview.input (.text "日")).composition.isNone) "Compose in a prompt and a query"

/-- Check the actual targets after placement, including scaled windows.
Click by the room of a control, independently of its text or padding. -/
private def checkCards (check : Bool → String → IO Unit)
    (play : Boxed.Window → String → IO Boxed.Window) (blank tour : Boxed.Window) : IO Unit := do
  let visible (w : Boxed.Window) := do
    let placed := w.laid
    for over in placed.overs do
      for (t, localPoint, room) in over.placed.rooms do
        let p := over.at_ + localPoint
        let bar := match t with
          | .menu tag => tag < Menu.entryTag && tag != Menu.popupTag && tag < Menu.pageTag
          | _ => false
        let top := if bar then 0 else w.bar.count
        check (p.x.count ≥ 0 && (p.x + room.width).count ≤ w.width.count &&
          (p.y - room.ascent).count ≥ top && (p.y + room.descent).count ≤ w.height.count)
          s!"Target at {p.x.count},{p.y.count} outside {w.width.count} by {w.height.count}"
  let click (w : Boxed.Window) (t : Boxed.Target) := do
    let some (p, room) := w.laid.roomOf t | throw (IO.userError "Missing card target")
    let x := (p.x + room.width.half).count
    let y := p.y.count
    let moved ← play w s!"~{x},{y}"
    check (moved.laid.targetAt ⟨.ofDevice x, .ofDevice y⟩ == some t)
      "Hover shifted the control before the press"
    play moved s!"@{x},{y}"
  for size in ["%180,120", "%360,240 %960", "%250,190 %720", "%480,280", "%980,540"] do
    let start ← play blank size
    visible start
    let mut w ← play start "<f10>"
    for i in [:Menu.all.length] do
      let some menu := Menu.all[i]? | throw (IO.userError "Missing menu")
      let enabled := menu.commands.zipIdx.filter fun (c, _) => w.m.can c
      for (key, expected) in [("<end>", enabled.getLast?), ("<home>", enabled.head?)] do
        w ← play w key
        let cursor := expected.map Prod.snd
        check (w.m.menu == some (i, cursor) &&
          cursor.all fun k => (w.laid.roomOf (.menu (Menu.entryTag + k))).isSome)
          s!"{key} skips disabled entries in {menu.label} at {size}"
      for _ in [:menu.commands.length] do
        visible w
        let some (index, cursor) := w.m.menu | throw (IO.userError "Menu closed")
        check (index == i && (w.laid.roomOf (.menu i)).isSome &&
          (w.laid.roomOf (.menu Menu.popupTag)).isSome &&
          cursor.all fun k => (w.laid.roomOf (.menu (Menu.entryTag + k))).isSome)
          s!"{menu.label} lost its active command at {size}"
        w ← play w "<down>"
      w ← play w "<right>"
    let prompt ← play start "<c-o>"
    visible prompt
    check ((← click prompt (.prompt Prompt.cancelTag)).m.prompt.isNone) "Cancel the file prompt"
    let browser ← play start "<c-l> <down> <down> <down>"
    visible browser
    check ((browser.laid.roomOf (.prompt (Model.browserRow + 3))).isSome) "Browser selection scrolled away"
    let libraries ← click browser (.prompt Model.browserLibraries)
    visible libraries
    check ((← click libraries (.prompt Prompt.cancelTag)).m.prompt.isNone) "Close the library browser"
    let offered ← play start "<tab> <down>"
    visible offered
    check ((offered.laid.roomOf (.offer 1)).isSome) "Keep the active completion in a narrow window"
    let dirty ← play start "<tab> 7 <enter> <c-n>"
    visible dirty
    check (dirty.m.prompt.isSome && (← click dirty (.prompt Prompt.cancelTag)).m.dirty)
      "Cancel discard in a narrow window"
  -- The active projection is visible in the real menu bar and View card.
  -- Changing display mode must not change the document or undo history.
  let texts (w : Boxed.Window) :=
    w.laid.overs.flatMap fun o =>
      o.placed.leaves.flatMap fun (origin, _, shapes) =>
        shapes.filterMap fun
          | .text at_ _ _ _ s => some (o.at_ + origin + at_, s)
          | _ => none
  for (keys, preset, label) in [("<c-1>", Preset.all, "Normal View"),
      ("<c-2>", .plain, "Inspect Fields"), ("<c-3>", .raw, "Inspect Raw GID")] do
    let switched ← play tour ("%1050,600 " ++ keys)
    check (switched.m.preset == preset && sameDocument switched.m.doc tour.m.doc &&
      switched.m.dirty == tour.m.dirty && switched.m.undo.length == tour.m.undo.length)
      s!"Projection {label} must not edit the GID"
    check (if preset == .all then !(texts switched).any (fun (_, s) => s.startsWith "Normal · ") else
      (texts switched).any (fun (_, s) => s.startsWith (Boxed.presetTitle preset ++ " · ")))
      s!"Missing active projection in the title: {label}"
    let view ← play switched "<f10> <right> <right>"
    let words := texts view
    let markers := words.filter fun (_, s) => s == "•"
    check (view.m.menu.map Prod.fst == some 2 && markers.length == 1 &&
      markers.any fun (p, _) => words.any fun (q, s) => p.y == q.y && s == label)
      s!"The active View marker must identify {label}, not the hover row"
    visible view
  check (Boxed.presetTitle (.exceptKinds [Kinds.section_]) == "Inspect selected kinds" &&
    Boxed.commandPreset .presetAll != some (.exceptKinds [Kinds.section_]))
    "A per-kind projection override is not All"
  let raw ← play tour "<f10> <end> <c-3>"
  let prompt ← play raw "<f10> <c-s-s>"
  check (raw.m.menu.isNone && raw.m.preset == .raw && !raw.m.quitAsked &&
    prompt.m.menu.isNone && prompt.m.prompt.isSome)
    "Shortcuts close the open menu and run their own command, including Shift"
  let small ← play tour "%180,120"
  let file ← click small (.menu 0)
  let edit ← click file (.menu (Menu.switchTag + 1))
  let view ← click edit (.menu (Menu.switchTag + 2))
  check (view.m.menu.map Prod.fst == some 2 && (← play view "<wheel-down>").scroll == small.scroll)
    "Menu arrows stay put and wheel input cannot scroll the page behind them"
  let some page := view.laid.overs.findSome? (fun over => over.placed.rooms.findSome? fun
    | (.menu tag, _, _) => if Menu.pageTag ≤ tag && tag < Menu.entryTag then some tag else none
    | _ => none) | throw (IO.userError "No way to reach the later commands")
  let more ← click view (.menu page)
  visible more
  let split ← click more (.menu (Menu.entryTag + 4))
  check (split.m.menu.isNone && split.m.split.isSome && sameDocument split.m.doc tour.m.doc)
    "The second page of View executes Split Pane by its original command index"
  let wide ← play more "%1050,600"
  check ((wide.laid.roomOf (.menu 4)).isSome && (wide.laid.roomOf (.menu (Menu.entryTag + 4))).isSome)
    "Restore all headings without closing the active menu"

private def checkOfferScroll (check : Bool → String → IO Unit) (first : Boxed.Window) : IO Unit := do
  let some (at_, _) := first.laid.roomOf (.offer 0) | throw (IO.userError "Missing completion")
  let x := at_.x.count.toFloat + 2
  let y := at_.y.count.toFloat
  let moved := first.wheels [⟨x,y,0,1⟩, ⟨x,y,0,-1⟩]
  check (moved.scroll == first.scroll && moved.m.selection == first.m.selection &&
    (moved.laid.roomOf (.offer 0)).isNone && (moved.laid.roomOf (.offer 2)).isSome)
    "Clamp each wheel delta in the card without moving the choice or document"
  let chosen := moved.step (.press x y 0 true 1 0)
  let pointed := moved.moves [⟨x + 1, y⟩, ⟨x, y⟩]
  check (pointed.offerStart == moved.offerStart &&
    sameDocument (pointed.step (.key 13 true 0)).m.doc chosen.m.doc)
    "Moving to a scrolled offer keeps the same row under the pointer"
  let down (w : Boxed.Window) := w.step (.key Model.keyDown true 0)
  let byKey := (down (down (down first))).step (.key 13 true 0)
  check (sameDocument chosen.m.doc byKey.m.doc && chosen.m.selection == byKey.m.selection)
    "Click the scrolled row by its displayed index"
  let resized := moved.step (.resize 540 165)
  let key := resized.step (.key Model.keyDown true 0)
  check ((key.laid.roomOf (.offer 1)).isSome && ((moved.step (.text "ntbk")).laid.roomOf (.offer 0)).isSome)
    "Keyboard choice and changed query reveal their offer"

private def checkContainers (check : Bool → String → IO Unit)
    (text : Boxed.Window → String) (play : Boxed.Window → String → IO Boxed.Window)
    (blank : Boxed.Window) : IO Unit := do
  let middle ← play blank "<tab> [ 11 <tab> 22 <tab> 33 <enter> <home> <left>"
  let value (w : Boxed.Window) := w.m.selection.bind fun s => w.m.at? s.path
  for keys in ["<enter> <esc>", "<s-enter> <esc>", "<enter> xyz <esc>"] do
    let back ← play middle keys
    check (value back == some (.u64 22) && sameDocument back.m.doc middle.m.doc)
      s!"Return to the element that opened the insertion with {keys}"
  let gap ← play middle "<c-x>"
  check (value (← play gap "<back>") == some (.u64 11) && value (← play gap "<del>") == some (.u64 33))
    "Leave a gap towards the key that dismissed it"
  let numbers ← play middle "<c-u>"
  let record ← play blank "<tab> { width <enter> 3 <enter> <c-u>"
  for w in [numbers, record, ← play record "<c-3>"] do
    let closed ← play w "<space>"
    check ((text closed).contains "▸" && !(text closed).contains "3" && sameDocument closed.m.doc w.m.doc &&
      closed.m.selection == w.m.selection && closed.m.undo.length == w.m.undo.length &&
      text (← play closed "<space>") == text w)
      "Space toggles the selected container and never starts a replacement"
    let collapsed ← play w "<c-up> <c-up>"
    let expanded ← play collapsed "<f10> <c-down> <c-down>"
    check (text collapsed == text closed && text expanded == text w && expanded.m.menu.isNone &&
      expanded.m.selection == w.m.selection && sameDocument w.m.doc expanded.m.doc &&
      expanded.m.undo.length == w.m.undo.length)
      "Directional folding is idempotent and shares the Space disclosure"
    let some (at_, room) := closed.page.selectedRoom | throw (IO.userError "No closed container")
    let point := closed.origin + at_
    let opened ← play closed s!"@{point.x.count + min 3 room.width.count},{point.y.count}"
    check (text opened == text w) "Click the collapsed container's disclosure to reopen it"
  let adding ← play numbers "<space> <enter>"
  check ((text adding).contains "11" && sameDocument adding.m.doc numbers.m.doc)
    "Enter after folding reveals the insertion without replacing the list"
  let notebook ← play blank "<enter> <enter> \"hello <enter> <enter> 42 <enter>"
  let range ← play notebook "<c-a>"
  let all ← play range "<c-a>"
  check (range.m.typedSelected == some "42" && all.page.notebookSelected &&
    all.m.selection == some { path := [] }) "Select the text, then the entire notebook"
  let query ← play all "123"
  check ((text query).contains "123" && sameDocument query.m.doc all.m.doc &&
    text (← play query "<esc>") == text all &&
    sameDocument (← play query "<enter> <c-z>").m.doc all.m.doc)
    "Replacing a notebook shows the query, supports Escape and undoes in one step"
  let nested ← play all "<c-c> <down> <c-v>"
  check (value nested == all.m.doc.root && nested.m.selection.any (!·.path.isEmpty) &&
    sameDocument (← play nested "<c-z>").m.doc all.m.doc)
    "Pasting a whole notebook into an entry selects the embedded notebook"
  let cut ← play all "<c-x>"
  check (cut.m.doc.root.isNone && sameDocument (← play cut "<c-v>").m.doc all.m.doc)
    "Cut and paste a notebook as one value"
  let focused ← play blank "<tab> [ [ 22 <enter> <c-u> <c-e> <c-s-\\> <right> <c-a> <c-a>"
  check (focused.m.selection.map (·.path) == focused.m.focus.map (·.path) && focused.m.focus.isSome)
    "Select the root of the active pane"
  let released := numbers.input (.key 65595 false 0)
  let held := released.input (.key 65595 true App.Mods.control)
  let layers (w : Boxed.Window) := (w.paneHighlights w.presented w.view true none).1.length
  check (layers held == layers released + 3 && layers (held.input (.key 65595 false 0)) == layers released &&
    !(held.input (.focus false)).commandHeld && held.scroll == numbers.scroll)
    "Ctrl reveals all three draggable numbers and release clears the preview"

private def checkBlobs (check : Bool → String → IO Unit)
    (text : Boxed.Window → String) (play : Boxed.Window → String → IO Boxed.Window)
    (blank : Boxed.Window) : IO Unit := do
  let odd ← play blank "<c-3> <tab> 0xf <enter>"
  check (odd.m.doc.root.isNone && odd.m.offers.isEmpty) "Do not create a cell from half a byte"
  let bytes ← play odd "F00 <enter> <c-s> <enter>"
  check (equal bytes.m.doc.root (some (.blob [255, 0])) && text bytes == "0xff00")
    "Read mixed-case hex in Raw GID"
  let half ← play bytes "<back> <enter>"
  check (!half.m.dirty && text half == "0xff0" && sameDocument half.m.doc bytes.m.doc)
    "Half a byte is a draft over the stored bytes"
  let changed ← play half "a <enter>"
  check (equal changed.m.doc.root (some (.blob [255, 10])) &&
    sameDocument (← play changed "<c-z>").m.doc bytes.m.doc)
    "Correct an incomplete byte and undo it"
  let reopened ← play changed "<c-s> <c-n> <c-o> untitled.gid <enter>"
  check (sameDocument changed.m.doc reopened.m.doc && text reopened == "0xff0a")
    "Save and reopen a blob"

private def checkCompletions (check : Bool → String → IO Unit)
    (play : Boxed.Window → String → IO Boxed.Window) (blank : Boxed.Window) : IO Unit := do
  let targets (query name : String) := (Model.nameMatch? query name).map (·.positions)
  check (targets "NtBk" "notebook" == some [0, 2, 4, 7] &&
    targets "ok" "notebook" == some [6, 7] && targets "nnb" "notebook" == none)
    "Underline the actual match, preferring adjacent letters and consuming each letter once"
  let offer (name : String) : Model.Offer := ⟨name, "cell", .insert, none, id⟩
  let results := Model.searchOffers "ab" [] [] [] (["arab", "a-b", "abc", "ab"].map offer)
  check (results.map (·.text) == ["ab", "abc", "arab", "a-b"])
    "Rank exact, prefix and substring matches ahead of scattered letters"
  let first ← play blank "<enter> <enter> <down> <down> <up>"
  let some row := first.laid.roomOf (.offer 0) | throw (IO.userError "Missing first offer")
  let keyboard ← play first "<enter>"
  let pointer ← play first s!"@{row.1.x.count + 2},{row.1.y.count}"
  check (sameDocument keyboard.m.doc pointer.m.doc && !sameDocument first.m.doc keyboard.m.doc)
    "Return takes the highlighted first offer even on a blank query"
  let root ← play blank "<tab>"
  let some (at_, _) := root.laid.roomOf (.offer 2) | throw (IO.userError "Missing drawing")
  let p : App.Motion := ⟨at_.x.count.toFloat + 2, at_.y.count.toFloat⟩
  let pointed := root.moves [p, ⟨0, 0⟩]
  let clicked := root.step (.press p.x p.y 0 true 1 0)
  check (sameDocument (← play pointed "<enter>").m.doc clicked.m.doc)
    "Return follows the last row crossed, even when the pointer ends outside the picker"
  let up ← play (root.moves [p]) "<up>"
  check ((up.moves [p]).m.selection == up.m.selection &&
    (up.m.selection.bind (·.editing)).bind Editing.chosen == some 1)
    "An arrow keeps its choice under a stationary pointer"
  let abbreviated ← play blank "<tab> ntbk"
  check (abbreviated.m.offers.head?.any (·.text == "notebook") &&
    sameDocument (← play abbreviated "<enter>").m.doc (← play blank "<enter> <enter>").m.doc)
    "Choose a notebook by abbreviation at the empty root"

/-- Count actual Lean command elaborations. A chain of references,
an edit in one of its leaves, and a broken declaration all exercise
whether the next picker really has the right compiler inputs. -/
private def checkCompletionIndex (rt : Run.Runtime) (check : Bool → String → IO Unit)
    (doc : Document) (path : Path) : IO Unit := do
  let some (square, _, body) := (Model.namedCells {doc}).find? (fun (_, n, _) => n == "square")
    | throw (IO.userError "Missing square")
  let alias ← CellId.new
  let second ← CellId.new
  let wrapper (name : String) (id : CellId) :=
    Value.ofKind Kinds.valueWrapper [(Kinds.name, Value.text name), (Kinds.value, Value.cell id)]
  let cells := (doc.cells.insert alias (wrapper "alias" square)).insert second (wrapper "second" alias)
  let m : Model := {doc := {doc with cells}}
  let runs ← IO.mkRef 0
  let count : Completion.Elaborate := fun env command => do
    runs.modify (· + 1)
    Completion.elaborate env command
  let build (m : Model) (previous : Completion.Index) (n : Nat) := do
    runs.set 0
    let index ← Completion.definitions rt m previous count
    let actual ← runs.get
    check (actual == n) s!"Expected {n} declaration elaborations, saw {actual}"
    return index
  let baseline ← Completion.definitions rt {doc} {}
  let baseCount := baseline.available.map (·.2.size) |>.getD 0
  let cold ← build m {} (baseCount + 2)
  let some blank := m.doc.delete path | throw (IO.userError "Missing reference")
  let warm ← build {doc := blank} cold 0
  let some renamed := body.set [.key Kinds.name] (.text "renamed") | throw (IO.userError "Missing name")
  let changedName ← build {doc := {doc with cells := cells.insert square renamed}} warm 0
  let broken := Value.ofKind Kinds.valueWrapper [(Kinds.name, Value.text "square"), (Kinds.value, .cell Kinds.name)]
  let bad ← build {doc := {doc with cells := cells.insert square broken}} changedName 0
  let recovered ← build m bad 3
  let some (_, snapshots) := recovered.available | throw (IO.userError "Missing index")
  check (snapshots.size == baseCount + 2) "Recover the full index after a broken definition"
  let alternative := Value.ofKind Kinds.valueWrapper [(Kinds.name, Value.text "square"), (Kinds.value, .text "changed")]
  let other : Model := {doc := {blank with cells := cells.insert square alternative}}
  let updated ← build other recovered 3
  let some types ← Completion.ask rt (← IO.mkRef updated) other path | throw (IO.userError "Missing types")
  check (types.references.get? second |>.any fun t => t.text == "String" && !t.preferred)
    "A changed dependency must invalidate its transitive users"
  let fresh ← Completion.ask rt (← IO.mkRef {}) other path
  check (fresh.any fun t => t.heading == types.heading &&
    t.references.toList.map (fun (c, r) => (c, r.text, r.preferred)) ==
    types.references.toList.map (fun (c, r) => (c, r.text, r.preferred)))
    "Incremental answers agree with a cold picker"
  let removed ← build {doc} updated 1
  check (removed.available.any (·.2.size == baseCount)) "Discard deleted definitions"
  let imported : Model := {doc, extraLib := ⟨[(alias, wrapper "import" square)]⟩}
  let added ← build imported removed 1
  let _ ← build {doc, extraLib := ⟨[(alias, alternative)]⟩} added 1
  let async ← Outside.AsyncEval.new
  -- The very same definitions are available in an ordinary record.
  -- Browsing its offers must not start the compiler or wait for the index.
  let graph : Model := {doc := {doc with root := some (.record .nil)}}
  let (plain, _) ← async.withPicker rt (graph.openAt [.key Kinds.value], false)
  check ((← async.picker.get).isNone && (← async.index.get).available.isNone &&
    (plain.pickerReply matches .answered none) && plain.offers.any (·.reference == some square))
    "Ordinary graph offers are immediate, even with functions in the document"
  let hints : PickerHints := ⟨"Related entries", (∅ : Std.TreeMap CellId ReferenceHint).insert square
    ⟨"recently visited", true⟩⟩
  let suggested := {plain with pickerReply := .answered (some hints)}
  check (suggested.offers.head?.any fun o => o.reference == some square &&
    (o.hint? hints).any (·.text == "recently visited"))
    "An ordinary picker can promote a reference by identity without type information"
  let (pending, _) ← async.withPicker rt (({doc := blank} : Model).openAt path, false)
  let some worker ← async.picker.get | throw (IO.userError "Missing completion worker")
  let .ok _ := worker.task.get | throw (IO.userError "Completion worker failed")
  let (answered, _) ← async.withPicker rt (pending, false)
  check ((pending.pickerReply matches .checking) && (← async.index.get).available.isSome &&
    answered.offers.head?.any (·.reference == some square))
    "The first expression picker builds the index and ranks references"
  let selection : Selection := {path, editing := some (.query (.of ""))}
  let openPicker : Model := {doc := blank, selection := some selection, pickerReply := .checking}
  let late := some (⟨Task.pure (.ok (some types)), true⟩ : Outside.PickerWork)
  async.picker.set late
  let (closed, _) ← async.withPicker rt (openPicker.selecting none, false)
  check (closed.pickerHints.isNone && !(← async.busy)) "An answer cannot reopen a closed picker"
  async.picker.set late
  let chosen := openPicker.selecting (some {selection with editing := some (.query (.of "") (some 0))})
  let (held, _) ← async.withPicker rt (chosen, false)
  check (held.offers.map (·.text) == chosen.offers.map (·.text) && held.pickerHints.isNone)
    "Never move the selected row under a late result"

/-- Locate a visible, actually hit-tested reference by its semantic path
rather than by a coordinate in the old projection. -/
private def referenceClick (w : Boxed.Window) (name : String) (inPath : Path → Bool) : IO String := do
  for (base,piece) in w.presented.placed do
    for (mark,origin,room) in piece.fitted.placed.rooms do
      if let some o := mark.stop? then
        if o.kind == .value && inPath o.path && o.cell.any (fun c => w.m.doc.name? w.m.library c == some name) then
          let point := origin + (⟨room.width.half,0⟩ : Point)
          if (Boxed.hitAt piece point).any (fun h => h.target.path == o.path && h.target.kind == .value) then
            let p := w.origin + base + point
            return s!"@{p.x.count},{p.y.count}"
  throw (IO.userError s!"Missing actual code reference: {name}")

private def checkTypeHints (rt : Run.Runtime) (check : Bool → String → IO Unit)
    (play : Boxed.Window → String → IO Boxed.Window) : IO Unit := do
  let .ok doc ← GidText.parse (Progred.Embedded.oddSquares)
    | throw (IO.userError "Missing odd squares")
  let original := unseen { doc } 810
  let first (w : Boxed.Window) (expected name : String) : Bool := Id.run do
    let some ts := w.m.pickerHints | return false
    let some o := w.m.offers.head? | return false
    return ts.heading == "Expected   " ++ expected && o.text == name && Model.Offer.preferred ts o
  let clickSquare ← referenceClick original "square" (·.contains (.key Kinds.expression))
  let map ← play original (clickSquare ++ " <back> <enter>")
  check (first map "Nat → Nat" "square" && map.m.offers[1]?.any (·.text == "odd"))
    "Map wants a number. Keep the predicate available below square"
  let some sel := map.m.selection | throw (IO.userError "Missing picker")
  checkCompletionIndex rt check doc sel.path
  let some (p, _) := map.laid.roomOf (.offer 0) | throw (IO.userError "Missing ranked offer")
  let clicked ← play map s!"@{p.x.count + 2},{p.y.count}"
  let keyboard ← play map "<down> <enter>"
  check (sameDocument clicked.m.doc doc && sameDocument keyboard.m.doc doc &&
    keyboard.m.pickerHints.isNone) "Click or accept the first ranked row and clear the hint"
  let .ok twins ← GidText.parse ((Progred.Embedded.oddSquares).replace "name: \"square\"" "name: \"odd\"")
    | throw (IO.userError "Missing duplicate-name example")
  let sameName ← play (unseen { doc := twins, selection := keyboard.m.selection } 810) "<back> <enter>"
  check (first sameName "Nat → Nat" "odd" && sameName.m.offers[1]?.any (·.text == "odd") &&
    sameDocument (← play sameName "<down> <enter>").m.doc twins)
    "Use the actual cell when two candidates have identical names"
  let clickOdd ← referenceClick keyboard "odd" (·.contains (.key Kinds.expression))
  let filter ← play keyboard (clickOdd ++ " <back> <enter>")
  check (first filter "Nat → Bool" "odd") "Changing holes changes the expected type"
  let typed ← play filter "square"
  check (typed.m.offers.head?.any (·.text == "square") &&
    typed.m.pickerHints.any (·.heading == "Expected   Nat → Bool")) "An explicit name beats a type match"
  let rejected ← play typed "<enter>"
  let .ok saved ← GidText.parse (Protocol.savePayload rejected.m)
    | throw (IO.userError "Could not read ill-typed document")
  check (rejected.m.results.any (·.2 matches .failed ..) &&
    sameDocument saved rejected.m.doc && !sameDocument saved doc &&
    sameDocument (← play rejected "<c-z>").m.doc filter.m.doc)
    "Keep a type error editable, serializable and undoable"
  let over ← play original (clickSquare ++ " o <back>")
  check (first over "Nat → Nat" "square" && sameDocument (← play over "<esc>").m.doc doc)
    "Replacing a reference asks at its own path. Escape restores it"
  let clickN ← referenceClick original "n" (fun path => path.contains (.key Kinds.body) &&
    (original.m.at? (path.take 2)).any (fun v => match v with
      | .cell c => original.m.doc.name? original.m.library c == some "square"
      | _ => false))
  let parameter ← play original (clickN ++ " <back> <enter>")
  check (first parameter "Nat" "n" && sameDocument (← play parameter "<down> <enter>").m.doc doc)
    "Resolve the parameter in square, even though both functions have an n"

private def browser? (w : Boxed.Window) : Option Browser :=
  match w.m.prompt with
  | some (.browse b) => some b
  | _ => none

private def checkSearch (check : Bool → String → IO Unit)
    (play : Boxed.Window → String → IO Boxed.Window) (blank : Boxed.Window) : IO Unit := do
  for (query, spelling) in [("*", "×"), ("×", "×"), ("<=", "≤"), ("==", "="), ("->", "→")] do
    let some op := Builtin.functions.find? (·.symbol == some spelling)
      | throw (IO.userError s!"Missing operator {spelling}")
    let found ← play blank s!"<c-l> {query} <enter>"
    let called ← play blank s!"<tab> {query} <enter>"
    check ((browser? found).any (·.view == .definition op.id) &&
      called.m.at? [.key Kinds.function] == some (.cell op.id))
      s!"Find the same operator by {query} in the browser and picker"
  let some times := Builtin.functions.find? (·.symbol == some "×")
    | throw (IO.userError "Missing multiplication")
  let some nat := Builtin.functions.find? (·.name == "Nat")
    | throw (IO.userError "Missing Nat")
  let other ← CellId.new
  let kind ← CellId.new
  let hidden := Builtin.kind "Hidden" []
  let localCells := ({} : Std.ExtTreeMap CellId Value).insert times.id (Builtin.named "mine")
    |>.insert other (Builtin.named "mine")
    |>.insert nat.id (Builtin.named "renamed")
  let extra := [(other, hidden), (kind, Builtin.kind "Visible" []), (kind, hidden)]
  let w := unseen {doc := {cells := localCells}, extraLib := ⟨extra⟩}
  let offers ← play w "<tab> mine"
  check ((offers.m.offers.filter (fun o => o.text == "mine" && !o.isNew)).map (·.detail) == ["cell", "cell"] &&
    (w.m.kindsOffered.filter (fun x => x.1 == kind || x.1 == other)) == [(kind, "Visible")])
    "Offer each visible identity once, even when two names match or an earlier definition changes kind"
  let renamed ← play w "<tab> renamed"
  check ((renamed.m.offers.filter (fun o => o.text == "renamed" && !o.isNew)).map (·.detail) == ["cell"])
    "A replacement for a built-in type uses its own kind"
  let star ← play w "<c-l> *"
  check ((browser? star).any (fun b => (star.m.browseRows b).isEmpty) &&
    (w.m.symbolOffers [] "*").isEmpty) "A shadowed operator has no stale keyboard alias"

private def checkListGaps (check : Bool → String → IO Unit)
    (play : Boxed.Window → String → IO Boxed.Window) : IO Unit := do
  let items := [Value.text "a long first item", Value.text "a long second item"]
  let w := unseen {doc := {root := some (.listOf items)}} 215
  let mut tested := 0
  for (base, piece) in w.presented.placed do
    for (mark, origin, room) in piece.fitted.placed.rooms do
      let some o := mark.stop? | continue
      unless o.kind == .insertion && room.ascent == 0 && room.width.count > 0 do continue
      let point := w.origin + base + origin + (⟨room.width.half, room.descent.half⟩ : Point)
      let over ← play w s!"~{point.x.count},{point.y.count}"
      let hover := over.hovered over.laid
      let some (.occurrence target at_ extent) := hover | throw (IO.userError "Missing list gap")
      let line := w.d.px 1
      let y := at_.y + (extent.descent - line).half
      check (target == o && (over.paneHighlights over.presented over.view true hover).1 ==
        [.fill (rectangle at_.x y extent.width line) Editor.hoverRing])
        "A stacked insertion previews one line inside the gap"
      let picked ← play over s!"@{point.x.count},{point.y.count}"
      check (picked.m.selection.any (fun sel => sel.path == o.path && sel.stage == .pending) &&
        sameDocument picked.m.doc w.m.doc) "Pressing a list gap opens its own empty slot"
      tested := tested + 1
  check (tested == 3) "Check insertion before, between and after stacked elements"

private def checkLabels (check : Bool → String → IO Unit) (text : Boxed.Window → String)
    (play : Boxed.Window → String → IO Boxed.Window) : IO Unit := do
  let age ← CellId.new
  let other ← CellId.new
  let field (v : Value) := Value.record (.cons age trivial v .nil)
  let cells := ({} : Std.ExtTreeMap CellId Value).insert age (Builtin.named "age")
    |>.insert other (Builtin.named "years")
  let root := Value.listOf [field (.u64 35), field (.u64 40)]
  let w := unseen {doc := {root := some root, cells}}
  let some first := (Position.spread 2).head? | throw (IO.userError "Missing first position")
  let path : Path := [.element first, .key age]
  let p ← labelPoint w path
  let selected ← play w s!"@{p.x.count},{p.y.count}"
  let edited ← play selected "<c-a> 36"
  check (edited.m.at? path == some (Value.u64 36) && edited.m.doc.cells == cells &&
    (text edited).contains "age: 40") "A press on a label edits just that field's value"
  let mouse ← play w s!"@c:{p.x.count},{p.y.count}"
  let keyboard ← play selected "<c-s-l>"
  check ((browser? mouse).any (·.view == .definition age) && browser? mouse == browser? keyboard &&
    (Graph.definition? w.m age).isNone) "Inspect a key with no value path by pointer or keyboard"
  let empty ← play keyboard "<enter> <back> <enter>"
  check ((browser? empty).any (fun b => b.view == .rename age && b.query.text.isEmpty) &&
    empty.m.undo.isEmpty) "Keep an empty rename open for correction"
  let draft ← play keyboard "<enter> years"
  check ((browser? draft).any (fun b => b.view == .rename age && b.query.text == "years") &&
    sameDocument draft.m.doc w.m.doc) "Type a new name without changing the definition yet"
  let cancelled ← play draft "<esc>"
  let same ← play keyboard "<enter> <enter>"
  check (cancelled.m.selection == selected.m.selection && cancelled.m.undo.isEmpty &&
    same.m.undo.isEmpty && same.m.prompt.isNone) "Cancel or accept an unchanged name without an edit"
  let renamed ← play draft "<enter>"
  check (renamed.m.doc.root == some root && renamed.m.doc.cells == cells.insert age (Builtin.named "years") &&
    renamed.m.selection == selected.m.selection && (text renamed).contains "years: 35" &&
    (text renamed).contains "years: 40") "Rename both uses without merging identically named cells"
  let undone ← play renamed "<c-z>"
  let redone ← play undone "<c-s-z>"
  check (sameDocument undone.m.doc w.m.doc && sameDocument redone.m.doc renamed.m.doc)
    "Undo and redo the whole rename in one step"
  let adding ← play (unseen {doc := {root := some (field (.u64 35)), cells}}) "<tab>"
  let label ← labelPoint adding [.key age]
  let chosen ← play adding s!"@c:{label.x.count},{label.y.count}"
  check (adding.m.selection.any (·.stage == .label) && chosen.m.prompt.isNone &&
    chosen.m.selection.any (fun sel => sel.stage == .edge && sel.path == [.key age]) &&
    chosen.m.undo.isEmpty) "Ctrl-click picks a key while adding a field"
  let refs := unseen {doc := {root := some (field (.cell other)), cells}}
  let q ← labelPoint refs [.key age]
  let picked ← play refs s!"@{q.x.count},{q.y.count}"
  check (picked.m.selectedCell == some other && picked.m.selectedField? == some age &&
    picked.m.selection.any (·.editing.isNone)) "Selecting a reference gives no caret in the shared name"
  -- The Navigate card states which cell each action will inspect. The
  -- selected reference and the field's key are deliberately different.
  let nav ← play picked "<f10> <right> <right> <right>"
  let words := nav.laid.overs.flatMap fun o =>
    o.placed.leaves.flatMap fun (_, _, shapes) =>
      shapes.filterMap fun
        | .text _ _ _ _ s => some s
        | _ => none
  check (nav.m.menu.map Prod.fst == some 3 &&
    words.contains "Go to Definition · years" &&
    words.contains "Find References… · years" &&
    words.contains "Field Definition… · age")
    "Show the actual reference and field targets separately in Navigate"
  let some (at_, room) := nav.laid.roomOf (.menu (Menu.entryTag + 3)) |
    throw (IO.userError "Missing Field Definition target")
  let fieldViaMenu ← play nav s!"@{(at_.x + room.width.half).count},{at_.y.count}"
  check ((browser? fieldViaMenu).any (·.view == .definition age) &&
    sameDocument fieldViaMenu.m.doc picked.m.doc && fieldViaMenu.m.undo.length == picked.m.undo.length)
    "The annotated command still inspects the original field key without writing"
  let lib := unseen {doc := {root := some (field (.u64 1))}, extraLib := ⟨[(age, Builtin.named "age")]⟩}
  check (!(Graph.details lib.m age []).any (·.name == "Rename…") &&
    sameDocument (lib.m.renameDefinition age "years").doc lib.m.doc) "Keep library definitions read-only"

private def checkGraph (check : Bool → String → IO Unit)
    (text : Boxed.Window → String) (play : Boxed.Window → String → IO Boxed.Window)
    (shop : Boxed.Window) : IO Unit := do
  let search ← play shop "<c-l> sbttl"
  let some catalog := browser? search | throw (IO.userError "Open the graph browser")
  let some row := (search.m.browseRows catalog).head? | throw (IO.userError "Find subtotal")
  let some subtotal := row.cell | throw (IO.userError "A catalog row identifies a cell")
  check (row.name == "subtotal") "Browse cells by abbreviated name"
  let detail ← play search "<enter>"
  let back ← play detail "<c-[>"
  check (browser? back == some catalog) "Going back in the browser restores the query and choice"
  let definition ← play back "<enter> <enter>"
  check (definition.m.focus.isSome && definition.m.referenceCell? == some subtotal &&
    !(text definition).contains "quote") "Focus the actual definition"
  let uses ← play definition "<c-s-g>"
  let some references := browser? uses | throw (IO.userError "Find the uses of a focused definition")
  check ((uses.m.browseRows references).length == 2) "One notebook entry and one use inside quote"
  let call ← play uses "<down> <enter>"
  check (call.m.focus.isNone && call.m.selectedCell == some subtotal &&
    call.m.selection.any (fun sel => sel.path.getLast? == some (.key Kinds.function)))
    "Jump to the function position of the call"
  let followed ← play call "<c-g>"
  let again ← play followed "<c-[>"
  check (followed.m.focus.isSome && again.m.selection == call.m.selection &&
    sameDocument shop.m.doc again.m.doc && again.m.undo.length == shop.m.undo.length)
    "Back returns to the exact call without a document edit"
  -- The trail leads through a use and a definition to the original order.
  let some use := call.m.selection | throw (IO.userError "Missing call site")
  let some removed := followed.m.write [.delete use.path]
    | throw (IO.userError "Cannot remove the call's function")
  let missing := (followed.edited removed.emitted).settled.sent
  let skipped ← play missing "%360,420 <c-[>"
  check (skipped.m.focus == definition.m.focus && skipped.m.trail.length == definition.m.trail.length &&
    skipped.m.undo.length == missing.m.undo.length && sameDocument skipped.m.doc missing.m.doc)
    "Back skips the deleted call site while keeping the edit"
  let recovered ← play missing "<c-z> <c-[>"
  check (recovered.m.focus.isNone && recovered.m.selection == call.m.selection &&
    recovered.m.can .redo && sameDocument recovered.m.doc call.m.doc)
    "Undo before Back makes the call site available again and preserves Redo"
  let some source := definition.m.focus | throw (IO.userError "Missing focused definition")
  let some removed := call.m.write [.delete source.path.dropLast]
    | throw (IO.userError "Cannot remove the notebook entry")
  let original ← play (call.edited removed.emitted).settled.sent "<c-[>"
  check (original.m.focus.isNone && original.m.selection.map (·.path) == shop.m.selection.map (·.path) &&
    !original.m.can .goBack && sameDocument original.m.doc removed.doc)
    "Back skips a missing focused view and returns to the previous order"
  let split ← play call "<c-e> <c-s-\\>"
  let previous ← play split "<c-[>"
  let other ← play previous "<c-s-\\> <c-[>"
  check (split.m.focus.isSome && previous.m.focus.isNone && other.m.focus == definition.m.focus)
    "Each pane follows its own Back history"
  let point ← firstTextPoint definition (.text "subtotal")
  let renamed ← play definition s!"@{point.x.count},{point.y.count} <c-a> total"
  let back ← overPoint renamed (.menu Menu.backTag)
  let renamed ← play renamed (tap back)
  check (renamed.m.focus.isNone && (text renamed).contains "def total (" && !(text renamed).contains "subtotal" &&
    sameDocument (← play renamed "<c-z>").m.doc shop.m.doc)
    "The Back button preserves a rename and Undo still reverses the edit"
  let library ← play shop "<c-l> <tab> add <enter> params <enter>"
  let some params := browser? library | throw (IO.userError "Inspect a library function")
  check ((library.m.browseRows params).map (·.detail) == ["a", "b"])
    "Follow a built-in function to its parameters"
  let closed ← play library "<esc>"
  check (sameDocument closed.m.doc shop.m.doc && closed.m.selection == shop.m.selection &&
    closed.m.undo.length == shop.m.undo.length) "Closing the browser keeps the original selection"
  let scrolled ← play shop "<c-l> <wheel-down>"
  check ((browser? scrolled).any (fun b => b.start > 0) && scrolled.scroll == shop.scroll)
    "Scroll the list without scrolling the document"
  let narrowed ← play scrolled "<c-a> sbttl"
  check ((browser? narrowed).any (fun b => b.choice == 0 && b.start == 0))
    "Starting a new search reveals the best match"

private def checkAliases (check : Bool → String → IO Unit) : IO Unit := do
  let a ← CellId.new
  let b ← CellId.new
  let hidden ← CellId.new
  let cells := ({} : Std.ExtTreeMap CellId Value).insert a (.cell b)
    |>.insert b (.cell a) |>.insert hidden (Builtin.named "Detached")
  let m : Model := {
    doc := { root := some (Value.listOf [.cell a, .cell a]), cells },
    extraLib := ⟨[(hidden, Builtin.named "Shadowed"), (a, Builtin.named "Shadowed")]⟩ }
  Walk.navigation (unseen m)
  let reachable := Graph.reachable m
  check (reachable.length == 4 && (reachable.filter (·.cell == a)).length == 3 &&
    reachable.all (fun u => m.at? u.path == some (.cell u.cell)))
    "Two aliases and the two edges in their cycle each occur exactly once"
  let catalog := Graph.catalog m false
  check ((catalog.filter (·.cell == some hidden)).map (·.name) == ["Detached"] &&
    !(catalog.any (·.name == "Shadowed")) && (Graph.definition? m hidden).isNone)
    "Inspect a disconnected definition without inventing a document path or showing a shadowed library cell"

/-- Count actual Lean calls for the three independent IoP layers. Keep
this on the editor path so reopening, edits and errors use real GID. -/
private unsafe def checkLayers (rt : Run.Runtime) (check : Bool → String → IO Unit)
    (text : Boxed.Window → String) (tree : Boxed.Window) : IO Unit := do
  let pending : Boxed.Window := {m := ({doc := tree.m.doc} : Model).taken,d := tree.d,width := tree.width,height := tree.height}
  check ((text pending).contains "Drawing…" && (text pending).contains "trunk length =" &&
    (text pending).contains "▾ Program" &&
    pending.page.pieces.map (·.fitted.extent) == tree.page.pieces.map (·.fitted.extent) &&
    pending.page.pieces.map (·.fitted.occs) == tree.page.pieces.map (·.fitted.occs))
    s!"IoP reserves the canvas and places all controls before the first reply (same width/height; extents={pending.page.pieces.map (·.fitted.extent) == tree.page.pieces.map (·.fitted.extent)}, occurrences={pending.page.pieces.map (·.fitted.occs) == tree.page.pieces.map (·.fitted.occs)}, content={(text pending).contains "Drawing…"}, controls={(text pending).contains "trunk length ="}, program={(text pending).contains "▾ Program"})"
  let cache ← IO.mkRef ({} : Outside.Projections)
  let calls ← IO.mkRef (0 : Nat)
  let run := fun q => do
    calls.modify (· + 1)
    Outside.runLayer rt q
  let render (m : Model) : IO (List LayerResult) := do
    calls.set 0
    let (now, later) := (Outside.jobs m).partition (!·.deferred)
    check (now.isEmpty && later.length == 3) "Defer only the three drawing layers"
    let (answers, _) ← Outside.project rt run cache m now later (fun _ _ => pure ())
    return answers.map fun
      | .layer _ _ r => r
      | .computed .. | .portable .. | .portableFailure .. => LayerResult.failed "Unexpected whole projection"
  let initial ← render tree.m
  check ((← calls.get) == 3 && initial.all (fun
    | .ready (_ :: _) => true
    | _ => false)) "Render all three IoP layers"
  check ((← render tree.m) == initial && (← calls.get) == 0) "Reuse all three unchanged layers"
  let some (id, value) := tree.m.doc.cells.toList.find? (fun (c, _) =>
    tree.m.doc.name? tree.m.library c == some "petals") | throw (IO.userError "No petals control")
  let replace (v : Value) : IO Model := do
    let some d := value.set [.key Kinds.value] v | throw (IO.userError "No petals value")
    let some m := tree.m.write [.define id d] | throw (IO.userError "Cannot set petals")
    return m
  let changed ← replace (Value.u64 3)
  let edited ← render changed
  check ((← calls.get) == 1 && edited.take 2 == initial.take 2 && edited[2]? != initial[2]?)
    "Changing petals reruns only the tree, preserving sky and mountains"
  cache.set {}
  check ((← render changed) == edited && (← calls.get) == 3)
    "Reused layers agree with fresh evaluation"
  let broken ← render (← replace (Value.text "oops"))
  check ((← calls.get) == 1 && broken.take 2 == initial.take 2 &&
    broken[2]?.any (fun result => result matches .failed _)) "A broken tree leaves two working layers"

  let some (.layer kind firstLayer _) := tree.m.layouts.val.head?
    | throw (IO.userError "Missing sky")
  let some defn := tree.m.doc.definition? kind | throw (IO.userError "Missing studio")
  let fill := Progred.Prelude.rect 1 2 3 4 0
  let deferred := Value.ofKind Kinds.async [(Kinds.expression, firstLayer.expression)]
  let drawing := Progred.Prelude.drawing 300 375 [deferred, fill, Value.listOf [fill]]
  let some d := defn.set [.key Kinds.projection] drawing | throw (IO.userError "Cannot set projection")
  let some mixed := pending.m.write [.define kind d] | throw (IO.userError "Cannot write projection")
  let pass ← Outside.startPass rt (← IO.mkRef []) (← IO.mkRef {}) mixed (← Std.Mutex.new 0) 0
  let some first := pass.first | throw (IO.userError "Missing synchronous projection pass")
  let some early := first.get | throw (IO.userError "No first reply")
  let .ok (some final) := pass.final.get | throw (IO.userError "No final reply")
  let some (.drawing width height layers) := Node.readProjection drawing
    | throw (IO.userError "Malformed mixed drawing")
  let some rect := Graphic.read fill | throw (IO.userError "Missing rectangle")
  let some (LayerResult.ready sky) := initial.head? | throw (IO.userError "Missing sky shapes")
  check (early.layouts.length == 1 &&
    Boxed.layerResult early.layouts (.request firstLayer) == none &&
    Boxed.layerResult early.layouts (.request ⟨Value.listOf [fill], false⟩) == some (.ready [rect]) &&
    Boxed.drawingLayers final.layouts width height layers == sky ++ [rect, rect])
    "The synchronous layer arrives first, then all layers paint in document order"

private def checkDiagnostics (check : Bool → String → IO Unit)
    (play : Boxed.Window → String → IO Boxed.Window) (blank : Boxed.Window) : IO Unit := do
  let spans (w : Boxed.Window) := w.presented.placed.flatMap fun (base, piece) =>
    piece.fitted.placed.leaves.flatMap fun (origin, _, shapes) =>
      shapes.filterMap fun
        | .text start _ _ color s =>
          if color == w.look.color .error then some (base + origin + start, s) else none
        | _ => none
  let content (w : Boxed.Window) := String.join ((spans w).map Prod.snd)
  let rows (w : Boxed.Window) := ((spans w).map fun (p, _) => p.y.count).eraseDups.length
  let bad ← play blank "<tab> <enter> = <tab> not <tab> \"no <enter>"
  let [(expression, .failed message (some _))] := bad.m.results
    | throw (IO.userError "Expected an error at the text argument")
  let narrow ← play bad "%360,420"
  let split ← play bad "%720,420 <c-\\>"
  let dense := bad.step (.density ⟨2, 1⟩)
  let wide ← play narrow s!"%{bad.width.count},{bad.height.count}"
  check (message.contains "has type String" && message.contains "type Bool" &&
    [bad, narrow, split, dense, wide].all (fun w =>
      content w == message && w.page.width ≤ w.setting.room && wrong w == []) &&
    rows bad < rows narrow && rows bad < rows dense && rows split == rows narrow && spans wide == spans bad)
    "A type mismatch reflows to the pane at each density and restores its layout when widened"
  check (Breaks.linePieces "  a\u00a0b e\u0301   x" == ["  a\u00a0b ", "e\u0301   ", "x"] &&
    Breaks.linePieces "日本" == ["日", "本"] && Breaks.linePieces "" == [""])
    "Unicode line breaks keep indentation, nonbreaking spaces, combining marks and blank rows"
  let messagePoint (w : Boxed.Window) := (spans w).getLast?.map fun (p, _) =>
    w.origin + p + (⟨w.d.px 4, 0⟩ : Point)
  let twice ← play bad "<c-u> <c-u> <enter> = <tab> not <tab> \"no <enter>"
  for window in [narrow, twice] do
    let some argument := window.m.selection | throw (IO.userError "Missing text argument")
    let free ← play window "<esc>"
    let some p := messagePoint free | throw (IO.userError "Missing diagnostic text")
    let over ← play free s!"~{p.x.count},{p.y.count}"
    let some (.occurrence target _ _) := over.hovered over.laid
      | throw (IO.userError "Missing diagnostic hover")
    let clicked ← play over s!"@{p.x.count},{p.y.count}"
    check (target.failed && target.path == argument.path &&
      clicked.m.selection.map (·.path) == some argument.path && clicked.m.drag.isNone &&
      sameDocument clicked.m.doc free.m.doc && clicked.m.undo.length == free.m.undo.length)
      "Each diagnostic previews and selects the argument of its own call"
  let unmapped := unseen {doc := bad.m.doc, results := [(expression, .failed message)], stale := false}
  let some p := messagePoint unmapped | throw (IO.userError "Missing unmapped error")
  let over ← play unmapped s!"~{p.x.count},{p.y.count}"
  check ((over.hovered over.laid).isNone &&
    (← play over s!"@{p.x.count},{p.y.count}").m.selection.isNone)
    "An error with no source never guesses one from the text"
  let fixed ← play narrow "<c-z> false <enter>"
  check ((spans fixed).isEmpty && fixed.m.results.any (fun r => r.2 matches .value "true" "Bool"))
    "Correcting the argument removes the diagnostic"
  let kind ← CellId.new
  let long := "".pushn 'x' 160
  let problem := "Projection failed\n  " ++ long ++ "\n\nremaining detail"
  let broken := ((Builtin.kind "Broken" []).set [.key Kinds.projection] (.text "invalid")).getD (.record .nil)
  let projected := unseen {
    doc := {root := some (.ofKind kind []), cells := ({} : Std.ExtTreeMap CellId Value).insert kind broken},
    projectionErrors := ⟨[(kind, problem)]⟩ }
  let margin := Boxed.sideMarginAt projected.d (projected.page.width + projected.d.px 112)
  let exactWidth := margin + projected.page.width + margin
  let atLimit := projected.sized projected.d exactWidth projected.height
  let below := atLimit.sized projected.d (.ofDevice (exactWidth.count - 1)) projected.height
  check (content projected == "! Projection failed  " ++ long ++ "remaining detail" &&
    rows projected == 4 && projected.page.width > projected.setting.room &&
    (spans projected).any (fun (_, s) => s == "  " ++ long) &&
    (atLimit.withinWidth exactWidth).count == 0 && (below.withinWidth exactWidth).count == 1 &&
    wrong atLimit == [] && wrong below == [])
    "A failed projection preserves blank lines and scrolls for an indivisible indented token"

private def checkSubscripts (check : Bool → String → IO Unit) : IO Unit := do
  let base := unseen {doc := {root := some (.f64 1.25)}}
  for density in [480, 720, 960] do
    let w := base.step (.density ⟨density, 480⟩)
    let [(offset, piece)] := w.presented.placed | throw (IO.userError "Missing decimal")
    let some (digits, field) := Boxed.Page.textIn piece [] | throw (IO.userError "Missing digit field")
    let some (at_, room, [.text start .sans size face "f64"]) :=
        piece.fitted.placed.leaves.find? fun (_, _, shapes) => shapes.any fun
          | .text _ _ _ _ "f64" => true
          | _ => false
      | throw (IO.userError "Missing f64 tag")
    let tag := at_ + start
    check (size == w.look.size.part 70 100 && face == w.look.color .dim &&
      tag.y == digits.y + w.look.size.part 23 100 &&
      tag.x == digits.x + field.width + w.d.px 2 &&
      room.width == Font.sans.advance size "f64" &&
      room.descent == Font.sans.descent size + w.look.size.part 23 100)
      "The tag sits below the digits with room for the smaller font"
    let point := w.origin + offset + tag + (⟨room.width.half, 0⟩ : Point)
    let press (mods : UInt32) := w.step (.press point.x.count.toFloat point.y.count.toFloat 0 true 1 mods)
    check ((press 0).m.selection.any (fun sel => sel.path == [] && sel.editing.isSome) &&
      (press App.Mods.control).m.scrub.any (·.isFloat)) "The tag selects and scrubs the number"

private def sectionArrow (w : Boxed.Window) (title : String) : IO Point := do
  for (base, piece) in w.presented.placed do
    for (mark, origin, room) in piece.fitted.placed.rooms do
      if let .target .disclosure := mark then
        let point := origin + (⟨room.width.half, 0⟩ : Point)
        if let some hit := Boxed.hitAt piece point then
          if w.m.at? (hit.target.path ++ [.key Kinds.name]) == some (.text title) then
            return w.origin + base + point
  throw (IO.userError s!"Missing arrow for {title}")


private def checkScrubMotion (check : Bool → String → IO Unit) (text : Boxed.Window → String)
    (play : Boxed.Window → String → IO Boxed.Window) (blank : Boxed.Window) : IO Unit := do
  let drag (start : Float) (points : List App.Motion) (d : Density := ⟨1, 1⟩) :=
    Float.ofBits ((Scrub.beginAt [] 0 0 d start.toBits true).travel points).bits
  check (drag 100 [⟨2, 2⟩] == 100 && drag 100 [⟨1, 1⟩, ⟨3, 0⟩] == 101 &&
      drag 100 [⟨4, 0⟩] == 101 && drag 0.5 [⟨4, 0⟩] == 0.51 && drag 0 [⟨4, 0⟩] == 0.1)
    "Start after three logical pixels and use the second significant digit up to one"
  check (drag 100 [⟨4, 24⟩] == 100.1 && drag 100 [⟨4, 24⟩, ⟨20, -24⟩] == 120 &&
      drag 100 [⟨4, 60⟩] == 100.01 && drag 100 [⟨4, 114⟩] == 100.001)
    "Integrate horizontal motion at the current precision, one decade at 24, two at 60, three at 114"
  check (drag 100 [⟨16, 0⟩, ⟨16, -24⟩, ⟨16.1, -24⟩] == 104 &&
      drag 100 [⟨-16, 0⟩, ⟨-16, -24⟩, ⟨-16.1, -24⟩] == 96)
    "Coarser rounding cannot reverse the drag"
  check (drag 100 [⟨6, 36⟩] ⟨3, 2⟩ == 100.1 && drag 100 [⟨8, 48⟩] ⟨2, 1⟩ == 100.1)
    "Scrub in logical pixels at fractional and double density"
  let integer (n : UInt64) (x y : Float) :=
    ((Scrub.beginAt [] 0 0 ⟨1, 1⟩ n false).travel [⟨x, y⟩]).bits
  let top := (UInt64.size - 1).toUInt64
  check (integer 42 4 100 == 43 && integer 0 (-100) 0 == 0 &&
    integer top 100 0 == top && integer top (-4) 0 == top - 1)
    "Retain integer precision and saturate at both unsigned limits"
  let tiny ← play blank "<enter> <enter> = <tab> 0.0000001 <enter>"
  check ((text tiny).contains "0.0000001 ↦ 0.0000001 : Float" &&
    (text (← play tiny "<c-a> 1.23456789 <enter>")).contains "1.23456789 ↦ 1.23456789 : Float")
    "Keep the significant digits in the editable value and its result"
  let savedTiny ← play tiny "<c-s> <enter>"
  let p ← firstTextPoint savedTiny (.f64 0.0000001)
  let x := p.x.count
  let y := p.y.count
  let vertical ← play savedTiny s!"@ch:{x},{y} ~{x},{y+16} ^"
  check (!vertical.m.dirty && sameDocument vertical.m.doc savedTiny.m.doc &&
    vertical.m.undo.length == savedTiny.m.undo.length)
    "Moving straight down to adjust sensitivity leaves the saved number alone"
  let returned ← play savedTiny s!"@ch:{x},{y} ~{x+16},{y} ~{x},{y+16} ^"
  check (!sameDocument returned.m.doc savedTiny.m.doc && returned.m.undo.length == savedTiny.m.undo.length + 1 &&
    sameDocument (← play returned "<c-z>").m.doc savedTiny.m.doc)
    "Returning at a finer scale keeps the accumulated change and Undo restores every digit"
  let large ← play blank "<enter> <enter> = <tab> 9007199254740993 <enter>"
  let p ← firstTextPoint large (.u64 9007199254740993)
  let adjusted ← play large s!"@ch:{p.x.count},{p.y.count} ~{p.x.count+4},{p.y.count} ^"
  check ((text adjusted).contains "9007199254740994 ↦ 9007199254740994 : Nat" &&
    sameDocument (← play adjusted "<c-z>").m.doc large.m.doc)
    "Scrub an integer beyond Float precision by one and undo"

private unsafe def checkScrubbing (give : Outside.Effects)
    (check : Bool → String → IO Unit) (text : Boxed.Window → String)
    (play : Boxed.Window → String → IO Boxed.Window) (tree : Boxed.Window) : IO Unit := do
  -- The y divisor in the sky function. One frame's worth of motion
  -- should do one layout and leave the last point before release in effect.
  let divisor ← firstTextPoint tree (.f64 98)
  let x := divisor.x.count.toFloat
  let y := divisor.y.count.toFloat
  let pressed := tree.step (.press x y 0 true 1 App.Mods.control)
  let some scrub := pressed.m.scrub | throw (IO.userError "Start scrubbing the sky's y divisor")
  let atPoint (dx dy : Float) : App.Motion := ⟨x + dx, y + dy⟩
  let path := [atPoint 40 0, atPoint 40 24, atPoint 0 24]
  let turn := pressed.moves (path.take 2)
  let together := pressed.moves path
  let separately := path.foldl (fun w p => w.step p.event) pressed
  let released := together.step (.press x (y + 24) 0 false)
  check ((text turn).contains "108.0" && turn.m.at? scrub.path == some (.f64 108) &&
    sameDocument turn.m.doc (pressed.moves [atPoint 40 0]).m.doc &&
    (text together).contains "107.0" && (text released).contains "107.0" &&
    together.m.at? scrub.path == some (.f64 107) && released.m.at? scrub.path == some (.f64 107) &&
    together.m.scrub == separately.m.scrub && sameDocument together.m.doc separately.m.doc &&
    together.m.undo.length == 1 && separately.m.undo.length == 1 && wrong together == [] &&
    run sceneEdits together.frame tree.scene == together.scene &&
    sameDocument (← play released "<c-z>").m.doc tree.m.doc)
    "The sky divisor follows the same bent path in one frame or three, with one undo"
  let loop := pressed.moves [atPoint 4 0, atPoint 0 0]
  check (sameDocument loop.m.doc tree.m.doc && loop.m.undo.length == 1 && loop.m.dirty)
    "A complete out-and-back drag in one batch still counts as one edit"
  let burst := (List.range 40).map fun i => App.Event.move (x + 1 + i.toFloat) y
  let release := App.Event.press (x + 40) y 0 false
  let interrupted ← Outside.batch give pressed (App.batches [.focus false, .focus true, .move (x + 40) y])
  check (interrupted.m.scrub.isNone && !interrupted.m.dirty && sameDocument interrupted.m.doc tree.m.doc)
    "Returning without a button-up cannot change the sky"
  let ended ← Outside.batch give pressed
    (App.batches (burst ++ [.focus false, .focus true, .move (x + 71) y, release]))
  check (ended.m.scrub.isNone && !ended.m.typingRun && ended.m.undo.length == 1 &&
    sameDocument ended.m.doc (pressed.step (.move (x + 40) y)).m.doc &&
    sameDocument (← play ended "<c-z>").m.doc tree.m.doc)
    "Focus loss commits only earlier samples, with one undo"
  check ((pressed.step .leave).m.scrub.isSome) "Leaving the client area retains capture"
  let single := (pressed.step (.move (x + 40) y)).step release
  let inputs := App.batches (burst ++ [release, .move (x + 61) (y + 5)])
  let [.moves positions, .single (.press _ _ 0 false ..), .moves [_]] := inputs |
    throw (IO.userError "Release must split motion batches")
  check (positions.length == 40 && positions.map (·.x) == (List.range 40).map (fun i => x + 1 + i.toFloat))
    "Keep every position in order up to the release"
  let batch ← Outside.batch give pressed inputs
  check (batch.m.scrub.isNone && batch.m.undo.length == 1 && batch.m.dirty &&
    sameDocument batch.m.doc single.m.doc && batch.pending.length == single.pending.length &&
    (text batch).contains "108.0" && batch.m.at? scrub.path == some (.f64 108) && wrong batch == [] &&
    run sceneEdits batch.frame tree.scene == batch.scene)
    "Integrate forty positions with one layout, release and undo step"
  let updated := (← Outside.given give batch).1
  check (updated.m.layouts.val != tree.m.layouts.val && wrong updated == [] &&
    run sceneEdits updated.frame tree.scene == updated.scene &&
    sameDocument (← play updated.sent "<c-z>").m.doc tree.m.doc)
    "Refresh the sky and undo the entire burst"
  -- A worker finishing between two samples can publish the previous
  -- picture without losing the new number. Use a controlled reply to
  -- exercise the order independently of worker and paint timings.
  let async ← Outside.AsyncEval.new
  let mock (untilMs : Nat) (final : Task (Except IO.Error (Option Protocol.EvalOutput))) :
      IO Outside.Running := do
    let generation ← async.generation.atomically get
    return ⟨← Std.Mutex.new untilMs, none, final, generation, ← Std.Mutex.new none, ← Std.Mutex.new false, 0⟩
  let prior := pressed.step (.move (x + 40) y)
  let waiting := (prior.edited [.rest { prior.m with stale := false }]).sent
  let reply : Protocol.EvalOutput :=
    ⟨updated.m.results, updated.m.layouts.val, updated.m.projectionErrors.val⟩
  async.task.set (some (← mock 0 (Task.pure (.ok (some reply)))))
  let (next, collected) ← async.sample { give with respond := fun _ => pure [] } (fun _ => throw (IO.userError "unexpected wait"))
    waiting [.move (x + 26) y, .move (x + 20) y]
  check (collected && next.m.layouts.val == updated.m.layouts.val && next.m.stale &&
    sameDocument next.m.doc (waiting.step (.move (x + 20) y)).m.doc &&
    next.m.undo.length == 1 && wrong next == [] && run sceneEdits next.frame waiting.scene == next.scene)
    "Show the last completed picture while the next sample is pending"
  let failed := {reply with projErrs := [(Kinds.name, "projection failed")]}
  async.queued.set (some updated.m)
  async.task.set (some (← mock 0 (Task.pure (.ok (some failed)))))
  let (ignored, changed) ← async.poll waiting.m
  check (!changed && ignored.projectionErrors.val == waiting.m.projectionErrors.val &&
    ignored.layouts.val == waiting.m.layouts.val) "A superseded worker cannot publish an error or layout"
  async.queued.set none
  async.task.set (some (← mock 0 (Task.pure (.ok (some failed)))))
  let (broken, changed) ← async.poll ignored
  check (changed && broken.projectionErrors.val == failed.projErrs) "Show the current projection error"
  async.task.set (some (← mock 0 (Task.pure (.ok (some reply)))))
  let (recovered, changed) ← async.poll broken
  check (changed && recovered.projectionErrors.val == reply.projErrs &&
    recovered.layouts.val == reply.layouts && sameDocument recovered.doc waiting.m.doc)
    "A successful retry clears errors without altering the document"
  let pending ← IO.Promise.new
  async.task.set (some (← mock ((← IO.monoMsNow) + 10000) pending.result!))
  let (released, collected) ← async.sample give (fun _ => pure [release]) pressed burst
  pending.resolve (.ok (some reply))
  check (!collected && released.m.scrub.isNone && sameDocument released.m.doc single.m.doc)
    "Release interrupts a pending picture and commits the last motion"

private def checkReferencePreviews (check : Bool → String → IO Unit)
    (play : Boxed.Window → String → IO Boxed.Window) (uses : Boxed.Window) : IO Unit := do
  let some browser := browser? uses | throw (IO.userError "Missing owner references")
  let results := (uses.m.browseRows browser).filterMap fun row =>
    match row.target with
    | .showUse u => some u
    | _ => none
  let [first, second, last] := results | throw (IO.userError "Expected two tasks and a milestone")
  check (results.all (fun u => (u.preview uses.m).hit == "Ravi") &&
    (first.preview uses.m).before.contains "Align telescope" &&
    (second.preview uses.m).before.contains "19 May" &&
    (last.preview uses.m).before.contains "Test dome controls")
    "Use the record surrounding each individual reference"
  let filtered ← play uses "dome"
  let some query := browser? filtered | throw (IO.userError "Missing reference filter")
  let chosen ← play filtered "<enter>"
  check ((filtered.m.browseRows query).length == 1 && chosen.m.selection.map (·.path) == some last.path &&
    (← play chosen "<c-[>").m.selection == uses.m.selection && sameDocument chosen.m.doc uses.m.doc)
    "Filtering on a sibling value and going Back preserves the original selection"
  let clicked ← do
    let some (at_, room) := uses.laid.roomOf (.prompt (Model.browserRow + 1))
      | throw (IO.userError "Missing milestone result")
    play uses s!"@{(at_.x + room.width.half).count},{(at_.y + room.descent - uses.d.px 4).count}"
  check (clicked.m.selection.map (·.path) == some second.path)
    "The path below a preview opens the same use"
  for size in ["%180,120", "%360,240 %960", "%250,190 %720", "%480,280", "%980,540"] do
    let moved ← play uses s!"{size} <down> <down>"
    let some (at_, room) := moved.laid.roomOf (.prompt (Model.browserRow + 2))
      | throw (IO.userError s!"Missing active row at {size}")
    check ((at_.y - room.ascent).count ≥ moved.bar.count &&
      (at_.y + room.descent).count ≤ moved.height.count &&
      (at_.x + room.width).count ≤ moved.width.count &&
      (← play moved "<enter>").m.selection.map (·.path) == some last.path)
      s!"Keep the right reference visible and reachable at {size}"
  let wheel ← play uses "%360,210 <wheel-down>"
  check ((wheel.laid.roomOf (.prompt (Model.browserRow + 2))).isSome &&
    (← play wheel "<enter>").m.selection.map (·.path) == some last.path)
    "Wheel and keyboard agree on how many previews fit"

private def checkProjectedUses (check : Bool → String → IO Unit) : IO Unit := do
  let .ok source ← GidText.parse (Progred.Embedded.projections)
    | throw (IO.userError "Cannot read the custom projections")
  let find (name : String) := do
    let some (id, _) := source.cells.toList.find? fun (id, _) => source.name? [] id == some name
      | throw (IO.userError s!"Missing {name}")
    pure id
  let fraction ← find "fraction"
  let over ← find "over"
  let under ← find "under"
  let a ← CellId.new
  let b ← CellId.new
  let cells := (source.cells.insert a (Builtin.named "x")).insert b (Builtin.named "x")
  let value := Value.ofKind fraction [(over, .cell a), (under, .cell b)]
  let m : Model := { doc := { root := some value, cells } }
  let result (id : CellId) := do
    let some u := (Graph.reachable m).find? (·.cell == id)
      | throw (IO.userError "Missing fraction reference")
    pure (u.preview m)
  let top ← result a
  let bottom ← result b
  let key ← result over
  check (top.text == "x / x" && bottom.text == top.text && top.before == "" &&
    bottom.before == "x / " && top.hit == "x" && bottom.hit == "x" && key.hit == "over")
    "Project a fraction with identical names by field identity, including its implicit key"

private unsafe def checkTracker (give : Outside.Effects) (check : Bool → String → IO Unit)
    (text : Boxed.Window → String) (play : Boxed.Window → String → IO Boxed.Window) : IO Unit := do
  let .ok tracker ← GidText.parse (Progred.Embedded.observatory)
    | throw (IO.userError "Observatory tracker did not parse")
  let board := (← Outside.given give (unseen {doc := tracker})).1
  Walk.presets board
  let partialName ← play board "<tab> Tas"
  let fullName ← play partialName "k"
  let some slot := fullName.m.selection | throw (IO.userError "Missing tracker insertion point")
  let some (task, _) := board.m.kindsOffered.find? (·.2 == "Task")
    | throw (IO.userError "Missing Task definition")
  check (fullName.m.offers.map (fun o => (o.label, o.detail)) ==
    [("new Task", "record"), ("Task", "definition"), ("new cell “Task”", ""), ("\"Task\"", "text")])
    "Distinguish making a record, referring to its definition, naming a cell and inserting text"
  for query in [partialName, fullName] do
    let record ← play query "<enter>"
    check (record.m.at? slot.path == some (Value.ofKind task []) &&
      sameDocument (← play record "<c-z>").m.doc tracker)
      "Both Tas and Task make a Task record in one edit"
  let reference ← play fullName "<down> <enter>"
  let named ← play fullName "<down> <down> <enter>"
  let literal ← play fullName "<down> <down> <down> <enter>"
  let some (.cell id) := named.m.at? slot.path | throw (IO.userError "Missing named cell")
  check (reference.m.at? slot.path == some (.cell task) && tracker.definition? id == none &&
    named.m.doc.definition? id == some (Builtin.named "Task") &&
    literal.m.at? slot.path == some (Value.text "Task"))
    "The other Task choices insert the existing definition, a fresh name or literal text"
  let title ← firstTextPoint board (.text "Align telescope")
  let uses ← play board s!"@{title.x.count},{title.y.count} <end> <right> <c-s-g>"
  checkReferencePreviews check play uses
  checkProjectedUses check
  let renamed ← play uses "<esc> <c-g> <right> <c-a> Robin <enter> <c-[>"
  check (((text renamed).splitOn "Robin").length == 4 && !(text renamed).contains "Ravi" &&
    sameDocument (← play renamed "<c-z>").m.doc tracker)
    "Renaming the person updates all three references and undoes in one step"

/-- Author an ordinary library, import it by its path in a new notebook,
then change the projection and reopen the unchanged instances. -/
private def checkAuthoring (check : Bool → String → IO Unit) (text : Boxed.Window → String)
    (play : Boxed.Window → String → IO Boxed.Window) (blank : Boxed.Window) : IO Unit := do
  let defs ← play blank "<tab> library <enter> Planning <tab>"
  check (defs.m.offers.head?.any (·.action == .construct Kinds.def_) &&
    defs.m.at? [.key Kinds.functions] == some (.list .nil)) "Start at the first definition in a library"
  let fields ← play defs "def <enter> Task <tab>"
  let name ← play fields "title"
  check (name.m.offers.head?.any (·.action == .namedCell)) "Declare a field by typing its name"
  let projection ← play name "<tab> owner <tab> <tab>"
  check (projection.m.offers.head?.any (·.action == .call Builtin.Layout.row) &&
    projection.m.offers.any (fun o => o.text == "rule" && o.detail == "value"))
    "Offer layout constructors and distinguish a rule from a type"
  let part ← play projection "row <enter> part <enter>"
  let some (task, _) := part.m.kindsOffered.find? (·.2 == "Task")
    | throw (IO.userError "Task was not declared")
  let declared := part.m.fieldsOf task
  check (declared.length == 2 && (part.m.offers.take 2).map (·.text) == ["title", "owner"] &&
    (part.m.offers.take 2).filterMap (·.reference) == declared && part.m.pickerHints.isNone)
    "A nested part offers this definition's actual fields in order, with no String hint"
  let functions ← play part ("title <enter> <c-u> <enter> faint <enter> \"→ <enter> " ++
    "<c-u> <enter> part <enter> owner <enter> <tab> <tab> <tab> <tab>")
  check (functions.m.offers.head?.any (·.action == .construct Kinds.lambda))
    "Start the functions list with a lambda"
  let library ← play functions ("lambda <enter> double <enter> <tab> n <enter> : Nat <enter> " ++
    ": Nat <enter> <tab> mul <enter> n <tab> 2 <enter>")
  let book ← play library "<c-s> <c-a> tasks.gid <enter> <c-n> <enter> <enter> <esc> <c-a>"
  let label ← play book "<c-enter> libraries"
  check (label.m.selection.any (·.stage == .label) && sameDocument book.m.doc (← play label "<esc>").m.doc)
    "Start or cancel the very first extra notebook field"
  let imported ← play label "<enter> [ \"tasks.gid <enter>"
  check (imported.m.doc.libraryPaths == ["tasks.gid"] && (← play imported "<c-z>").m.doc.libraryPaths.isEmpty)
    "Use the actual import key and undo its path"
  let loaded ← play imported "<c-s> <c-a> work.gid <enter> <c-n> <c-o> work.gid <enter>"
  let one ← play loaded "<tab> Task <enter> \"Design <tab> \"Ravi <enter> <c-u>"
  let both ← play one ("<enter> Task <enter> \"Implement <tab> \"Jo <enter> <c-u> " ++
    "<enter> = <enter> double <enter> 11 <enter>")
  check ((text both).contains "\"Design\"→\"Ravi\"" && (text both).contains "\"Implement\"→\"Jo\"" &&
    (text both).contains "↦ 22 : Nat") "Reuse a projection and a Lean function from a separate file"
  let reopened ← play both "<c-s> <c-n> <c-o> work.gid <enter>"
  let title ← firstTextPoint reopened (.text "Design")
  let edited ← play reopened s!"@{title.x.count},{title.y.count} <c-a> Plan"
  check ((text edited).contains "\"Plan\"→\"Ravi\"" && sameDocument (← play edited "<c-z>").m.doc both.m.doc)
    "The projected part edits its original field and undoes cleanly after reopening"
  let source ← play reopened "<c-o> tasks.gid <enter>"
  check (sameDocument source.m.doc library.m.doc) "Save and reopen the library, including field identities"
  let arrow ← firstTextPoint source (.text "→")
  let changed ← play source s!"@{arrow.x.count},{arrow.y.count} <c-a> ⇒ <enter> <c-s> <c-o> work.gid <enter>"
  check (sameDocument both.m.doc changed.m.doc && (text changed).contains "\"Design\"⇒\"Ravi\"" &&
    (text changed).contains "\"Implement\"⇒\"Jo\"") "Reopening picks up a new layout without editing the instances"

/-- Work from an empty native editor, with no pre-authored schema, through
a field survey notebook. The kind, its projection and all instances are
made by ordinary actual inputs. Optional scene packets are the exact
native laid-out scene, not a reconstruction of the domain. -/
private def checkKindAuthoring (check : Bool → String → IO Unit) (text : Boxed.Window → String)
    (play : Boxed.Window → String → IO Boxed.Window) (blank : Boxed.Window)
    (out : Option System.FilePath := none) : IO Unit := do
  let snap (name : String) (w : Boxed.Window) : IO Unit := do
    if let some dir := out then
      IO.FS.createDirAll dir
      IO.FS.writeFile (dir / (name ++ "-scene.json")) (WebWire.resetPacket w.scene Editor.paper).compress
  let click (w : Boxed.Window) (target : Boxed.Target) : IO Boxed.Window := do
    let some (p, room) := w.laid.roomOf target | throw (IO.userError s!"Missing actual target")
    let point : Point := ⟨p.x + room.width.half, p.y⟩
    check (w.laid.targetAt point == some target) "Authoring pointer didn't hit intended target"
    play w (tap point)
  let menu (w : Boxed.Window) (command : Command) : IO Boxed.Window := do
    let some index := Menu.all.findIdx? (·.commands.contains command)
      | throw (IO.userError "Missing command menu")
    let some row := Menu.all[index]?.bind (fun m => m.commands.findIdx? (· == command))
      | throw (IO.userError "Missing command row")
    click (← click w (.menu index)) (.menu (Menu.entryTag + row))
  let raw ← play blank (r#"%1100,760 <tab> <enter> "Trail <space> survey <enter> <enter> { "# ++
    r#"stop <enter> "Creek <space> crossing <enter> <enter> minutes <enter> 30 <enter> "# ++
    r#"<enter> gear <enter> [ "Tripod <enter> <enter> "Tape <enter> <c-u> <c-u>"#)
  let some (path, place, expected) := raw.m.kindDraft?
    | throw (IO.userError "The raw record must be ready to introduce a kind")
  let some fields := KindAuthoring.fields? expected
    | throw (IO.userError "Wrong starting record")
  let keys := KindAuthoring.labels (raw.m.doc.lookup? raw.m.library) fields
  let [gear, minutes, stop] := keys | throw (IO.userError "Three original field IDs expected")
  check ((keys.map (raw.m.doc.shown raw.m.library)) == ["gear","minutes","stop"] &&
    (match expected.field? gear with
      | some (.list items) => items.toList.map Prod.snd == [.text "Tripod", .text "Tape"]
      | _ => false) &&
    raw.m.can .defineKind && !raw.m.can .editKind) "Starting structure is untyped data with independently named cells"
  snap "01-ad-hoc" raw
  let draft ← menu raw .defineKind
  check (draft.m.prompt matches some (.browse {view := .defineKind _ _ _, ..})) "Actual Edit menu opens kind draft"
  let invalid ← play draft "<enter>"
  check (sameDocument invalid.m.doc raw.m.doc && invalid.m.undo.length == raw.m.undo.length &&
    (invalid.m.prompt matches some (.browse {problem := some _, ..}))) "Blank name is refused without a write"
  let canceled ← play invalid "Stop <esc>"
  check (sameDocument canceled.m.doc raw.m.doc && canceled.m.undo.length == raw.m.undo.length &&
    canceled.m.prompt.isNone) "Cancellation doesn't create a definition"
  let typed ← play draft "Stop"
  snap "02-create-kind" typed
  let created ← click typed (.prompt Prompt.acceptTag)
  let some kind := (created.m.at? path).bind Value.kind? | throw (IO.userError "Missing created kind")
  let some changed := raw.m.doc.set path (KindAuthoring.firstInstance fields kind)
    | throw (IO.userError "Fixture shouldn't refuse write")
  let definition := KindAuthoring.definition (raw.m.doc.lookup? raw.m.library) "Stop" fields
  let target := {changed with cells := changed.cells.insert kind definition}
  check (created.m.prompt.isNone && created.m.undo.length == raw.m.undo.length + 1 &&
    sameDocument created.m.doc target && created.m.fieldsOf kind == keys &&
    created.m.can .editKind && !created.m.can .defineKind) "Exactly one kind, plus an isa on the selected record, in one undo step"
  let takenBack ← play created "<c-z>"
  check (sameDocument takenBack.m.doc raw.m.doc &&
    takenBack.m.can .defineKind && takenBack.m.doc.definition? kind == none) "Undo recovers original untyped record and removes the new kind"
  let madeAgain ← play takenBack "<c-s-z>"
  check (sameDocument madeAgain.m.doc created.m.doc && madeAgain.m.fieldsOf kind == keys) "Redo keeps exact kind ID and field IDs"
  snap "03-first-instance" madeAgain

  -- Other records using these same labels do not acquire a kind by magic.
  let duplicate ← play raw "<c-c> <enter> <c-v>"
  let some peer := duplicate.m.selection.map (·.path) | throw (IO.userError "Copied record not selected")
  check (peer != path && duplicate.m.at? peer == some expected) "Duplicate retains actual source labels"
  let p ← firstTextPoint duplicate (.text "Creek crossing")
  let onFirst ← play duplicate (tap p ++ " <c-u> <c-s-d> Stop <enter>")
  check (onFirst.m.at? peer == some expected && ((onFirst.m.at? path).bind Value.kind?).isSome)
    "No matching shape is silently retyped by kind authoring"

  -- Shared cell references must keep their identity, including a folded
  -- occurrence where the followed definition itself has no drawn mark.
  let shared ← play blank (r#"<tab> <enter> ( <c-enter> { stop <enter> "Creek <enter> "# ++
    "<enter> name <enter> Site <enter> <c-u> <c-u> <c-c> <enter> <c-v>")
  let folded ← play shared "<space>"
  let some refPath := folded.m.selection.map (·.path) | throw (IO.userError "Shared cell missing")
  let some (.cell sharedId) := folded.m.at? refPath | throw (IO.userError "Not an actual shared reference")
  let some beforeShared := folded.m.doc.definition? sharedId | throw (IO.userError "Shared data missing")
  let some (sharedPath, sharedPlace, sharedExpected) := folded.m.kindDraft?
    | throw (IO.userError "No shared kind draft")
  let other ← CellId.new
  let fresh ← CellId.new
  let some changedReference := folded.m.doc.set refPath (.cell other)
    | throw (IO.userError "Fixture couldn't retarget reference")
  let changedReference := {changedReference with cells := changedReference.cells.insert other sharedExpected}
  let retargeted : Model := {doc := changedReference, ids := [fresh]}
  let request : Browser := {view := .defineKind sharedPath sharedPlace sharedExpected, query := .of "Place"}
  let stale := retargeted.defineKind request sharedPath sharedPlace sharedExpected
  check (retargeted.at? sharedPath == some sharedExpected &&
    retargeted.doc.location? sharedPath != some sharedPlace &&
    sameDocument stale.doc retargeted.doc && stale.undo.isEmpty &&
    (stale.prompt matches some (.browse {problem := some _, ..})))
    "Same-valued retargeting is stale by storage identity, not merely by value"
  let wasShared ← play folded "<c-s-d> Place <enter>"
  let some sharedKind := (wasShared.m.doc.definition? sharedId).bind Value.kind?
    | throw (IO.userError "Shared definition was not kinded")
  let some sharedFields := KindAuthoring.fields? beforeShared
    | throw (IO.userError "Shared fixture wasn't an untyped record")
  check (wasShared.m.doc.root == folded.m.doc.root &&
    wasShared.m.doc.definition? sharedId == some (KindAuthoring.firstInstance sharedFields sharedKind) &&
    wasShared.m.selection.map (·.path) == some refPath && wasShared.m.undo.length == folded.m.undo.length + 1)
    "Both references still name their original shared cell; keep the folded selection drawn"
  let sharedFocus ← play wasShared "<c-s-p>"
  check (sharedFocus.m.focus.any (·.place == ⟨.cell sharedKind, []⟩) &&
    sameDocument sharedFocus.m.doc wasShared.m.doc) "A folded reference reaches the actual newly authored kind"
  let sharedUndo ← play sharedFocus "<c-[> <c-z>"
  check (sameDocument sharedUndo.m.doc folded.m.doc) "Undo restores the one original shared definition exactly"

  -- The same command works on a generic Raw structure, entirely independent
  -- of the normal projection; stale/collision/imported targets remain inert.
  let bare ← play raw "<c-3>"
  check (bare.m.can .defineKind) "Raw structure is eligible for ordinary kind extraction"
  let rawKind ← play bare "<c-s-d> Stop <enter>"
  check (rawKind.m.preset == .raw && ((rawKind.m.at? path).bind Value.kind?).isSome)
    "Kind creation is not a modal programming workflow"
  let request : Browser := {view := .defineKind path place expected, query := .of "Stop"}
  let stale := madeAgain.m.defineKind request path place expected
  let collided := ({raw.m with ids := [gear]} : Model).defineKind request path place expected
  let imported : Model := {doc := {root := some (.cell gear)}, extraLib := ⟨[(gear,expected)]⟩, selection := some {path := []}, ids := [kind]}
  let refused := imported.defineKind request [.follow] ⟨.cell gear, []⟩ expected
  check (sameDocument stale.doc madeAgain.m.doc && stale.undo.length == madeAgain.m.undo.length &&
    sameDocument collided.doc raw.m.doc && collided.undo.length == raw.m.undo.length &&
    !imported.can .defineKind && sameDocument refused.doc imported.doc && refused.undo.isEmpty &&
    (KindAuthoring.fields? (Value.ofKind Kinds.text [])).isNone &&
    (KindAuthoring.fields? (.record (.cons Kinds.isa trivial (.blob []) .nil))).isNone)
    "Stale, colliding, imported and already typed records cannot be modified by this action"

  -- Edit the actual graph-owned definition via its hidden isa reference.
  let focused ← menu madeAgain .editKind
  check (focused.m.focus.any (·.place == ⟨.cell kind, []⟩) &&
    sameDocument focused.m.doc madeAgain.m.doc && focused.m.undo.length == madeAgain.m.undo.length)
    "Navigate directly to the original kind definition, without a graph write"
  let projected ← play focused ("<tab> <tab> <tab> <tab> <tab> column <enter> row <enter> part <enter> stop <enter> " ++
    r#"<c-u> <enter> faint <enter> " <space> · <space> <enter> "# ++
    r#"<c-u> <enter> part <enter> minutes <enter> <c-u> <enter> faint <enter> " <space> min <enter> "# ++
    r#"<c-u> <c-u> <c-u> <enter> row <enter> faint <enter> " Gear: <space> <enter> "# ++
    "<c-u> <enter> part <enter> gear <enter>")
  check (projected.m.doc.definition? kind |>.any (fun def_ => (def_.field? Kinds.projection).isSome))
    "Projection itself is editable ordinary graph source"
  snap "04-projection-authoring" projected
  let first ← play projected "<c-[>"
  check (first.m.focus.isNone && first.m.selection.map (·.path) == some path &&
    first.m.at? path == created.m.at? path && (text first).contains r#""Creek crossing" · 30 min"# &&
    (text first).contains r#"Gear: ["Tripod", "Tape"]"#) "Back shows the same record through the new projection"

  -- Projection order is stop, minutes, gear; the schema was gear, minutes,
  -- stop. New records must begin at the first displayed declared part.
  let adding ← play first "<enter> Stop <enter>"
  let some second := adding.m.selection.map (·.path.dropLast) | throw (IO.userError "New instance missing")
  check (adding.m.selection.map (·.path) == some (second ++ [.key stop]) &&
    adding.m.at? second == some (Value.ofKind kind [])) "New instances start at their first visible editable part"
  let started ← play adding r#""Ridge <space> junction <tab>"#
  check (started.m.selection.map (·.path) == some (second ++ [.key minutes])) "Tab reaches next part in projection order"
  let timed ← play started "45 <tab>"
  check (timed.m.selection.map (·.path) == some (second ++ [.key gear])) "Tab reaches final part"
  let both ← play timed r#"[ "Radio <enter> <c-u> <c-u>"#
  check (both.m.at? second == some (Value.ofKind kind [
    (stop, .text "Ridge junction"), (minutes, .u64 45), (gear, Value.listOf [.text "Radio"])]))
    "A new instance uses exactly the declared label identities"
  let three ← play both r#"<enter> Stop <enter> "Overlook <tab> 25 <tab> [ "Camera <enter> <c-u> <c-u>"#
  snap "05-projected-notebook" three

  let p ← firstTextPoint three (.text "Ridge junction")
  let selected ← play three (tap p)
  let sameRead ← play selected "<c-s-p>"
  check (sameRead.m.focus.any (·.place == ⟨.cell kind, []⟩) &&
    sameDocument sameRead.m.doc three.m.doc && sameRead.m.undo.length == three.m.undo.length)
    "Any instance's projected field reaches the shared kind definition"
  let caption ← firstTextPoint sameRead (.text "Gear: ")
  let renamed ← play sameRead (tap caption ++ " <c-a> Equipment: <space> <enter> <c-[>")
  check (renamed.m.selection.map (·.path) == selected.m.selection.map (·.path) &&
    ((text renamed).splitOn "Equipment: ").length == 4 &&
    renamed.m.doc.root == three.m.doc.root && renamed.m.doc.definition? kind != three.m.doc.definition? kind)
    "Editing one projection updates all three instances, preserving the original graph and return address"
  let restored ← play renamed "<c-z>"
  check (sameDocument restored.m.doc three.m.doc) "Undo the shared projection edit exactly"
  let redone ← play restored "<c-s-z>"
  check (sameDocument redone.m.doc renamed.m.doc) "Redo updates the shared projection"
  let saved ← play redone "<c-s> <c-a> field-notebook.gid <enter>"
  check (!saved.m.dirty && saved.m.file == some "field-notebook.gid") "Normal Save persists the ordinary document"
  let reopened ← play saved "<c-n> <c-o> field-notebook.gid <enter>"
  check (sameDocument reopened.m.doc saved.m.doc && reopened.m.undo.isEmpty &&
    ((text reopened).splitOn "Equipment: ").length == 4) "Normal Open restores the actual kind and projection"
  snap "06-reopened-notebook" reopened
  if let some dir := out then
    IO.FS.writeFile (dir / "field-notebook.gid") (GidText.write reopened.m.doc reopened.m.library)
  IO.println "Kind authoring: actual native creation, reuse, projection-authoring, navigation/history and persistence passed"

private def checkListReorder (check : Bool → String → IO Unit)
    (play : Boxed.Window → String → IO Boxed.Window) (blank : Boxed.Window)
    (out : Option System.FilePath := none) : IO Unit := do
  let snap (name : String) (w : Boxed.Window) : IO Unit := do
    if let some dir := out then
      IO.FS.createDirAll dir
      IO.FS.writeFile (dir / (name ++ "-scene.json")) (WebWire.resetPacket w.scene Editor.paper).compress
  let pick (w : Boxed.Window) (v : Value) : IO Boxed.Window := do
    let p ← firstTextPoint w v
    play w (tap p)
  let move (w : Boxed.Window) (later : Bool) (keys : String) : IO Boxed.Window := do
    let some site := w.m.moveSite? later | throw (IO.userError "Expected eligible list occurrence")
    let some next := ListReorder.move? site.entries site.previous later | throw (IO.userError "Expected checked adjacent insertion")
    let some target := w.m.doc.set site.path (.list next.entries) | throw (IO.userError "Expected writable list")
    let moved ← play w keys
    let path := ListReorder.readdress w.m.doc site.holder site.previous next.position site.selected
    check (sameDocument moved.m.doc target && moved.m.selection.map (·.path) == some path &&
      moved.m.at? path == w.m.at? site.selected && moved.m.undo.length == w.m.undo.length + 1)
      "Adjacent reorder must preserve selected contents and make exactly one history step"
    return moved
  let notebook ← play blank "%1100,760 <c-o> field-notebook.gid <enter>"
  let ridge ← pick notebook (.text "Ridge junction")
  let some site := ridge.m.moveSite? false | throw (IO.userError "Itinerary stop not movable")
  check (site.entries.size == 4 && ridge.m.can .moveEarlier && ridge.m.can .moveLater)
    "All three itinerary stops share the normal notebook list"
  let beside ← play ridge "<c-e>"
  let denied ← play beside "<c-s-b>"
  check (beside.m.otherFocus.isSome && !beside.m.can .moveEarlier &&
    sameDocument denied.m.doc ridge.m.doc && denied.m.undo.length == ridge.m.undo.length)
    "Cannot invalidate an independently focused occurrence in the other pane"
  let active ← play beside "<c-s-\\>"
  let deniedActive ← play active "<c-s-b>"
  check (active.m.focus.isSome && !active.m.can .moveEarlier &&
    sameDocument deniedActive.m.doc ridge.m.doc && deniedActive.m.undo.length == ridge.m.undo.length)
    "A focused pane cannot reorder its root's enclosing list"
  snap "07-before-reorder" ridge
  -- Actual menu route, not a direct model function.
  let some index := Menu.all.findIdx? (·.commands.contains .moveEarlier)
    | throw (IO.userError "Missing edit menu")
  let some row := Menu.all[index]?.bind (fun m => m.commands.findIdx? (· == .moveEarlier))
    | throw (IO.userError "Missing earlier command")
  let some (p, room) := ridge.laid.roomOf (.menu index) | throw (IO.userError "Menu not drawn")
  let opened ← play ridge (tap ⟨p.x + room.width.half, p.y⟩)
  snap "08-reorder-menu" opened
  let some (p, room) := opened.laid.roomOf (.menu (Menu.entryTag + row)) | throw (IO.userError "Command not drawn")
  let earlier ← move opened false (tap ⟨p.x + room.width.half, p.y⟩)
  let some (.list entries) := earlier.m.at? site.path | throw (IO.userError "Notebook list lost")
  check (entries.toList.map Prod.snd ==
    [site.entries.toList[0]!.2, site.entries.toList[2]!.2, site.entries.toList[1]!.2, site.entries.toList[3]!.2])
    "Actual itinerary order changes, not merely its projection"
  snap "09-reordered" earlier
  let undone ← play earlier "<c-z>"
  check (sameDocument undone.m.doc ridge.m.doc && undone.m.selection.map (·.path) == ridge.m.selection.map (·.path) &&
    undone.m.folds == ridge.m.folds) "One Undo restores the exact original order, address and folds"
  let redone ← play undone "<c-s-z>"
  check (sameDocument redone.m.doc earlier.m.doc && redone.m.selection.map (·.path) == earlier.m.selection.map (·.path))
    "Redo restores the exact new occurrence"
  let later ← move redone true "<c-s-f>"
  check ((later.m.at? site.path).any (fun
    | .list items => items.toList.map Prod.snd == site.entries.toList.map Prod.snd
    | _ => false)) "Opposite direction returns values to original order"
  let tape ← pick later (.text "Tape")
  let some nested := tape.m.moveSite? false | throw (IO.userError "Nested equipment not movable")
  check (nested.path != site.path && nested.entries.toList.map Prod.snd == [.text "Tripod",.text "Tape"])
    "Closest list, not enclosing itinerary, is the target"
  let supplies ← move tape false "<c-s-b>"
  check ((supplies.m.at? nested.path).any (fun
    | .list items => items.toList.map Prod.snd == [.text "Tape",.text "Tripod"]
    | _ => false)) "Nested equipment order changed"
  let boundary ← pick supplies (.text "Trail survey")
  let unchanged ← play boundary "<c-s-b>"
  check (!boundary.m.can .moveEarlier && sameDocument unchanged.m.doc boundary.m.doc &&
    unchanged.m.undo.length == boundary.m.undo.length) "At list edge the command is inert"
  let saved ← play supplies "<c-s>"
  let reopened ← play saved "<c-n> <c-o> field-notebook.gid <enter>"
  check (sameDocument reopened.m.doc supplies.m.doc && reopened.m.undo.isEmpty)
    "Save and ordinary Open preserve exact reordered positions"
  snap "10-reopened" reopened
  -- Repeated references are distinct occurrences, even when values match.
  let shared ← play blank (r#"<tab> <enter> ( <c-enter> { stop <enter> "Creek <enter> "# ++
    "<enter> name <enter> Site <enter> <c-u> <c-u> <c-c> <enter> <c-v>")
  let folded ← play shared "<space>"
  let some occurrence := folded.m.moveSite? false | throw (IO.userError "Shared occurrence not movable")
  let some (.cell id) := folded.m.at? occurrence.selected | throw (IO.userError "Expected a shared cell")
  let some next := ListReorder.move? occurrence.entries occurrence.previous false | throw (IO.userError "Cannot move equal reference")
  let foldedMove ← move folded false "<c-s-b>"
  let folds := ListReorder.moveFolds folded.m.doc occurrence.holder occurrence.previous next.position folded.m.folds.left
  check (foldedMove.m.folds.left == folds && foldedMove.m.doc.definition? id == folded.m.doc.definition? id &&
    occurrence.entries.toList[0]! ∈ next.entries.toList && next.position != occurrence.previous)
    "Fold follows the moved occurrence; equal peer retains its exact position and shared definition"
  let foldedBack ← play foldedMove "<c-z>"
  check (sameDocument foldedBack.m.doc folded.m.doc && foldedBack.m.folds == folded.m.folds &&
    foldedBack.m.selection.map (·.path) == folded.m.selection.map (·.path))
    "Undo recovers folded shared occurrence exactly"
  let foldedAgain ← play foldedBack "<c-s-z>"
  check (sameDocument foldedAgain.m.doc foldedMove.m.doc && foldedAgain.m.folds == foldedMove.m.folds)
    "Redo recovers moved shared disclosure"
  let sharedList ← play blank (r#"<tab> <enter> ( <c-enter> [ "Alpha <enter> <enter> "Beta <enter> "# ++
    r#"<enter> "Gamma <enter> <c-u> <c-u> <c-c> <enter> <c-v>"#)
  let some aliasPath := sharedList.m.selection.map (·.path) | throw (IO.userError "Shared list not selected")
  let some (.cell listId) := sharedList.m.at? aliasPath | throw (IO.userError "Shared list reference missing")
  let p ← firstTextPoint sharedList (.text "Beta") (aliasPath.isPrefixOf ·)
  let alias ← play sharedList (tap p)
  let some aliasSite := alias.m.moveSite? false | throw (IO.userError "Expected shared-list inner occurrence")
  check (aliasSite.holder.start == .cell listId) "Aliased list has cell storage, rather than view-local copy"
  let aliasMoved ← move alias false "<c-s-b>"
  check (aliasMoved.m.doc.root == alias.m.doc.root &&
    aliasMoved.m.doc.definition? listId != alias.m.doc.definition? listId &&
    aliasMoved.m.selection.any (fun sel => aliasPath.isPrefixOf sel.path))
    "Moving through second reference updates the single list definition"
  let some (.list aliasEntries) := aliasMoved.m.doc.definition? listId | throw (IO.userError "Aliased list lost")
  check (aliasEntries.toList.map Prod.snd == [.text "Beta", .text "Alpha", .text "Gamma"])
    "The shared definition has the expected semantic order"
  let firstAlias ← firstTextPoint aliasMoved (.text "Beta") (fun path => !aliasPath.isPrefixOf path)
  let firstRead ← play aliasMoved (tap firstAlias)
  check (firstRead.m.selection.any (fun sel => firstRead.m.at? sel.path == some (.text "Beta")) &&
    sameDocument firstRead.m.doc aliasMoved.m.doc)
    "First alias presents the same changed list and is still independently accessible"
  IO.println "List reorder: actual native menu, shortcuts, nested lists, shared references, history and persistence passed"

private def checkContextActions (check : Bool → String → IO Unit)
    (play : Boxed.Window → String → IO Boxed.Window) (blank : Boxed.Window)
    (out : Option System.FilePath := none) : IO Unit := do
  let snap (name : String) (w : Boxed.Window) : IO Unit := do
    if let some dir := out then
      IO.FS.createDirAll dir
      IO.FS.writeFile (dir / (name ++ "-scene.json")) (WebWire.resetPacket w.scene Editor.paper).compress
  let click (w : Boxed.Window) (target : Boxed.Target) : IO Boxed.Window := do
    let some (p, room) := w.laid.roomOf target | throw (IO.userError s!"Context target missing")
    let point : Point := ⟨p.x + room.width.half, p.y⟩
    check (w.laid.targetAt point == some target) "Actual context pointer hits intended action"
    play w (tap point)
  let commands (w : Boxed.Window) := (w.m.contextMenu?.map Menu.commands).getD []
  let openContext (w : Boxed.Window) : IO Boxed.Window := do
    let some (p, room) := w.laid.roomOf (.menu Menu.contextIndex)
      | throw (IO.userError "No visible occurrence action chip")
    check (p.x.count ≥ w.activeX.count && (p.x + room.width).count ≤ (w.activeX + w.sideMargin).count &&
      w.bar.count ≤ (p.y - room.ascent).count && (p.y + room.descent).count ≤ w.height.count)
      "Actual action affordance is confined to the active pane's existing gutter"
    let opened ← click w (.menu Menu.contextIndex)
    check (opened.m.menu.map Prod.fst == some Menu.contextIndex &&
      sameDocument opened.m.doc w.m.doc && opened.m.undo.length == w.m.undo.length &&
      opened.m.selection == w.m.selection && (commands opened).all opened.m.can)
      "Opening occurrence menu is view-only and all offers are eligible"
    return opened
  let take (w : Boxed.Window) (c : Command) : IO Boxed.Window := do
    let some row := (commands w).findIdx? (· == c) | throw (IO.userError "Legal contextual action missing")
    click w (.menu (Menu.entryTag + row))
  check ((blank.laid.roomOf (.menu Menu.contextIndex)).isNone) "No orphan actions on empty document"
  let pending ← play blank "<tab> some-query"
  check (pending.m.contextMenu?.isNone && (pending.laid.roomOf (.menu Menu.contextIndex)).isNone)
    "No contextual actions while completing an unfinished value"
  let raw ← play blank (r#"%1100,760 <tab> <enter> "Trail <space> survey <enter> <enter> { "# ++
    r#"stop <enter> "Creek <space> crossing <enter> <enter> minutes <enter> 30 <enter> <c-u>"#)
  check ((commands raw).contains .defineKind && !(commands raw).contains .editKind)
    "Untyped record offers kind creation, not editing a nonexistent definition"
  snap "11-untyped-selection" raw
  let rawOpen ← openContext raw
  snap "12-context-create" rawOpen
  let canceled ← play rawOpen "<esc>"
  check (canceled.m.menu.isNone && sameDocument canceled.m.doc raw.m.doc &&
    canceled.m.selection == raw.m.selection) "Escape closes only the occurrence menu"
  let draft ← take rawOpen .defineKind
  check (draft.m.menu.isNone && (draft.m.prompt matches some (.browse {view := .defineKind _ _ _, ..})))
    "Context and global Edit use the same kind-authoring prompt"
  let kinded ← play draft "Stop <enter>"
  check ((commands kinded).contains .editKind && !(commands kinded).contains .defineKind &&
    kinded.m.undo.length == raw.m.undo.length + 1) "New instance gets its legal kind-definition action"
  let kindedOpen ← openContext kinded
  snap "13-context-kind-edit" kindedOpen
  let definition ← take kindedOpen .editKind
  check (definition.m.focus.isSome && sameDocument definition.m.doc kinded.m.doc)
    "Context opens the actual shared kind cell, not a duplicate definition"
  let back ← play definition "<c-[>"
  check (back.m.focus.isNone && back.m.selection.map (·.path) == kinded.m.selection.map (·.path))
    "Back returns to the originating graph occurrence"

  let notebook ← play blank "%1100,760 <c-o> field-notebook.gid <enter>"
  let p ← firstTextPoint notebook (.text "Ridge junction")
  let ridge ← play notebook (tap p)
  let ridgeMenu ← openContext ridge
  let keyboardOpen ← play ridge "<s-f10>"
  check (keyboardOpen.m.menu.map Prod.fst == some Menu.contextIndex &&
    sameDocument keyboardOpen.m.doc ridgeMenu.m.doc && keyboardOpen.m.selection == ridgeMenu.m.selection)
    "Shift+F10 opens the same contextual menu without the pointer"
  check ((commands ridgeMenu).contains .moveEarlier && (commands ridgeMenu).contains .moveLater &&
    (commands ridgeMenu).contains .editKind)
    "An authored projected list item exposes both list order and its real kind"
  snap "14-context-itinerary" ridgeMenu
  let some row := (commands ridgeMenu).findIdx? (· == .moveEarlier) | throw (IO.userError "Move earlier missing")
  let keyboard ← play ridgeMenu (String.intercalate " " ((List.replicate (row + 1) "<down>") ++ ["<enter>"]))
  let shortcut ← play ridge "<c-s-b>"
  check (sameDocument keyboard.m.doc shortcut.m.doc && keyboard.m.selection == shortcut.m.selection &&
    keyboard.m.undo.length == ridge.m.undo.length + 1 && keyboard.m.menu.isNone)
    "Context keyboard dispatch performs exactly the same graph change and history as the existing shortcut"
  snap "15-context-reordered" keyboard
  let undone ← play keyboard "<c-z>"
  check (sameDocument undone.m.doc ridge.m.doc) "Context action undoes atomically"
  let beside ← play ridge "<c-e>"
  check (!(commands beside).contains .moveEarlier && !(commands beside).contains .moveLater)
    "Actions unavailable because of independent pane focus are not offered"
  let sideMenu ← openContext beside
  check ((commands sideMenu).all sideMenu.m.can) "Only legal remaining split-pane actions"
  let narrow ← play ridgeMenu "%180,120"
  snap "16-context-narrow" narrow
  check (narrow.m.menu.map Prod.fst == some Menu.contextIndex &&
    (narrow.laid.roomOf (.menu Menu.popupTag)).isSome && sameDocument narrow.m.doc ridge.m.doc)
    "Open context menu remains visible during a narrow resize"
  let panned ← play ridge "%180,650 <wheel-right> <wheel-right> <wheel-right> <wheel-right>"
  check (panned.across.count > 0 && (panned.laid.roomOf (.menu Menu.contextIndex)).isNone)
    "Pan hides the gutter affordance rather than covering content"

  let pannedMenu ← play panned "<s-f10>"
  check (pannedMenu.m.menu.map Prod.fst == some Menu.contextIndex &&
    (pannedMenu.laid.roomOf (.menu Menu.popupTag)).isSome &&
    sameDocument pannedMenu.m.doc ridge.m.doc)
    "Keyboard provides the same menu while panned, without a gutter obstruction"
  let shared ← play blank (r#"%1000,720 <tab> <enter> ( <c-enter> { stop <enter> "Creek <enter> "# ++
    "<enter> name <enter> Site <enter> <c-u> <c-u> <c-c> <enter> <c-v> <space>")
  let some path := shared.m.selection.map (·.path) | throw (IO.userError "Shared occurrence missing")
  let some (.cell id) := shared.m.at? path | throw (IO.userError "Not a shared graph occurrence")
  let sharedMenu ← openContext shared
  check ((commands sharedMenu).contains .goDefinition && (commands sharedMenu).contains .findUses)
    "Actual shared reference exposes graph link actions"
  snap "17-context-reference" sharedMenu
  let followed ← take sharedMenu .goDefinition
  check (followed.m.focus.any (·.place.start == .cell id) && sameDocument followed.m.doc shared.m.doc)
    "Context reference navigation follows original cell identity"
  -- An external read-only record can still be inspected; absent graph
  -- writes must not be advertised by the contextual menu.
  let foreign ← CellId.new
  let key ← CellId.new
  let value : Value := .record (.cons key trivial (.text "External note") .nil)
  let imported : Model := {doc := {root := some (.cell foreign)}, extraLib := ⟨[(foreign,value)]⟩, selection := some {path := []}}
  let readonly := (imported.contextMenu?.map Menu.commands).getD []
  check (!imported.can .defineKind && !readonly.contains .defineKind &&
    !readonly.contains .moveEarlier && !readonly.contains .moveLater && readonly.all imported.can)
    "Read-only imported data never offers destructive graph actions"
  let importedWindow := unseen imported 1000
  let importedOpen ← play importedWindow "<s-f10>"
  check (importedOpen.m.menu.map Prod.fst == some Menu.contextIndex &&
    (commands importedOpen).contains .goDefinition && !(commands importedOpen).contains .defineKind &&
    sameDocument importedOpen.m.doc imported.doc)
    "Actual native readonly reference menu preserves inspection but offers no kind creation"
  snap "18-context-readonly" importedOpen
  IO.println "Context actions: native gutter/menu, untyped and kinded authoring, keyboard parity, list and pane guards, readonly and narrow cases passed"

private def checkProjectionStarter (check : Bool → String → IO Unit) (text : Boxed.Window → String)
    (play : Boxed.Window → String → IO Boxed.Window) (blank : Boxed.Window)
    (out : Option System.FilePath := none) : IO Unit := do
  let snap (name : String) (w : Boxed.Window) : IO Unit := do
    if let some dir := out then
      IO.FS.createDirAll dir
      IO.FS.writeFile (dir / (name ++ "-scene.json")) (WebWire.resetPacket w.scene Editor.paper).compress
  let click (w : Boxed.Window) (target : Boxed.Target) : IO Boxed.Window := do
    let some (p, room) := w.laid.roomOf target | throw (IO.userError "Missing actual projection starter target")
    let point : Point := ⟨p.x + room.width.half, p.y⟩
    check (w.laid.targetAt point == some target) "Starter pointer didn't hit intended target"
    play w (tap point)
  let raw ← play blank (r#"%1100,760 <tab> <enter> "Trail <space> survey <enter> <enter> { "# ++
    r#"stop <enter> "Creek <space> crossing <enter> <enter> minutes <enter> 30 <enter> "# ++
    r#"<enter> gear <enter> [ "Tripod <enter> <enter> "Tape <enter> <c-u> <c-u>"#)
  check (!raw.m.can .createProjectionStarter && !raw.m.can .editKindBeside && raw.m.can .defineKind)
    "An untyped record has no reusable projection to create; kind creation remains explicit"
  let kinded ← play raw "<c-s-d> Stop <enter>"
  let some first := kinded.m.selection.map (·.path) | throw (IO.userError "No first instance")
  let some id := (kinded.m.at? first).bind Value.kind? | throw (IO.userError "No local Stop kind")
  let some (site, fields) := kinded.m.starterTarget? | throw (IO.userError "Unprojected local kind should be eligible")
  let [gear,minutes,stop] := fields | throw (IO.userError "Three declared field identities expected")
  check (site.place == ⟨.cell id, []⟩ && fields.map (kinded.m.doc.shown kinded.m.library) == ["gear","minutes","stop"])
    "Starter targets the exact real definition and declared field order"

  -- Two independent instances before the projection exists.
  let copied ← play kinded "<c-c> <enter> <c-v>"
  let some peer := copied.m.selection.map (·.path) | throw (IO.userError "Copied instance missing")
  check (peer != first && copied.m.at? peer == copied.m.at? first) "Two actual records of the same kind"
  let p ← firstTextPoint copied (.text "Creek crossing") (peer.isPrefixOf ·)
  let renamed ← play copied (tap p ++ " <c-a> Ridge <space> junction <enter>")
  check (renamed.m.at? (peer ++ [.key stop]) == some (.text "Ridge junction") &&
    renamed.m.at? (first ++ [.key stop]) == some (.text "Creek crossing"))
    "Before starter the copied instance can be edited independently"
  snap "19-before-starter" renamed

  let opened ← click renamed (.menu Menu.contextIndex)
  let some row := (opened.m.contextMenu?.map Menu.commands).getD [] |>.findIdx? (· == .createProjectionStarter)
    | throw (IO.userError "Eligible starter not discoverable at the actual instance")
  snap "20-starter-context" opened
  let some (target, declared) := opened.m.starterTarget? | throw (IO.userError "Missing actual kind target")
  let expected := ProjectionStarter.layout (opened.m.doc.shown opened.m.library) declared
  let some expectedDoc := opened.m.doc.set (target.path ++ [.key Kinds.projection]) expected
    | throw (IO.userError "Cannot write ordinary projection field")
  let seeded ← click opened (.menu (Menu.entryTag + row))
  let some actual := (seeded.m.doc.definition? id).bind (·.field? Kinds.projection)
    | throw (IO.userError "Projection starter was not installed")
  check (sameDocument seeded.m.doc expectedDoc && seeded.m.doc.root == opened.m.doc.root &&
    seeded.m.selection.map (·.path) == opened.m.selection.map (·.path) &&
    seeded.m.undo.length == opened.m.undo.length + 1 && actual == expected &&
    (Node.readProjection actual).any (·.fieldKeys == fields) && !seeded.m.can .createProjectionStarter)
    "Exactly one ordinary graph projection field, live parts in declared order, no instance rewrite"
  check ((text seeded).contains "gear:" && (text seeded).contains "minutes:" && (text seeded).contains "stop:" &&
    (text seeded).contains "Ridge junction" && (text seeded).contains "Creek crossing" &&
    seeded.m.at? (first ++ [.key gear]) == renamed.m.at? (first ++ [.key gear]))
    "Both actual records get readable captions and retain nested list identities"
  snap "21-starter-applied" seeded
  let refused ← play seeded "<c-s-r>"
  check (sameDocument refused.m.doc seeded.m.doc && refused.m.undo.length == seeded.m.undo.length)
    "An authored projection is never replaced by the starter"
  let undone ← play seeded "<c-z>"
  check (sameDocument undone.m.doc renamed.m.doc && undone.m.can .createProjectionStarter &&
    undone.m.selection.map (·.path) == renamed.m.selection.map (·.path))
    "One Undo restores the original local definition and occurrence exactly"
  let redone ← play undone "<c-s-z>"
  check (sameDocument redone.m.doc seeded.m.doc && redone.m.selection.map (·.path) == seeded.m.selection.map (·.path))
    "Redo restores the exact generated ordinary graph"

  -- A new record remains a normal instance with live missing parts.
  let second ← play redone "<c-u>"
  let adding ← play second "<enter> Stop <enter>"
  let some thirdPath := adding.m.selection.map (·.path.dropLast) | throw (IO.userError "New instance missing")
  check (adding.m.selection.map (·.path) == some (thirdPath ++ [.key gear]) &&
    adding.m.at? thirdPath == some (Value.ofKind id []))
    "New record starts on the first actual declared part, without creating hidden field values"
  snap "22-starter-empty-instance" adding
  let gearFilled ← play adding r#"[ "Radio <enter> <c-u>"#
  let p ← placedMarkPoint gearFilled (fun mark => mark.stop?.any (fun o =>
    o.path == thirdPath ++ [.key minutes] && o.kind == .hole))
  let timed ← play gearFilled (tap p ++ " 45 <tab>")
  check (timed.m.selection.map (·.path) == some (thirdPath ++ [.key stop]))
    "Tab from the minutes part reaches the next declared stop part"
  let made ← play timed r#""Overlook <enter>"#
  check (made.m.at? (thirdPath ++ [.key gear]) == some (Value.listOf [.text "Radio"]) &&
    made.m.at? (thirdPath ++ [.key minutes]) == some (.u64 45) &&
    made.m.at? (thirdPath ++ [.key stop]) == some (.text "Overlook"))
    s!"Third instance can be authored through the starter's actual linked parts: {text made}"

  -- Pair the real definition with the existing live instances. The
  -- other pane must change while the kind source remains actively edited.
  let roomy ← play made "%1800,1100"
  let some kindFocus := roomy.m.kindBesideTarget? | throw (IO.userError "Missing actual paired kind target")
  check (kindFocus.place == ⟨.cell id, []⟩) "Paired authoring addresses the original local kind"
  let pairedMenu ← play roomy "<s-f10>"
  let some pairedRow := (pairedMenu.m.contextMenu?.map Menu.commands).getD [] |>.findIdx? (· == .editKindBeside)
    | throw (IO.userError "Missing paired kind contextual action")
  let paired ← click pairedMenu (.menu (Menu.entryTag + pairedRow))
  check (paired.m.otherFocus == some kindFocus && paired.m.split == some (.all,false) &&
    sameDocument paired.m.doc roomy.m.doc && paired.m.selection == roomy.m.selection &&
    paired.m.focus == roomy.m.focus && paired.m.undo.length == roomy.m.undo.length &&
    paired.m.redo.length == roomy.m.redo.length && paired.m.dirty == roomy.m.dirty &&
    paired.m.documentRevision == roomy.m.documentRevision && !paired.m.can .editKindBeside)
    "Opening the adjacent kind is view-only and keeps the actual originating occurrence"
  let sameShortcut ← play roomy "<c-s-j>"
  check (sameShortcut.m.otherFocus == paired.m.otherFocus && sameShortcut.m.selection == paired.m.selection &&
    sameDocument sameShortcut.m.doc paired.m.doc) "Context and keyboard use the same paired target"
  snap "paired-kind-open" paired
  let firstInstance ← firstTextPoint paired (.text "Creek crossing")
  let another ← play paired (tap firstInstance)
  check (!another.m.can .editKindBeside && another.m.otherFocus == paired.m.otherFocus &&
    sameDocument another.m.doc paired.m.doc) "A second instance of the same live kind does not create a duplicate source pane"
  let source ← play paired "<c-s-\\>"
  check (source.m.focus == some kindFocus && source.m.otherFocus == roomy.m.focus)
    "Switching to the adjacent pane edits the original local kind"
  let liveText (w : Boxed.Window) : IO String := do
    let some layout := w.other | throw (IO.userError "Missing live instance pane")
    let page : Boxed.Page := ⟨layout.pieces⟩
    return String.intercalate "\n" ((page.presented (w.viewAt w.otherOrigin)).pieces.flatMap
      fun piece => plainOf piece.fitted.placed)
  -- The single heading is still the original editable text line. Keep
  -- font and caret advance identical while checking the actual write.
  let namePath := kindFocus.path ++ [.key Kinds.name]
  let namePoint ← firstTextPoint source (.text "Stop") (· == namePath)
  let drawnNames := source.presented.placed.flatMap fun (_, piece) =>
    piece.fitted.placed.leaves.flatMap fun (_, _, shapes) =>
      shapes.filterMap fun shape =>
        match shape with
        | .text _ _ size color words => if words == "Stop" then some (size,color) else none
        | _ => none
  check (drawnNames == [(source.look.size, source.look.color .ink)])
    "One actual name heading uses the same measured editable font size and dark ink, not a duplicate"
  let nameEdit ← play source (tap namePoint ++ " <c-a> Waypoint <enter>")
  check (nameEdit.m.at? namePath == some (.text "Waypoint") &&
    nameEdit.m.undo.length == source.m.undo.length + 1 && nameEdit.m.doc.root == source.m.doc.root &&
    (nameEdit.m.doc.definition? id).bind (·.field? Kinds.fields) ==
      (source.m.doc.definition? id).bind (·.field? Kinds.fields))
    "The actual single kind heading is editable with ordinary text metrics and one history step"
  let nameUndo ← play nameEdit "<c-z>"
  check (sameDocument nameUndo.m.doc source.m.doc && (← liveText nameUndo) == (← liveText source))
    "Undo restores the same kind name and all instance projections"
  let oldLive ← liveText source
  check (oldLive.contains "Creek crossing" && oldLive.contains "Ridge junction" &&
    (oldLive.splitOn "gear: ").length ≥ 3) "Two original instances visible in the inactive pane"
  let caption ← firstTextPoint source (.text "gear: ")
  let pairedEdit ← play source (tap caption ++ " <c-a> Kit: <space> <enter>")
  let freshLive ← liveText pairedEdit
  check (pairedEdit.m.focus == some kindFocus && pairedEdit.m.doc.root == made.m.doc.root &&
    pairedEdit.m.doc.definition? id != made.m.doc.definition? id &&
    (pairedEdit.m.doc.definition? id).bind (·.field? Kinds.fields) ==
      (made.m.doc.definition? id).bind (·.field? Kinds.fields) &&
    pairedEdit.m.undo.length == made.m.undo.length+1 &&
    freshLive.contains "Creek crossing" && freshLive.contains "Ridge junction" &&
    (freshLive.splitOn "Kit: ").length ≥ 3 && !(freshLive.contains "gear: "))
    "One ordinary graph edit updates the actual inactive instance projections without changing instance data or fields"
  snap "paired-kind-live-edit" pairedEdit
  let pairUndo ← play pairedEdit "<c-z>"
  check (sameDocument pairUndo.m.doc made.m.doc && (← liveText pairUndo) == oldLive)
    "Undo in the source pane restores both live instances exactly"
  let pairRedo ← play pairUndo "<c-s-z>"
  check (sameDocument pairRedo.m.doc pairedEdit.m.doc && (← liveText pairRedo) == freshLive)
    "Redo restores the same graph and inactive-pane projection"
  let pairBack ← play pairRedo "<c-[>"
  check (pairBack.m.focus == none && pairBack.m.split.isSome &&
    sameDocument pairBack.m.doc pairedEdit.m.doc) "Back leaves the other pane and document intact"
  let pairSaved ← play pairBack "<c-\\> <c-s> <c-a> paired-notebook.gid <enter>"
  let pairReopened ← play pairSaved "<c-n> <c-o> paired-notebook.gid <enter>"
  check (sameDocument pairReopened.m.doc pairedEdit.m.doc && pairReopened.m.undo.isEmpty &&
    (text pairReopened).contains "Kit: " && (text pairReopened).contains "Creek crossing")
    "Ordinary Save/Open preserves the exact paired-authored graph"
  -- Existing independent pane presets and back history stay intact.
  let previous ← play roomy "<c-\\>"
  let existing ← play previous "<c-s-j>"
  check (existing.m.split == previous.m.split && existing.m.otherFocus == some kindFocus &&
    sameDocument existing.m.doc previous.m.doc)
    "Opening beside an existing split preserves its independent preset"

  -- The generated layout is simply editable graph source, not a designer.
  let focused ← play made "<c-s-p>"
  check (focused.m.focus.any (·.place == ⟨.cell id, []⟩)) "Edit Kind visits the one original kind source"
  snap "23-starter-ordinary-source" focused
  let caption ← firstTextPoint focused (.text "gear: ")
  let edited ← play focused (tap caption ++ " <c-a> Equipment: <space> <enter> <c-[>")
  check (edited.m.doc.root == made.m.doc.root &&
    edited.m.doc.definition? id != made.m.doc.definition? id &&
    ((text edited).splitOn "Equipment: ").length == 4 &&
    (edited.m.doc.definition? id).bind (·.field? Kinds.fields) ==
      (made.m.doc.definition? id).bind (·.field? Kinds.fields))
    "Editing a caption updates every instance; actual field IDs, values and order remain unchanged"
  snap "24-starter-edited" edited
  let editedUndo ← play edited "<c-z>"
  check (sameDocument editedUndo.m.doc made.m.doc) "Ordinary projection source edits undo exactly"
  let editedRedo ← play editedUndo "<c-s-z>"
  let rawView ← play editedRedo "<c-3>"
  check (rawView.m.preset == .raw && sameDocument rawView.m.doc editedRedo.m.doc && text rawView != text editedRedo)
    "Raw fallback is the same graph, not a separate artifact"
  snap "25-starter-raw" rawView
  let saved ← play rawView "<c-1> <c-s> <c-a> starter-notebook.gid <enter>"
  let reopened ← play saved "<c-n> <c-o> starter-notebook.gid <enter>"
  check (sameDocument reopened.m.doc saved.m.doc && reopened.m.undo.isEmpty &&
    (text reopened).contains "Equipment: " && (text reopened).contains "Overlook")
    "Ordinary Save/Open persists the editable projection and original graph"
  snap "26-starter-reopened" reopened
  if let some dir := out then IO.FS.writeFile (dir / "starter-notebook.gid") (GidText.write reopened.m.doc reopened.m.library)

  -- The same command works from the actual kind definition itself.
  let direct ← play kinded "<c-s-p>"
  let p ← firstTextPoint direct (.text "Stop")
  let onDefinition ← play direct (tap p)
  check (onDefinition.m.starterTarget?.any (fun (f, _) => f.place == ⟨.cell id, []⟩))
    "A direct selection at the real kind definition can create its projection"
  let produced ← play onDefinition "<c-s-r> <c-[>"
  check ((produced.m.doc.definition? id).bind (·.field? Kinds.projection) == some expected &&
    produced.m.doc.root == kinded.m.doc.root && produced.m.focus.isNone)
    "Direct source route creates the same graph value and Back shows its projection"

  let inspectRaw ← play kinded "<c-3>"
  let fromRaw ← play inspectRaw "<c-s-r> <c-1>"
  check (sameDocument fromRaw.m.doc produced.m.doc && fromRaw.m.preset == .all)
    "Creating the starter from Raw and from the kind definition writes the exact same graph"

  -- An instance stored in a cell is not copied by creating its projection.
  let shared ← play blank (r#"<tab> <enter> ( <c-enter> { stop <enter> "Creek <enter> "# ++
    "<enter> name <enter> Site <enter> <c-u> <c-u> <c-c> <enter> <c-v> <space> <c-s-d> Place <enter>")
  let some refPath := shared.m.selection.map (·.path) | throw (IO.userError "Shared reference missing")
  let some (.cell ref) := shared.m.at? refPath | throw (IO.userError "Shared item not a reference")
  let some refKind := (shared.m.doc.definition? ref).bind Value.kind? | throw (IO.userError "Shared kind missing")
  let other ← play shared "<c-s-r>"
  check (other.m.doc.root == shared.m.doc.root &&
    other.m.doc.definition? ref == shared.m.doc.definition? ref &&
    (other.m.doc.definition? refKind).any (fun def_ => (def_.field? Kinds.projection).isSome) &&
    other.m.selection.map (·.path) == some refPath)
    "Shared cell references retain their identity and one source definition; starter targets only their kind"

  -- No implicit cleanup of malformed declarations or authored projections.
  let duplicate := Builtin.kind "Duplicate" [gear,gear]
  let empty := Builtin.kind "Empty" []
  let forbidden := Builtin.kind "Invalid" [Kinds.isa]
  let malformed := Value.ofKind Kinds.def_ [(Kinds.fields, Value.listOf [.cell gear,.text "not a reference"])]
  let authored := Value.ofKind Kinds.def_ [(Kinds.fields,Value.listOf [.cell gear]),(Kinds.projection,.text "existing")]
  check ([duplicate,empty,forbidden,malformed,authored].all (ProjectionStarter.declared? · |>.isNone) &&
    (Node.readProjection (ProjectionStarter.layout (fun _ => "same caption") fields)).any (·.fieldKeys == fields))
    "Reject invalid declarations and preserve unequal identities under equal captions"
  let foreign ← CellId.new
  let imported : Model := {doc := {root := some (Value.ofKind foreign [(gear,.text "Read only")])}, extraLib := ⟨[(foreign, Builtin.kind "External" [gear])]⟩, selection := some {path := []}}
  check (!imported.can .createProjectionStarter && !imported.can .editKindBeside &&
    !((imported.contextMenu?.map Menu.commands).getD []).contains .createProjectionStarter &&
    !((imported.contextMenu?.map Menu.commands).getD []).contains .editKindBeside)
    "Read-only imported kinds cannot receive a starter"
  let readOnlyAttempt ← play (unseen imported 1000) "<c-s-r> <c-s-j>"
  check (sameDocument readOnlyAttempt.m.doc imported.doc && readOnlyAttempt.m.undo.isEmpty && readOnlyAttempt.m.split.isNone)
    "Native keyboard starter and paired action on an imported schema are inert"
  IO.println "Projection starter: actual native generation, direct kind source, shared references, editable parts, raw fallback, history and persistence passed"

private unsafe def checkLibraryAttach (rt : Run.Runtime) (out : System.FilePath) : IO Unit := do
  let check (ok : Bool) (message : String) : IO Unit := unless ok do throw (IO.userError message)
  let give := Outside.edits rt (← IO.mkRef {}) (← IO.mkRef []) (← IO.mkRef {}) Outside.Files.onDisk .none (← Outside.Clipboard.inMemory)
  let play (w : Boxed.Window) (keys : String) : IO Boxed.Window := do
    let mut w := w.sent
    for event in script keys do
      let (next, problems) ← played give w [event]
      for problem in problems ++ wrong next do throw (IO.userError s!"{keys} — {problem}")
      w := next
    return w
  let text (w : Boxed.Window) := String.intercalate "\n" (w.presented.pieces.flatMap fun p => plainOf p.fitted.placed)
  let cwd ← IO.currentDir
  let dir := if out.isAbsolute then out else cwd / out
  IO.FS.createDirAll dir
  let sourcePath := (dir / "library-source.gid").toString
  let consumerPath := (dir / "library-consumer.gid").toString
  let snap (name : String) (w : Boxed.Window) : IO Unit :=
    IO.FS.writeFile (dir / (name ++ "-scene.json")) (WebWire.resetPacket w.scene Editor.paper).compress
  let choose (w : Boxed.Window) (path : String) : IO Boxed.Window :=
    play w ("<c-a> " ++ path.replace " " " <space> " ++ " <enter>")
  let attach (w : Boxed.Window) (path : String) : IO Boxed.Window := do
    choose (← play w "<c-s-a>") path
  let sameSnapshot (a b : Model) := sameDocument a.doc b.doc && a.extraLib.val == b.extraLib.val &&
    a.documentSources == b.documentSources && a.undo.length == b.undo.length &&
    a.redo.length == b.redo.length && a.dirty == b.dirty && a.file == b.file
  let blank := (← Outside.given give (unseen {nativeLibraries := true})).1.sent
  let raw ← play blank (r#"%1100,760 <tab> <enter> "Trail <space> survey <enter> <enter> { "# ++
    r#"stop <enter> "Creek <space> crossing <enter> <enter> minutes <enter> 30 <enter> "# ++
    r#"<enter> gear <enter> [ "Tripod <enter> <enter> "Tape <enter> <c-u> <c-u>"#)
  let authored ← play raw "<c-s-d> Stop <enter> <c-s-r>"
  let some record := authored.m.selection.map (·.path) | throw (IO.userError "No source record")
  let some kind := (authored.m.at? record).bind Value.kind? | throw (IO.userError "No source kind")
  let some definition := authored.m.doc.definition? kind | throw (IO.userError "No source definition")
  let fields := ProjectionStarter.declared? (Value.ofKind Kinds.def_ [(Kinds.fields,(definition.field? Kinds.fields).getD (.list .nil))])
  let some [gear,minutes,stop] := fields | throw (IO.userError "No source field identities")
  let saved ← choose (← play authored "<c-s>") sourcePath
  check (!saved.m.dirty && saved.m.file == some sourcePath) "Source library saved through actual native input"
  let sourceBytes ← IO.FS.readFile sourcePath
  let .ok savedDoc := GidText.load [] sourceBytes | throw (IO.userError "Saved library lacks stable IDs")
  let .ok exported := LibraryAttach.validate savedDoc | throw (IO.userError "Saved library rejected by static validator")
  check (exported == Library.ofDocument saved.m.doc) "Saved graph exports exact stable definitions"
  snap "01-source-authored" saved
  let consumer ← play saved (r#"<c-n> <tab> <enter> "Trip <space> plan <enter>"#)
  check (consumer.m.dirty && consumer.m.documentSources.isEmpty && (text consumer).contains "Trip plan") "Separate dirty consumer graph"
  let menu ← play consumer "<f10>"
  let some index := (Menu.all.head?.map (·.commands)).getD [] |>.findIdx? (· == .attachLibrary)
    | throw (IO.userError "File attach command unavailable")
  let some (p,room) := menu.laid.roomOf (.menu (Menu.entryTag + index)) | throw (IO.userError "Attach row missing")
  let request ← play menu (tap ⟨p.x + room.width.half,p.y⟩)
  check (request.m.libraryDraft.isSome && request.m.prompt.isSome && request.m.dirty) "Attach opens local path chooser, not discard"
  snap "02-attach-picker" request
  let attached ← choose request sourcePath
  let .ok expected := LibraryAttach.appended consumer.m.doc sourcePath | throw (IO.userError "Cannot append")
  check (sameDocument attached.m.doc expected && attached.m.doc.cells.toList == consumer.m.doc.cells.toList &&
    attached.m.doc.definition? kind == none && attached.m.doc.lookup? attached.m.library kind == some definition &&
    attached.m.undo.length == consumer.m.undo.length + 1 && attached.m.file == consumer.m.file &&
    attached.m.dirty && attached.m.selection == consumer.m.selection &&
    attached.m.documentSources == [{path := sourcePath, ids := exported.map Prod.fst}])
    s!"Attach must retain original document and add only one path plus readonly definitions: {text attached}"
  let undone ← play attached "<c-z>"
  check (sameSnapshot undone.m {consumer.m with redo := undone.m.redo} && undone.m.doc.definition? kind == none) "Attach one Undo restores graph and attribution"
  let redone ← play undone "<c-s-z>"
  check (sameSnapshot redone.m attached.m) "Attach Redo restores exact readonly source"
  let adding ← play redone "<enter> Stop <enter>"
  let some item := adding.m.selection.map (·.path.dropLast) | throw (IO.userError "No imported instance")
  check (adding.m.at? item == some (Value.ofKind kind []) && adding.m.selection.map (·.path) == some (item ++ [.key gear]))
    s!"Imported static kind instantiates with its live first projected part: {text adding}"
  let gearFilled ← play adding r#"[ "Radio <enter> <c-u>"#
  let point ← placedMarkPoint gearFilled (fun mark => mark.stop?.any (fun o => o.path == item ++ [.key minutes] && o.kind == .hole))
  let filled ← play gearFilled (tap point ++ r#" 45 <tab> "Overlook <enter>"#)
  check (filled.m.at? (item ++ [.key gear]) == some (Value.listOf [.text "Radio"]) &&
    filled.m.at? (item ++ [.key minutes]) == some (.u64 45) && filled.m.at? (item ++ [.key stop]) == some (.text "Overlook") &&
    (text filled).contains "gear:" && filled.m.doc.definition? kind == none && !filled.m.can .createProjectionStarter)
    "Library projection reads and edits actual consumer parts without copying definitions"
  snap "03-consumer-projection" filled
  let readonly ← play filled "<c-s-p>"
  check (sameSnapshot readonly.m filled.m && readonly.m.focus == filled.m.focus) "Imported kind cannot be edited in the consumer"
  let rows := Graph.rows filled.m (.libraryFile sourcePath)
  check (rows.any (fun row => row.cell == some kind)) "Actual source attribution browser lists imported kind"
  let browser ← play filled "<c-l>"
  let click (w : Boxed.Window) (target : Boxed.Target) : IO Boxed.Window := do
    let some (p,room) := w.laid.roomOf target | throw (IO.userError "Expected browser target")
    play w (tap ⟨p.x + room.width.half,p.y⟩)
  let libraries ← click browser (.prompt Model.browserLibraries)
  let some nextRow := (Graph.rows libraries.m .libraries).findIdx? (fun row => match row.target with | .inspect (.libraryFile path) => path == sourcePath | _ => false) | throw (IO.userError "No library path row")
  let fileBrowser ← click libraries (.prompt (Model.browserRow + nextRow))
  let some definitionRow := (Graph.rows fileBrowser.m (.libraryFile sourcePath)).findIdx? (fun row => row.cell == some kind) | throw (IO.userError "No source row")
  let inspected ← click fileBrowser (.prompt (Model.browserRow + definitionRow))
  snap "04-readonly-source" inspected
  let inspectedKind := match inspected.m.prompt with | some (.browse b) => b.view == .definition kind [] | _ => false
  let readonlyPath := (Graph.definition? inspected.m kind).all (fun f => !inspected.m.doc.writable inspected.m.library f.path)
  check (sameDocument inspected.m.doc filled.m.doc && inspectedKind && readonlyPath &&
    (Graph.editableName? inspected.m kind).isNone)
    s!"Native library browser visits readonly original source: inspected={inspectedKind}, readonlyPath={readonlyPath}, rows={(Graph.rows inspected.m (.definition kind [])).map (·.name)}"
  let sourceOpen ← click inspected (.prompt Model.browserRow)
  check (sourceOpen.m.focus.any (fun f => f.place == ⟨.cell kind, []⟩ &&
    !sourceOpen.m.doc.writable sourceOpen.m.library f.path) && sourceOpen.m.prompt.isNone)
    "The original readonly definition itself can be visited through its actual graph reference"
  snap "04b-readonly-definition" sourceOpen
  let attempted ← play sourceOpen "<tab> <c-x> <delete>"
  check (sameSnapshot attempted.m sourceOpen.m) "Native cut/delete cannot alter the imported definition"
  let returned ← play attempted "<c-[>"
  check (returned.m.focus == filled.m.focus && sameDocument returned.m.doc filled.m.doc) "Back returns to the same consumer document"
  let clean ← choose (← play returned "<c-s>") consumerPath
  check (!clean.m.dirty && clean.m.file == some consumerPath) "Consumer saved without copying library definitions"
  let consumerBytes ← IO.FS.readFile consumerPath
  let .ok diskConsumer := GidText.load [] consumerBytes | throw (IO.userError "Consumer GID does not preserve external IDs")
  check (sameDocument diskConsumer clean.m.doc && diskConsumer.definition? kind == none &&
    (LibraryAttach.pathsFor diskConsumer Kinds.staticLibraries).toOption == some [sourcePath] && diskConsumer.libraryPaths.isEmpty) "External path only, exact consumer graph persisted"
  let rejected (w : Boxed.Window) (path : String) (reason : String) : IO Boxed.Window := do
    let failed ← attach w path
    let problem := match failed.m.prompt with | some (.path .attachLibrary _ e) => e | _ => none
    check (sameSnapshot failed.m w.m && problem.any (·.contains reason))
      s!"Attach rejection {reason}: {problem}, {text failed}"
    let canceled ← play failed "<esc>"
    check (sameSnapshot canceled.m w.m && canceled.m.libraryDraft.isNone) "Cancel failed attach retains snapshot"
    return canceled
  let clean ← rejected clean (dir.toString ++ "/./library-source.gid") "already attached"
  let clean ← rejected clean consumerPath "itself"
  let clean ← rejected clean (dir / "missing-library.gid").toString "Library"
  let copy := (dir / "duplicate-identities.gid").toString
  IO.FS.writeFile copy sourceBytes
  let clean ← rejected clean copy "already defined"
  let nested := (dir / "nested-library.gid").toString
  let .ok nestedDoc := LibraryAttach.appended saved.m.doc sourcePath | throw (IO.userError "Could not make nested test")
  IO.FS.writeFile nested (GidText.write nestedDoc saved.m.library)
  let clean ← rejected clean nested "nested library"
  let executable := (dir / "computed-library.gid").toString
  let foreign ← CellId.new
  let bad : Document := {cells := ({} : Std.ExtTreeMap CellId Value).insert foreign (Value.ofKind Kinds.lambda [])}
  IO.FS.writeFile executable (GidText.write bad Builtin.library)
  let clean ← rejected clean executable "executable or computed"
  let missingId ← CellId.new
  let bad : Document := {cells := ({} : Std.ExtTreeMap CellId Value).insert foreign (.cell missingId)}
  IO.FS.writeFile executable (GidText.write bad Builtin.library)
  let clean ← rejected clean executable "unresolved cell"
  let stale := Protocol.libraryAttached {consumer.m with openAsked := some (.attachLibrary sourcePath)}
    sourcePath (.ok (expected,exported,[{path := sourcePath, ids := exported.map Prod.fst}]))
  check (sameSnapshot stale consumer.m) "Unsolicited/stale success cannot modify another graph"
  let unrelated := {consumer.m with openAsked := some (.file "other.gid")}
  let ignored := Protocol.libraryAttached unrelated sourcePath (.ok (expected,exported,[{path := sourcePath, ids := exported.map Prod.fst}]))
  check (ignored.openAsked == unrelated.openAsked && sameSnapshot ignored unrelated)
    "Stale response cannot clear another outstanding file request"
  -- The notebook footer is ordinary editable graph metadata. Changing a
  -- path behind the loaded cache demands explicit reload, not implicit
  -- replacement when another library is chosen.
  let pathPoint ← firstTextPoint clean (.text sourcePath)
  let changedPath ← play clean (tap pathPoint ++ " <c-a> " ++ copy.replace " " " <space> " ++ " <enter>")
  check ((LibraryAttach.pathsFor changedPath.m.doc Kinds.staticLibraries).toOption == some [copy] &&
    changedPath.m.documentSources == clean.m.documentSources && changedPath.m.dirty)
    "The actual path edit changes graph metadata, not the loaded source attribution"
  let changedPath ← rejected changedPath executable "path list has changed"
  let loadedPath ← play changedPath "<c-s-e>"
  check (sameDocument loadedPath.m.doc changedPath.m.doc && loadedPath.m.dirty &&
    loadedPath.m.undo.length == changedPath.m.undo.length && loadedPath.m.documentSources.map (·.path) == [copy] &&
    (text loadedPath).contains "gear:") "Explicit reload repairs a changed path without another history step"
  let emptyAttached ← attach blank sourcePath
  check (emptyAttached.m.doc.root.any (fun r => r.kind? == some Kinds.notebook) &&
    (LibraryAttach.pathsFor emptyAttached.m.doc Kinds.staticLibraries).toOption == some [sourcePath] &&
    emptyAttached.m.doc.cells.isEmpty && emptyAttached.m.undo.length == 1)
    "Attach from a new document creates only the normal empty notebook and path"
  let emptyUndo ← play emptyAttached "<c-z>"
  check (sameDocument emptyUndo.m.doc blank.m.doc && emptyUndo.m.documentSources.isEmpty && emptyUndo.m.extraLib.val.isEmpty)
    "Empty notebook attachment undo restores an actually empty document"
  -- Change the source independently via the original editor's live graph.
  let original ← play saved "<c-s-p>"
  let point ← firstTextPoint original (.text "gear: ")
  let edited ← play original (tap point ++ " <c-a> Equipment: <space> <enter> <c-[> <c-s>")
  check (!edited.m.dirty && edited.m.doc.definition? kind != some definition) "Source edit and ordinary save"
  let refreshed ← play clean "<c-s-e>"
  check (sameDocument refreshed.m.doc clean.m.doc && refreshed.m.extraLib.val != clean.m.extraLib.val &&
    refreshed.m.documentSources == clean.m.documentSources && refreshed.m.undo.length == clean.m.undo.length &&
    refreshed.m.redo.length == clean.m.redo.length && !refreshed.m.dirty && (text refreshed).contains "Equipment:" &&
    (← IO.FS.readFile consumerPath) == consumerBytes)
    s!"Reload updates only shared readonly projection and preserves clean consumer bytes: {text refreshed}"
  snap "05-reloaded-projection" refreshed
  let updatedBytes ← IO.FS.readFile sourcePath
  IO.FS.rename sourcePath (dir / "library-source-away.gid")
  let failed ← play refreshed "<c-s-e>"
  IO.FS.rename (dir / "library-source-away.gid") sourcePath
  check (sameSnapshot failed.m refreshed.m && failed.m.prompt.isSome) "Missing reload retains full prior cache"
  let clean ← play failed "<esc>"
  let safe : Document := {cells := ({} : Std.ExtTreeMap CellId Value).insert foreign (Builtin.named "Different stable identity")}
  IO.FS.writeFile sourcePath (GidText.write safe Builtin.library)
  let failed ← play clean "<c-s-e>"
  IO.FS.writeFile sourcePath updatedBytes
  check (sameSnapshot failed.m clean.m && (match failed.m.prompt with | some (.browse b) => b.problem.any (·.contains "removed existing cell identities") | _ => false))
    "Reload rejects replaced identity sets atomically"
  let reopened ← choose (← play failed "<esc> <c-n> <c-o>") consumerPath
  check (sameDocument reopened.m.doc refreshed.m.doc && !reopened.m.dirty && reopened.m.undo.isEmpty &&
    reopened.m.documentSources == refreshed.m.documentSources && (text reopened).contains "Equipment:")
    "Ordinary Save/Open preserves path and reuses current readonly source"
  snap "06-reopened-consumer" reopened
  -- A saved static marker cannot be downgraded to the legacy reader when
  -- the source file changes after the editor closes.
  let pristine ← play reopened "<c-n>"
  let refuseOpen (message : String) : IO Unit := do
    let failed ← choose (← play pristine "<c-o>") consumerPath
    let reason := match failed.m.prompt with | some (.path .open_ _ problem) => problem | _ => none
    check (sameSnapshot failed.m pristine.m && reason.any (·.contains message))
      s!"Strict reopen should fail closed: {reason}"
  let computed : Document := { cells := ({} : Std.ExtTreeMap CellId Value).insert foreign (Value.ofKind Kinds.lambda []) }
  IO.FS.writeFile sourcePath (GidText.write computed Builtin.library)
  refuseOpen "executable or computed"
  IO.FS.writeFile sourcePath "{ malformed"
  refuseOpen "Library"
  IO.FS.writeFile sourcePath updatedBytes
  IO.FS.rename sourcePath (dir / "library-source-away.gid")
  refuseOpen "Library"
  IO.FS.rename (dir / "library-source-away.gid") sourcePath
  -- An independently declared legacy path cannot shadow a new static
  -- library (same resolved file) or its cell identities (different file).
  let withLegacy (name : String) : Document :=
    match diskConsumer.root with
    | some (.record fs) => {diskConsumer with root := some (.record (fs.set Kinds.libraries trivial (Value.listOf [.text name])))}
    | _ => diskConsumer
  IO.FS.writeFile consumerPath (GidText.write (withLegacy sourcePath) reopened.m.library)
  refuseOpen "Duplicate library path"
  IO.FS.writeFile copy updatedBytes
  IO.FS.writeFile consumerPath (GidText.write (withLegacy copy) reopened.m.library)
  refuseOpen "already defined"
  IO.FS.writeFile consumerPath consumerBytes
  IO.println "Static library attach: actual disk source authoring, cross-document live projection, readonly source browser, exact history, negative guards, reload and persistence passed"

private unsafe def checkLibraryExport (rt : Run.Runtime) (out : System.FilePath) : IO Unit := do
  let check (ok : Bool) (message : String) : IO Unit := unless ok do throw (IO.userError message)
  let clipboard ← Outside.Clipboard.inMemory
  let payload : Outside.ExportPayload := fun m kind => match kind with
    | .staticLibrary id => pure (StaticLibrary.exportPayload m id)
    | .leanSource | .portableLibrary _ => pure (.error "Not a static library export")
  let give := Outside.edits rt (← IO.mkRef {}) (← IO.mkRef []) (← IO.mkRef {})
    Outside.Files.onDisk .none clipboard payload
  let play (w : Boxed.Window) (keys : String) : IO Boxed.Window := do
    let mut w := w.sent
    for event in script keys do
      let (next, problems) ← played give w [event]
      for problem in problems ++ wrong next do throw (IO.userError s!"{keys} — {problem}")
      w := next
    return w
  let text (w : Boxed.Window) := String.intercalate "\n" (w.presented.pieces.flatMap fun p => plainOf p.fitted.placed)
  let cwd ← IO.currentDir
  let base := if out.isAbsolute then out else cwd / out
  -- Fresh-only publication remains part of repeated routine smoke, without
  -- deleting or replacing any previous evidence.
  let dir := base / ("run-" ++ (← CellId.new).hex)
  IO.FS.createDirAll dir
  let workingPath := (dir / "working-notebook.gid").toString
  let exportPath := (dir / "Stop.library.gid").toString
  let existingPath := (dir / "existing.gid").toString
  let stalePath := (dir / "stale.gid").toString
  let snap (name : String) (w : Boxed.Window) : IO Unit :=
    IO.FS.writeFile (dir / (name ++ "-scene.json")) (WebWire.resetPacket w.scene Editor.paper).compress
  let choose (w : Boxed.Window) (path : String) : IO Boxed.Window :=
    play w ("<c-a> " ++ path.replace " " " <space> " ++ " <enter>")
  let click (w : Boxed.Window) (target : Boxed.Target) : IO Boxed.Window := do
    let some (p,room) := w.laid.roomOf target | throw (IO.userError "Missing actual export/menu/browser control")
    let at_ : Point := ⟨p.x+room.width.half,p.y⟩
    check (w.laid.targetAt at_ == some target) "Export pointer hit unintended target"
    play w (tap at_)
  let sameSnapshot (a b : Model) :=
    sameDocument a.doc b.doc && a.extraLib.val == b.extraLib.val &&
    a.documentSources == b.documentSources && a.layouts.val == b.layouts.val &&
    a.projectionErrors.val == b.projectionErrors.val && a.results == b.results &&
    a.folds == b.folds && a.selection == b.selection && a.focus == b.focus &&
    a.undo.length == b.undo.length && a.redo.length == b.redo.length &&
    a.dirty == b.dirty && a.stepsFromSave == b.stepsFromSave &&
    a.file == b.file && a.documentRevision == b.documentRevision
  let blank := (← Outside.given give (unseen {nativeLibraries := true,nativeExport := true})).1.sent
  let raw ← play blank (r#"%1100,760 <tab> <enter> "Trail <space> survey <enter> <enter> { "# ++
    r#"stop <enter> "Creek <space> crossing <enter> <enter> minutes <enter> 30 <enter> "# ++
    r#"<enter> gear <enter> [ "Tripod <enter> <enter> "Tape <enter> <c-u> <c-u>"#)
  let authored ← play raw "<c-s-d> Stop <enter> <c-s-r>"
  let some first := authored.m.selection.map (·.path) | throw (IO.userError "No first instance")
  let some id := (authored.m.at? first).bind Value.kind? | throw (IO.userError "No authored local kind")
  let some definition := authored.m.doc.definition? id | throw (IO.userError "No authored definition")
  let some (.list fields) := definition.field? Kinds.fields | throw (IO.userError "No declared fields")
  let [.cell gear,.cell minutes,.cell stop] := fields.toList.map Prod.snd | throw (IO.userError "No declared field identities")
  check (!authored.m.can .exportLibrary) "Do not silently infer a kind from a selected inline instance"
  let saved ← choose (← play authored "<c-s>") workingPath
  let workingBytes ← IO.FS.readFile workingPath
  check (!saved.m.dirty && saved.m.file == some workingPath) "Original working notebook saved"
  let working ← play saved (r#"<enter> ( <c-enter> { note <enter> "Unrelated <space> private <enter> <c-u> <c-u>"#)
  let some unrelatedPath := working.m.selection.map (·.path) | throw (IO.userError "Unrelated authored reference missing")
  let some (.cell unrelatedId) := working.m.at? unrelatedPath | throw (IO.userError "Expected actual unrelated local definition")
  check ((working.m.doc.definition? unrelatedId).isSome && working.m.doc.definition? id == some definition &&
    working.m.dirty && working.m.doc.cells.size > 4)
    s!"Independent authored local data remains in working notebook: {text working}"
  snap "01-working-notebook" working
  let point ← firstTextPoint working (.text "Creek crossing")
  let focused ← play working (tap point ++ " <c-s-p>")
  check (focused.m.focus.any (·.place == ⟨.cell id, []⟩) &&
    StaticLibrary.target? focused.m == some id && focused.m.can .exportLibrary)
    "Navigate to the real local kind before exporting its definition"
  snap "02-definition" focused

  -- Actual File menu action names the selected definition and captures
  -- exact current graph revision before the user gives a destination.
  let menu ← play focused "<f10>"
  let some row := (Menu.all.head?.map (·.commands)).getD [] |>.findIdx? (· == .exportLibrary)
    | throw (IO.userError "Export library menu command missing")
  let request ← click menu (.menu (Menu.entryTag + row))
  check (match request.m.prompt with
    | some (.path (.export_ (.staticLibrary cell) rev) field _) =>
      cell == id && rev == focused.m.documentRevision && field.text.endsWith "Stop.library.gid"
    | _ => false) "Export File action captures stable definition and exact graph revision"
  snap "03-export-path" request
  let exported ← choose request exportPath
  check (sameSnapshot exported.m focused.m && exported.m.prompt.isNone && exported.m.exportAsked.isNone &&
    (← IO.FS.readFile workingPath) == workingBytes) "Export never changes active graph, file, history, dirty state, projection cache or working bytes"
  let bytes ← IO.FS.readFile exportPath
  let .ok extracted := GidText.load [] bytes | throw (IO.userError "Exported standalone GID not readable with stable explicit IDs")
  check (extracted.root.isNone && extracted.cells.size == 4 &&
    [id,gear,minutes,stop].all (fun c => extracted.definition? c == working.m.doc.definition? c) &&
    extracted.definition? unrelatedId == none && (LibraryAttach.validate extracted).isOk)
    "Export rootless GID contains exactly original kind, three field IDs and the layout, not instances or unrelated definitions"
  snap "04-exported-definition-unchanged" exported

  IO.FS.writeFile existingPath "do not clobber"
  let refuse (w : Boxed.Window) (path reason : String) : IO Boxed.Window := do
    let refused ← choose (← play w "<c-s-w>") path
    let error := match refused.m.prompt with | some (.path (.export_ (.staticLibrary _) _) _ e) => e | _ => none
    check (sameSnapshot refused.m w.m && error.any (·.contains reason))
      s!"Expected fresh-only export refusal ({reason}): {error}"
    let canceled ← play refused "<esc>"
    check (sameSnapshot canceled.m w.m && canceled.m.prompt.isNone) "Cancel export failure retains active graph"
    return canceled
  let exported ← refuse exported existingPath "already exists"
  check ((← IO.FS.readFile existingPath) == "do not clobber") "Existing destination bytes never overwritten"
  let exported ← refuse exported exportPath "already exists"
  check ((← IO.FS.readFile exportPath) == bytes) "The exported file itself is never silently replaced"
  let exported ← refuse exported workingPath "not the active document"
  check ((← IO.FS.readFile workingPath) == workingBytes) "Active working file cannot become export destination"
  let pending ← play exported "<c-s-w>"
  let some (.path (.export_ (.staticLibrary target) rev) _ _) := pending.m.prompt
    | throw (IO.userError "Pending exact export request missing")
  let some focus := pending.m.focus | throw (IO.userError "No local definition focus")
  let some changed := pending.m.write [.set (focus.path ++ [.key Kinds.name]) (.text "Changed after request")]
    | throw (IO.userError "Cannot stage exact stale revision test")
  let (refused,_) ← Outside.syncPass Outside.Files.onDisk .none clipboard
    {changed with exportAsked := some ⟨.staticLibrary target,rev,stalePath⟩} payload
  check (! (← (System.FilePath.mk stalePath).pathExists) && sameDocument refused.doc changed.doc &&
    refused.documentRevision == changed.documentRevision &&
    (match refused.prompt with | some (.path (.export_ _ _) _ e) => e.any (·.contains "document changed") | _ => false))
    "Stale captured revision cannot export a later graph or create the requested file"
  let returned ← play exported "<c-[> <c-s>"
  check (!returned.m.dirty && returned.m.file == some workingPath &&
    returned.m.doc.definition? unrelatedId == working.m.doc.definition? unrelatedId)
    "Unused working definition remains ordinary authored notebook data"

  let consumer ← play returned (r#"<c-n> <tab> <enter> "Trip <space> plan <enter>"#)
  let attached ← choose (← play consumer "<c-s-a>") exportPath
  let adding ← play attached "<enter> Stop <enter>"
  let some item := adding.m.selection.map (·.path.dropLast) | throw (IO.userError "No actual imported instance")
  check (adding.m.at? item == some (Value.ofKind id []) &&
    adding.m.selection.map (·.path) == some (item ++ [.key gear]))
    "Fresh consumer instantiates the same stable kind and live fields"
  let gearFilled ← play adding r#"[ "Radio <enter> <c-u>"#
  let point ← placedMarkPoint gearFilled (fun mark => mark.stop?.any (fun o => o.path == item ++ [.key minutes] && o.kind == .hole))
  let filled ← play gearFilled (tap point ++ r#" 45 <tab> "Overlook <enter>"#)
  check (filled.m.at? (item ++ [.key gear]) == some (Value.listOf [.text "Radio"]) &&
    filled.m.at? (item ++ [.key minutes]) == some (.u64 45) &&
    filled.m.at? (item ++ [.key stop]) == some (.text "Overlook") &&
    filled.m.doc.definition? id == none && (text filled).contains "gear:" &&
    !(filled.m.extraLib.val.any (·.1 == unrelatedId)))
    "Exported projection works through real graph parts, with no unrelated source definitions copied"
  snap "05-consumer" filled

  let browser ← play filled "<c-l>"
  let libraries ← click browser (.prompt Model.browserLibraries)
  let some libRow := (Graph.rows libraries.m .libraries).findIdx? (fun row =>
    match row.target with | .inspect (.libraryFile path) => path == exportPath | _ => false)
    | throw (IO.userError "Exported library source row absent")
  let lib ← click libraries (.prompt (Model.browserRow+libRow))
  let some kindRow := (Graph.rows lib.m (.libraryFile exportPath)).findIdx? (fun row => row.cell == some id)
    | throw (IO.userError "Exported definition row absent")
  let inspected ← click lib (.prompt (Model.browserRow+kindRow))
  let readonly ← click inspected (.prompt Model.browserRow)
  check (readonly.m.focus.any (·.place == ⟨.cell id,[]⟩) && !readonly.m.can .exportLibrary) "Readonly imported definition cannot be re-exported as local authority"
  let unchanged ← play readonly "<c-s-w>"
  check (sameSnapshot unchanged.m readonly.m && unchanged.m.prompt.isNone) "Readonly native export shortcut is inert"
  let returned ← play unchanged "<c-[>"
  -- Actual local definition in a consuming notebook may export, but
  -- never to its attached library path, even if that file went missing.
  let localDef ← play returned (r#"<c-u> <enter> ( <c-enter> "Local <space> note <enter> <c-u>"#)
  check ((StaticLibrary.target? localDef.m).isSome && localDef.m.can .exportLibrary) s!"Local consumer definition missing: {text localDef}"
  let away := dir / "library-away.gid"
  IO.FS.rename exportPath away
  let refused ← refuse localDef exportPath "not the active document"
  let absent ← System.FilePath.pathExists exportPath
  IO.FS.rename away exportPath
  check (!absent && sameSnapshot refused.m localDef.m && (← IO.FS.readFile exportPath) == bytes)
    "Fresh-only writer still must not recreate a missing attached library path"
  let declaredOnlyPath := (dir / "not-yet-loaded.gid").toString
  let .ok declaredOnlyDoc := LibraryAttach.appended working.m.doc declaredOnlyPath |
    throw (IO.userError "Expected declared-only static path fixture")
  let declaredOnly : Model := {doc := declaredOnlyDoc,nativeLibraries := true,nativeExport := true}
  check ((← Outside.exportPathProblem declaredOnly ⟨.staticLibrary id,declaredOnly.documentRevision,declaredOnlyPath⟩).isSome &&
    declaredOnly.documentSources.isEmpty && !(← (System.FilePath.mk declaredOnlyPath).pathExists))
    "Protect a declared static path even before anything was loaded from it"
  IO.println s!"Static library export: exact selected local definition closure, actual fresh disk File action, readonly/history/cache, no-clobber/stale/protected paths, native reuse all passed ({dir})"



/-- Real ordinary native file events and separate editor instances.
The source is the specific local marked kind authored earlier in this
same replay; the consumer starts empty and creates two genuine instances.
No host library or source metadata is injected into either editor. -/
private unsafe def checkPortableCrossDocument (rt : Run.Runtime) (marked : Boxed.Window)
    (id functionId minutes : CellId) (first : Path) (steps : TreePath)
    (out : Option System.FilePath) : IO Unit := do
  let check (ok : Bool) (message : String) : IO Unit := unless ok do throw (IO.userError message)
  let makeHost : IO Outside.Effects := do
    let clipboard ← Outside.Clipboard.inMemory
    return Outside.edits rt (← IO.mkRef {}) (← IO.mkRef []) (← IO.mkRef {})
      Outside.Files.onDisk .none clipboard NativeExport.payload
  let sourceHost ← makeHost
  let consumerHost ← makeHost
  let play (give : Outside.Effects) (w : Boxed.Window) (keys : String) : IO Boxed.Window := do
    let mut w := w.sent
    for event in script keys do
      let (next, problems) ← played give w [event]
      for problem in problems ++ wrong next do throw (IO.userError s!"{keys} — {problem}")
      w := next
    return w
  let text (w : Boxed.Window) := String.intercalate "\n" (w.presented.pieces.flatMap fun p => plainOf p.fitted.placed)
  let choose (give : Outside.Effects) (w : Boxed.Window) (path : String) : IO Boxed.Window :=
    play give w ("<c-a> " ++ path.replace " " " <space> " ++ " <enter>")
  let sameSnapshot (a b : Model) := sameDocument a.doc b.doc && a.extraLib.val == b.extraLib.val &&
    a.documentSources == b.documentSources && a.undo.length == b.undo.length &&
    a.redo.length == b.redo.length && a.dirty == b.dirty && a.file == b.file &&
    a.documentRevision == b.documentRevision && a.reviewRevision == b.reviewRevision
  let cwd ← IO.currentDir
  let base := out.getD ".lake/build/portable-crossdoc"
  let dir := (if base.isAbsolute then base else cwd / base) / ("run-" ++ (← CellId.new).hex)
  IO.FS.createDirAll dir
  let sourcePath := (dir / "Stop.portable.gid").toString
  let consumerPath := (dir / "Trip.gid").toString
  let renamedPath := (dir / "renamed.gid").toString
  let oversize := (dir / "oversize.portable.gid").toString
  let invalidUTF8 := (dir / "bad-utf8.portable.gid").toString
  let staticPath := (dir / "companion.library.gid").toString
  let ordinaryAlias := (dir / "ordinary-alias.gid").toString
  let portableAlias := (dir / "portable-alias.portable.gid").toString
  let nestedPath := (dir / "nested-reserved.gid").toString
  let legacyPath := (dir / "historical-evaluation.gid").toString
  let link (target alias : String) : IO Unit := do
    let result ← IO.Process.output {cmd := "ln", args := #["-s",target,alias]}
    check (result.exitCode == 0) s!"Could not create isolated file alias: {result.stderr}"

  -- The real host has both file capabilities. Carry the exact authored
  -- local graph and selection into a new on-disk editor, not a new fixture.
  let working := marked.edited ({marked.m with nativeLibraries := true,nativeExport := true} : Model).emitted
  let input ← firstTextPoint working (.u64 30) (· == first ++ [.key minutes])
  let focused ← play sourceHost working (tap input ++ " <c-s-p>")
  check (focused.m.focus.any (·.place == ⟨.cell id,[]⟩) &&
    StaticLibrary.target? focused.m == some id && focused.m.can .exportLibrary)
    "Portable export requires the actual authored local kind selection"
  let request ← play sourceHost focused "<c-s-w>"
  check (match request.m.prompt with
    | some (.path (.export_ (.portableLibrary kind) rev) field _) =>
      kind == id && rev == focused.m.documentRevision && field.text.endsWith "Stop.portable.gid"
    | _ => false) "The visible export action chooses the bounded source file policy"
  let exported ← choose sourceHost request sourcePath
  check (sameSnapshot exported.m focused.m && exported.m.prompt.isNone &&
    exported.m.currentLayouts.val == focused.m.currentLayouts.val)
    "Exclusive portable export never changes the active working graph or answers"
  let sourceBytes ← IO.FS.readFile sourcePath
  let .ok accepted := PortableLibrary.validateBytes sourceBytes.toUTF8 |
    throw (IO.userError "Actual native export did not produce a valid portable file")
  check (accepted.kind == id && accepted.cells.all (fun (c,v) => marked.m.doc.definition? c == some v))
    "The actual exported source retains exact authored cell identities"
  IO.println "Portable phase 4B actual native export passed"

  let bounded ← Outside.Files.onDisk.readBounded sourcePath PortableIntake.maxFileBytes
  check ((match bounded with | .ok bytes => bytes == sourceBytes.toUTF8 | .error _ => false)) "Actual bounded on-disk reader returns exact allowed bytes"
  IO.FS.writeBinFile oversize (ByteArray.mk (Array.replicate (PortableIntake.maxFileBytes+1) 0))
  IO.FS.writeBinFile invalidUTF8 (ByteArray.mk #[0xff])
  IO.FS.writeFile renamedPath sourceBytes
  link sourcePath ordinaryAlias
  link renamedPath portableAlias
  let large ← Outside.Files.onDisk.readBounded oversize PortableIntake.maxFileBytes
  let bad ← Outside.readSaved Outside.Files.onDisk invalidUTF8 []
  let renamed ← Outside.readSaved Outside.Files.onDisk renamedPath []
  let aliased ← Outside.readSaved Outside.Files.onDisk ordinaryAlias []
  let downgraded ← Outside.readSaved Outside.Files.onDisk portableAlias []
  check (!large.isOk && !bad.isOk && !renamed.isOk && !aliased.isOk && !downgraded.isOk)
    "Actual bounded reader rejects oversize/invalid bytes and renamed descriptor cannot enter ordinary Open"
  let oldRead ← IO.mkRef (0 : Nat)
  let noFallback : Outside.Files := {Outside.Files.onDisk with
    read := fun _ => do oldRead.modify (·+1); return .error "Unbounded read sentinel"
    readBounded := fun _ _ => pure (.error "Bounded reader refused")}
  let blocked ← Outside.readSaved noFallback sourcePath []
  check (!blocked.isOk && (← oldRead.get) == 0) "A real portable Open cannot fall back to the ordinary reader"
  let old ← Outside.loadLibraries Outside.Files.onDisk "" [sourcePath,renamedPath,ordinaryAlias]
  check (old.cells.isEmpty && old.sources.isEmpty && old.portableProblem.isSome)
    "Legacy paths cannot silently install marked portable source, even after renaming"
  let nestedId ← CellId.new
  let otherRef : PortableOwnership.Reference := ⟨sourcePath,id⟩
  for reserved in [PortableOwnership.descriptor id, otherRef.value,
      Value.ofKind Kinds.notebook [(Kinds.projectionProfile,.text "malformed")]] do
    let wrapped : Document := {cells := ({} : Std.ExtTreeMap CellId Value).insert nestedId (Value.listOf [reserved])}
    IO.FS.writeFile nestedPath (GidText.writeCompactIds wrapped)
    let legacy ← Outside.loadLibraries Outside.Files.onDisk "" [nestedPath]
    check (legacy.cells.isEmpty && legacy.sources.isEmpty && legacy.portableProblem.isSome)
      "Legacy loader refuses nested exact reserved portable schema, including malformed explicit mark"
  let historicalValue := Value.ofKind Kinds.evaluation [(Kinds.expression,.u64 17)]
  let historical : Document := {cells := ({} : Std.ExtTreeMap CellId Value).insert nestedId historicalValue}
  IO.FS.writeFile legacyPath (GidText.writeCompactIds historical)
  let allowedLegacy ← Outside.loadLibraries Outside.Files.onDisk "" [legacyPath]
  check (allowedLegacy.cells == Library.ofDocument historical && allowedLegacy.portableProblem.isNone)
    "Historical ordinary executable legacy data semantics remain unchanged"
  let nulRef : PortableOwnership.Reference := ⟨sourcePath ++ "\x00.portable.gid",id⟩
  let nulRead ← Outside.Files.onDisk.readBounded nulRef.path PortableIntake.maxFileBytes
  check (!(PortableOwnership.Reference.read nulRef.value).isOk && !nulRead.isOk)
    "Portable reference and actual file read refuse NUL-bearing paths"
  IO.println "Portable phase 4B bounded actual disk intake and legacy downgrade refusals passed"

  let blank := (← Outside.given consumerHost (unseen {nativeLibraries := true,nativeExport := true} 1500)).1.sent
  let consumer ← play consumerHost blank (r#"%1500,950 <tab> <enter> "Trip <space> plan <enter>"#)
  let attached ← choose consumerHost (← play consumerHost consumer "<c-s-a>") sourcePath
  let .ok refs := PortableOwnership.references attached.m.doc |
    throw (IO.userError "Consumer lacks exact persisted portable reference")
  let [ref] := refs | throw (IO.userError "Consumer should have one portable reference")
  let [source] := attached.m.documentSources | throw (IO.userError "Missing exact host source attribution")
  let some binding := source.portable | throw (IO.userError "Missing validated source capsule")
  check (ref.path == sourcePath && ref.kind == id && binding.reference == ref &&
    binding.source.cells == accepted.cells && source.ids == accepted.cells.map Prod.fst &&
    attached.m.doc.cells.toList == consumer.m.doc.cells.toList &&
    attached.m.doc.definition? id == none && attached.m.undo.length == consumer.m.undo.length+1)
    "Actual attach adds only the declared reference and exact readonly source capsule"
  let undone ← play consumerHost attached "<c-z>"
  check (sameDocument undone.m.doc consumer.m.doc && undone.m.documentSources.isEmpty &&
    undone.m.extraLib.val == consumer.m.extraLib.val) "Attach Undo removes both reference and immutable host source"
  let redone ← play consumerHost undone "<c-s-z>"
  check (sameDocument redone.m.doc attached.m.doc && redone.m.documentSources == attached.m.documentSources &&
    redone.m.extraLib.val == attached.m.extraLib.val) "Attach Redo restores exact provenance and graph"

  let creating ← play consumerHost redone "<enter> Stop <enter>"
  let some item := creating.m.selection.map (·.path.dropLast) | throw (IO.userError "No imported Stop instance")
  check ((creating.m.at? item).bind Value.kind? == some id)
    s!"Actual generic picker constructs the exact imported kind: {text creating}"
  let minutePath := item ++ [.key minutes]
  let at_ ← placedMarkPoint creating (fun mark => mark.stop?.any (fun o =>
    o.path == minutePath && o.kind == .hole))
  let filled ← play consumerHost creating (tap at_ ++ " 30 <enter>")
  check (filled.m.at? minutePath == some (.u64 30) && filled.m.doc.definition? id == none)
    "Actual projected field uses the consumer-local minutes value"
  let lifted ← play consumerHost filled "<c-u>"
  check (lifted.m.selection.any (·.path == item)) "Select actual whole consumer instance for copy"
  let copied ← play consumerHost lifted "<c-c> <enter> <c-v>"
  let some peer := copied.m.selection.map (·.path) | throw (IO.userError "No second consumer record")
  check (peer != item && copied.m.at? peer == copied.m.at? item)
    "Actual ordinary copy creates independent record occurrence without cloning source"
  let peerPoint ← firstTextPoint copied (.u64 30) (· == peer ++ [.key minutes])
  let edited ← play consumerHost copied (tap peerPoint ++ " <c-a> 45 <enter>")
  let expect (n : Nat) := Progred.Prelude.column [
    Progred.Prelude.part minutes.hex, Progred.Prelude.faint "Total including 5 min buffer",
    Progred.Prelude.words (toString n)]
  let answers (w : Boxed.Window) (a b : Nat) : IO Unit := do
    let some left := w.m.at? item | throw (IO.userError "Consumer first record missing")
    let some right := w.m.at? peer | throw (IO.userError "Consumer second record missing")
    let answer (record : Value) (n : Nat) := w.m.currentLayouts.val.any fun
      | .portable owner _ data result d r =>
        owner == id && data == record && result == expect n &&
          d == w.m.documentRevision && r == w.m.reviewRevision
      | _ => false
    check (answer left a && answer right b &&
      !w.m.currentLayouts.val.any (· matches .computed ..) && w.m.currentProjectionErrors.val.isEmpty &&
      (text w).contains (toString a) && (text w).contains (toString b))
      s!"Exact independent bounded imported answers {a}/{b}, current revision; no native fallback"
  answers edited 35 50
  check (edited.m.at? minutePath == some (.u64 30) &&
    edited.m.at? (peer ++ [.key minutes]) == some (.u64 45) &&
    edited.m.doc.definition? id == none && edited.m.documentSources == attached.m.documentSources)
    "Physical edit changes only peer consumer data and never an imported definition"
  let readonly ← play consumerHost edited "<c-s-p>"
  check (sameSnapshot readonly.m edited.m && readonly.m.focus == edited.m.focus)
    "Imported kind is not locally editable"
  let clean ← choose consumerHost (← play consumerHost readonly "<c-s>") consumerPath
  check (!clean.m.dirty && clean.m.file == some consumerPath &&
    (PortableOwnership.references clean.m.doc).isOk)
    "Consumer Save persists reference, not imported cells"
  let savedText ← IO.FS.readFile consumerPath
  let .ok savedDoc := GidText.load [] savedText | throw (IO.userError "Consumer source IDs must survive Save")
  check (sameDocument savedDoc clean.m.doc && savedDoc.definition? id == none)
    "Ordinary GID stores consumer-owned graph and exact reference only"
  let forbidden ← choose consumerHost (← play consumerHost clean "<c-s-s>") ordinaryAlias
  check (sameSnapshot forbidden.m clean.m && (← IO.FS.readFile sourcePath) == sourceBytes &&
    (match forbidden.m.prompt with | some (.path .save _ problem) => problem.isSome | _ => false))
    "Ordinary consumer Save As through an actual alias cannot overwrite the portable source"
  let clean ← play consumerHost forbidden "<esc>"
  let some (.record rootFields) := clean.m.doc.root |
    throw (IO.userError "Actual mixed consumer root missing")
  let overloaded := {clean.m.doc with root := some (.record
    (rootFields.set Kinds.staticLibraries trivial (Value.listOf (List.replicate 16 (.text staticPath)))))}
  let pathChecks ← IO.mkRef (0 : Nat)
  let noPathWork : Outside.Files := {Outside.Files.onDisk with
    canonical := fun _ => do pathChecks.modify (·+1); return .error "Canonicalization sentinel"
    read := fun _ => do pathChecks.modify (·+1); return .error "Read sentinel"
    readBounded := fun _ _ => do pathChecks.modify (·+1); return .error "Bounded read sentinel"}
  let overflow ← Outside.loadDocumentLibraries noPathWork consumerPath overloaded []
  check ((match overflow with | .error reason => reason.contains "file count" | .ok _ => false) &&
    (← pathChecks.get) == 0)
    "Actual portable consumer plus 16 static declarations exceeds joint host cap before any canonicalization or read"
  let selectedReads ← IO.mkRef (0 : Nat)
  let changingSelected : Outside.Files := {Outside.Files.onDisk with read := fun path => do
    let result ← Outside.Files.onDisk.read path
    if path == consumerPath then
      let n ← selectedReads.modifyGet fun n => (n,n+1)
      if n > 0 then return result.map (· ++ " ")
    return result}
  let selectedRace ← Outside.readSaved changingSelected consumerPath [] false
  check (!selectedRace.isOk && (← selectedReads.get) == 2)
    "Synchronous portable consumer Open repeats exact selected bytes and refuses even whitespace changes"
  let sourceReads ← IO.mkRef (0 : Nat)
  let changingSource : Outside.Files := {Outside.Files.onDisk with readBounded := fun path limit => do
    let result ← Outside.Files.onDisk.readBounded path limit
    if path == sourcePath then
      let n ← sourceReads.modifyGet fun n => (n,n+1)
      if n > 0 then return result.map (· ++ ByteArray.mk #[32])
    return result}
  let sourceRace ← Outside.readSaved changingSource consumerPath [] false
  check (!sourceRace.isOk && (← sourceReads.get) == 2)
    "Portable source exact repeated bounded bytes refuse a changed snapshot before Open installs it"
  IO.println "Portable phase 4B actual two-document attach, independent physical edit, readonly source and consumer Save passed"

  let scope := PortableOwnership.classifyWithSources clean.m.doc clean.m.library [binding]
  check (scope.problem.isNone && scope.owns id && scope.owns functionId &&
    !(scope.nativeLookup functionId).isOk && !Outside.nativePickerAllowed clean.m minutePath)
    "Imported capsule source stays out of ordinary compiler and picker"
  let forged := {clean.m.doc with cells := clean.m.doc.cells.insert functionId (.u64 7)}
  check ((PortableOwnership.classifyWithSources forged clean.m.library [binding]).problem.isSome &&
    (PortableOwnership.classifyWithSources clean.m.doc clean.m.library []).problem.isSome &&
    (PortableOwnership.classifyWithSources clean.m.doc ((functionId,.u64 9)::clean.m.library) [binding]).problem.isSome)
    "Local shadow, missing metadata and conflicting installed cell all refuse native execution"
  let some (.list refItems) := clean.m.doc.root.bind (·.field? Kinds.portableLibraries) |
    throw (IO.userError "Actual consumer reference occurrence missing")
  let some (refPosition,_) := refItems.toList.head? |
    throw (IO.userError "Actual consumer reference position missing")
  let some altered := clean.m.doc.set [.key Kinds.portableLibraries,.element refPosition,
    .key Kinds.portableLibraryPath] (.text (dir / "other.portable.gid").toString) |
    throw (IO.userError "Exact changed reference graph missing")
  check ((PortableOwnership.classifyWithSources altered clean.m.library [binding]).problem.isSome)
    "An ordinary graph edit of the persisted reference cannot forge installed source authority"
  let directId ← CellId.new
  let aliasId ← CellId.new
  let indirectId ← CellId.new
  let ordinaryId ← CellId.new
  let evaluation (expr : Value) := Value.ofKind Kinds.evaluation [(Kinds.expression,expr)]
  let evalCells := clean.m.doc.cells.insert directId (evaluation (.cell functionId))
  let evalCells := evalCells.insert aliasId (.cell functionId)
  let evalCells := evalCells.insert indirectId (evaluation (.cell aliasId))
  let evalCells := evalCells.insert ordinaryId (evaluation (.u64 17))
  let evaluationDoc := {clean.m.doc with cells := evalCells}
  let evaluationModel := clean.m.opened evaluationDoc clean.m.file
    (clean.m.extraLib.val.drop clean.m.sessionLib.length) clean.m.documentSources
  let outcomes ← Outside.evaluate rt (← IO.mkRef []) evaluationModel
  let refused (expr : Value) := outcomes.any fun
    | (v,.failed reason _) => v == expr && reason.contains "portable-owned cell"
    | _ => false
  check (refused (.cell functionId) && refused (.cell aliasId) &&
    outcomes.any (fun (v,o) => v == .u64 17 && (o matches .value ..)))
    "Actual same attached consumer's direct/indirect ordinary eval of imported source fails exact ownership guard; unrelated native evaluation succeeds"
  let nativeSentinel := {rt with prelude := false}
  let calls ← IO.mkRef (0 : Nat)
  let run : Evaluation.Request → IO Outside.LayerAnswer := fun _ => do
    calls.modify (·+1)
    return .error [⟨0,"Unexpected imported native layer"⟩]
  let (now,later) := (Outside.jobs clean.m).partition (!·.deferred)
  let (actual,errs) ← Outside.project nativeSentinel run (← IO.mkRef {}) clean.m now later (fun _ _ => pure ())
  check (actual == clean.m.currentLayouts.val && errs.isEmpty && (← calls.get) == 0 &&
    now.any (fun j => match j with | .portable owner => owner == id | _ => false) &&
    !now.any (· matches .function ..) && later.isEmpty)
    "Actual consumer scheduler is bounded with a new Prelude-disabled runtime and no native layer call"

  let staticId ← CellId.new
  let staticDoc : Document := {cells := ({} : Std.ExtTreeMap CellId Value).insert staticId (.text "Companion")}
  check ((LibraryAttach.validate staticDoc).isOk) "Disjoint data-only companion fixture"
  IO.FS.writeFile staticPath (GidText.writeCompactIds staticDoc)
  let mixed ← choose consumerHost (← play consumerHost clean "<c-s-a>") staticPath
  check (mixed.m.documentSources.length == 2 && mixed.m.doc.definition? staticId == none &&
    mixed.m.doc.lookup? mixed.m.library staticId == some (.text "Companion") &&
    mixed.m.documentSources.any (fun s => s.portable == some binding))
    "Actual static attachment after portable source retains disjoint exact provenance"
  answers mixed 35 50
  let backFromMixed ← play consumerHost mixed "<c-z>"
  check (sameDocument backFromMixed.m.doc clean.m.doc &&
    backFromMixed.m.documentSources == clean.m.documentSources &&
    backFromMixed.m.extraLib.val == clean.m.extraLib.val)
    "Mixed attachment Undo restores exact previous portable snapshot"

  IO.println "Portable phase 4B exact imported provenance, native refusal and mixed static/portable attachment passed"

  -- Open the exported descriptor in an independent ordinary native editor.
  -- Its source remains inert even with a valid checked projection body.
  let authorBlank := (← Outside.given sourceHost (unseen {nativeLibraries := true,nativeExport := true} 1500)).1.sent
  let sourceOpen ← choose sourceHost (← play sourceHost authorBlank "<c-o>") sourcePath
  check (sourceOpen.m.sourceOnly && sourceOpen.m.file == some sourcePath && sourceOpen.m.portableActive &&
    sourceOpen.m.currentLayouts.val.isEmpty && (Outside.jobs sourceOpen.m).isEmpty &&
    !sourceOpen.m.can .attachLibrary && !Outside.nativePickerAllowed sourceOpen.m [])
    "Native source-only Open is inert; no document or launch mode selection"
  let unmarked : Document := {root := some (Value.ofKind Kinds.evaluation [(Kinds.expression,.u64 999)])}
  let editedEnvelope := sourceOpen.m.opened unmarked (some sourcePath)
  let inert ← Outside.evaluate rt (← IO.mkRef []) editedEnvelope
  check (editedEnvelope.sourceOnly && inert.isEmpty && (Outside.jobs editedEnvelope).isEmpty &&
    !Outside.nativePickerAllowed editedEnvelope [])
    "Exact source-file policy stays inert even with a completely removed descriptor/profile and an ordinary evaluation"
  let compilerMarked : Document := {root := some (Value.ofKind Kinds.notebook [
    (LeanData.compilerGraphVersionField,.text "Lean4.34/EditorSyntax2")])}
  let spoofed := {(sourceOpen.m.opened compilerMarked (some sourcePath)) with
    nativeAppend := true,nativeCheck := true,nativeEquationSwap := true,nativeExport := true}
  let spoofedExport ← NativeExport.payload spoofed .leanSource
  check (LeanData.isAuthoritative spoofed.doc && spoofed.sourceOnly && !spoofed.canAppendNat &&
    !spoofed.can .checkLean && !spoofed.can .exportLean && !spoofedExport.isOk)
    "A compiler schema edited into a source-only draft cannot enable trusted append, check or export"
  let descriptorRef := [.key Kinds.portableLibraryRoot]
  let rootPoint ← placedMarkPoint sourceOpen (fun mark => mark.stop?.any (fun o =>
    (o.path == descriptorRef && o.cell == some id) ||
    o.path == descriptorRef ++ [.follow,.key Kinds.name]))
  let selectedKind ← play sourceHost sourceOpen (tap rootPoint)
  check (selectedKind.m.selectedCell == some id && selectedKind.m.can .goDefinition)
    "The visible descriptor root references the exact editable source kind"
  let openedKind ← play sourceHost selectedKind "<c-g>"
  let some kindFocus := openedKind.m.focus | throw (IO.userError "Source kind focus missing")
  check (kindFocus.place == ⟨.cell id,[]⟩ && openedKind.m.doc.writable openedKind.m.library kindFocus.path)
    "Normal native Go to Definition reaches the actual local source"
  let proj := kindFocus.path ++ [.key Kinds.projection]
  let some (.cell fn) := openedKind.m.at? proj | throw (IO.userError "Source projection reference missing")
  check (fn == functionId) "Exact originally authored projection helper"
  let fnPoint ← placedMarkPoint openedKind (fun mark => mark.stop?.any (fun o =>
    (o.path == proj && o.cell == some functionId) ||
    o.path == proj ++ [.follow,.key Kinds.name]))
  let selectedFn ← play sourceHost openedKind (tap fnPoint)
  check (selectedFn.m.selectedCell == some functionId && selectedFn.m.can .goDefinition)
    "Actual helper reference is selected by its graph identity"
  let openedFn ← play sourceHost selectedFn "<c-g>"
  let some functionFocus := openedFn.m.focus | throw (IO.userError "Source helper focus missing")
  let literalPath := functionFocus.path ++ steps.map (fun
    | .key key => Step.key key | .element pos => Step.element pos)
  check (openedFn.m.doc.location? literalPath == some ⟨.cell functionId,steps⟩ &&
    openedFn.m.at? literalPath == some (.u64 5))
    "Source editor visits the same exact helper occurrence authored before export"
  let literal ← firstTextPoint openedFn (.u64 5) (· == literalPath)
  let changed ← play sourceHost openedFn (tap literal ++ " <c-a> 6 <enter>")
  let some expected := (sourceOpen.m.doc.definition? functionId).bind (·.set steps (.u64 6)) |
    throw (IO.userError "Exact expected source helper change missing")
  check (changed.m.doc.definition? functionId == some expected && changed.m.doc.root == sourceOpen.m.doc.root &&
    changed.m.sourceOnly && changed.m.currentLayouts.val.isEmpty && (Outside.jobs changed.m).isEmpty)
    "Physical helper edit changes one local exact source cell and remains inert"
  let savedSource ← play sourceHost changed "<c-s>"
  check (!savedSource.m.dirty && savedSource.m.file == some sourcePath)
    "Source Save writes canonical portable graph without native evaluation"
  let updatedBytes ← IO.FS.readFile sourcePath
  let .ok updated := PortableLibrary.validateBytes updatedBytes.toUTF8 |
    throw (IO.userError "Edited source did not remain typed and canonical")
  check (updated.kind == id && updated.cells.map Prod.fst == accepted.cells.map Prod.fst &&
    updated.cells.lookup functionId == some expected)
    "Source helper update retains every original attached identity"
  let reloaded ← play consumerHost clean "<c-s-e>"
  check (sameDocument reloaded.m.doc clean.m.doc && reloaded.m.undo.length == clean.m.undo.length &&
    reloaded.m.redo.length == clean.m.redo.length && reloaded.m.dirty == clean.m.dirty &&
    reloaded.m.documentRevision == clean.m.documentRevision && reloaded.m.reviewRevision != clean.m.reviewRevision &&
    reloaded.m.documentSources != clean.m.documentSources)
    "Explicit Reload updates only accepted external snapshot and current review revision"
  answers reloaded 36 51
  IO.println "Portable phase 4B actual source Go to Definition, helper Save and consumer Reload passed"

  -- An incomplete actual source draft can be edited/saved but cannot
  -- replace a consumer's last checked immutable source snapshot.
  let changedPoint ← firstTextPoint savedSource (.u64 6) (· == literalPath)
  let sourceLocation : Location := ⟨.cell functionId,steps⟩
  let tapped ← play sourceHost savedSource (tap changedPoint)
  check (tapped.m.selection.any (fun sel => sel.path == literalPath && sel.stage == .edge) &&
    tapped.m.doc.location? literalPath == some sourceLocation &&
    tapped.m.doc.writable tapped.m.library literalPath && tapped.m.at? literalPath == some (.u64 6))
    "Physical tap selects the exact writable local source literal"
  let escaped ← play sourceHost tapped "<esc>"
  let attempted ← play sourceHost escaped "<delete>"
  check (escaped.m.selection.isNone && attempted.m.selection.isNone &&
    sameDocument attempted.m.doc savedSource.m.doc && attempted.m.at? literalPath == some (.u64 6) &&
    attempted.m.sourceOnly && (Outside.jobs attempted.m).isEmpty && attempted.m.currentResults.isEmpty)
    "Actual Escape deselects an existing line; following Delete is a verified no-write operation"
  IO.println "Portable phase 4B draft diagnostic: Escape/Delete deselects without graph write"
  let selectedAgain ← play sourceHost attempted
    (tap (← firstTextPoint attempted (.u64 6) (· == literalPath)))
  check (selectedAgain.m.selection.any (fun sel => sel.path == literalPath && sel.stage == .edge &&
    sel.editing.all (fun e => !e.picker && !(selectedAgain.m.typedIn sel e).selecting)) &&
    selectedAgain.m.doc.location? literalPath == some sourceLocation &&
    selectedAgain.m.doc.writable selectedAgain.m.library literalPath && selectedAgain.m.can .cut)
    "Ordinary Cut is offered on the exact source edge, with no text selection"
  let erase ← play sourceHost selectedAgain "<c-x>"
  let intendedErase := selectedAgain.m.doc.written sourceLocation none
  check (sameDocument erase.m.doc intendedErase && erase.m.undo.length == selectedAgain.m.undo.length+1 &&
    erase.m.at? literalPath == none && erase.m.sourceOnly &&
    (Outside.jobs erase.m).isEmpty && erase.m.currentResults.isEmpty)
    "A physical missing-helper edit removes exactly one source edge and remains inert rather than falling back"
  IO.println "Portable phase 4B draft diagnostic: exact physical Cut removes source literal with one Undo step"
  let draftSaved ← play sourceHost erase "<c-s>"
  check (!draftSaved.m.dirty && draftSaved.m.file == some sourcePath &&
    (PortableLibrary.loadSourceDraft (← IO.FS.readFile sourcePath).toUTF8).isOk &&
    !(PortableLibrary.validateBytes (← IO.FS.readFile sourcePath).toUTF8).isOk)
    "An invalid typed draft is saved/readable as source, but is not attachable"
  let failed ← play consumerHost reloaded "<c-s-e>"
  check (sameSnapshot failed.m reloaded.m && failed.m.currentLayouts.val == reloaded.m.currentLayouts.val &&
    (match failed.m.prompt with | some (.browse b) => b.problem.isSome | _ => false))
    "Failed consumer Reload leaves exact graph, accepted source, current answers and history unchanged"
  let corrected ← play sourceHost draftSaved "<c-z> <c-s>"
  check ((PortableLibrary.validateBytes (← IO.FS.readFile sourcePath).toUTF8).isOk &&
    corrected.m.currentResults.isEmpty && !corrected.m.dirty)
    "Actual source Undo and Save repairs the invalid draft without native execution"
  let recovered ← play consumerHost failed "<esc> <c-s-e>"
  answers recovered 36 51
  let reopened ← choose consumerHost (← play consumerHost recovered "<c-n> <c-o>") consumerPath
  check (sameDocument reopened.m.doc recovered.m.doc && reopened.m.undo.isEmpty &&
    reopened.m.doc.definition? id == none && reopened.m.documentSources == recovered.m.documentSources)
    "Consumer Open reconstructs accepted exact portable attachment from persisted reference"
  answers reopened 36 51
  let forbiddenSave ← choose sourceHost (← play sourceHost corrected "<c-s-s>") (dir / "downgrade.gid").toString
  check (forbiddenSave.m.file == some sourcePath &&
    !(← (dir / "downgrade.gid").pathExists) && forbiddenSave.m.sourceOnly &&
    (match forbiddenSave.m.prompt with | some (.path .save _ problem) => problem.isSome | _ => false))
    "Actual source-only Save As cannot downgrade to ordinary trusted GID"
  let rejectedAlias ← choose sourceHost (← play sourceHost corrected "<c-s-s>") portableAlias
  check (rejectedAlias.m.file == some sourcePath && rejectedAlias.m.sourceOnly &&
    (← IO.FS.readFile renamedPath) == sourceBytes &&
    (match rejectedAlias.m.prompt with | some (.path .save _ problem) => problem.isSome | _ => false))
    "Source-only Save As through actual portable-named alias to ordinary target refuses downgrade"
  IO.println "Portable phase 4B invalid source draft, atomic failed Reload, repair, exact consumer Save/Open and source-only downgrade fence passed"
  if out.isSome then
    IO.FS.writeFile (dir / "consumer-before-scene.json") (WebWire.resetPacket clean.scene Editor.paper).compress
    IO.FS.writeFile (dir / "consumer-after-scene.json") (WebWire.resetPacket reloaded.scene Editor.paper).compress
    IO.println "Portable phase 4B real pre/post consumer Scene evidence retained in the test output directory"
  for file in [ordinaryAlias,portableAlias,sourcePath,consumerPath,renamedPath,oversize,invalidUTF8,staticPath,nestedPath,legacyPath] do
    IO.FS.removeFile file

/-- Acceptance only: a new data-dependent projection from ordinary editor inputs.
No fixture/model writes, direct offer.take or hidden layout constructor authoring. -/
private unsafe def checkComputedProjection (rt : Run.Runtime) (check : Bool → String → IO Unit)
    (text : Boxed.Window → String)
    (play : Boxed.Window → String → IO Boxed.Window) (blank : Boxed.Window)
    (out : Option System.FilePath := none) : IO Unit := do
  let snap (name : String) (w : Boxed.Window) : IO Unit := do
    if let some dir := out then
      IO.FS.createDirAll dir
      IO.FS.writeFile (dir / (name ++ "-scene.json")) (WebWire.resetPacket w.scene Editor.paper).compress
  let choose (w : Boxed.Window) (query : String) (wanted : Model.Offer → Bool) : IO Boxed.Window := do
    let draft ← play w query
    let some row := draft.m.offers.findIdx? wanted | throw (IO.userError s!"Missing actual picker choice for {query}")
    let keys := String.intercalate " " (List.replicate row "<down>" ++ ["<enter>"])
    play draft keys
  let hole (w : Boxed.Window) (path : Path) : IO Boxed.Window := do
    if w.m.selection.any (·.path == path) then return w
    let at_ ← placedMarkPoint w (fun mark => mark.stop?.any (fun o =>
      o.path == path && o.kind == .hole))
    let selected ← play w (tap at_)
    check (selected.m.selection.any (·.path == path)) "Select the real graph hole"
    return selected
  let callAt (w : Boxed.Window) (path : Path) (fn : CellId) : IO (Boxed.Window × List CellId) := do
    let some builtin := Builtin.function? fn | throw (IO.userError "Missing builtin identity")
    let selected ← hole w path
    let made ← choose selected builtin.name (·.action == .call fn)
    check ((made.m.at? path).bind (·.field? Kinds.function) == some (.cell fn))
      s!"Actual {builtin.name} call has the selected builtin ID"
    return (made, builtin.params.map Prod.fst)
  let nextChild (w : Boxed.Window) (listPath : Path) : IO (Boxed.Window × Path) := do
    let some (.list children) := w.m.at? listPath | throw (IO.userError "Missing actual children list")
    let selected ← match children.toList.getLast? with
      | none => pure w
      | some (p, child) => do
        let some (.cell fn) := child.field? Kinds.function | throw (IO.userError "Actual last child is not a call")
        let at_ ← placedMarkPoint w (fun mark => mark.stop?.any (fun o =>
          o.path == listPath ++ [.element p, .key Kinds.function] && o.kind == .value && o.cell == some fn))
        play w (tap at_ ++ " <c-u> <enter>")
    let some selectedPath := selected.m.selection.map (·.path) | throw (IO.userError "No actual list insertion selection")
    check (selectedPath.dropLast == listPath && (selectedPath.getLast? matches some (.element _)) &&
      (selected.m.at? selectedPath).isNone) "Author at a real pending child position"
    return (selected, selectedPath)
  let raw ← play blank (r#"%1800,1100 <tab> <enter> "Trail <space> survey <enter> <enter> { "# ++
    r#"stop <enter> "Creek <space> crossing <enter> <enter> minutes <enter> 30 <enter> "# ++
    r#"<enter> gear <enter> [ "Tripod <enter> <enter> "Tape <enter> <c-u> <c-u>"#)
  check (raw.m.can .defineKind) "Create the kind from the actual blank-authored record"
  let kinded ← play raw "<c-s-d> Stop <enter>"
  let some first := kinded.m.selection.map (·.path) | throw (IO.userError "Missing first record")
  let some id := (kinded.m.at? first).bind Value.kind? | throw (IO.userError "Missing actual Stop kind")
  let [gear, minutes, stop] := kinded.m.fieldsOf id | throw (IO.userError "Missing three declared fields")
  check ([gear,minutes,stop].map (kinded.m.doc.shown kinded.m.library) == ["gear","minutes","stop"])
    "Use actual authored field IDs, not text labels"
  let copied ← play kinded "<c-c> <enter> <c-v>"
  let some peer := copied.m.selection.map (·.path) | throw (IO.userError "Missing second record")
  check (peer != first && copied.m.at? peer == copied.m.at? first) "Two independent actual instances"
  let stopPoint ← firstTextPoint copied (.text "Creek crossing") (peer.isPrefixOf ·)
  let two ← play copied (tap stopPoint ++ " <c-a> Ridge <space> junction <enter>")
  IO.println "Computed projection stage: two actual records and stable kind"
  let source ← play two "<c-s-p>"
  let some focus := source.m.focus | throw (IO.userError "Missing actual kind source")
  let projection := focus.path ++ [.key Kinds.projection]
  let selected ← hole source projection
  let lambda ← choose selected "lambda" (·.action == .construct Kinds.lambda)
  let some (.cell functionId) := lambda.m.at? projection | throw (IO.userError "Projection is not a real lambda reference")
  let lambdaPath := projection ++ [.follow]
  let named ← play lambda "routeLayout <enter> <tab> rec <enter> : Value <enter> : Value <enter> <tab>"
  let some definition := named.m.doc.definition? functionId | throw (IO.userError "Missing actual lambda definition")
  let [binder] := Derived.cellsOf (definition.field? Kinds.params) | throw (IO.userError "Expected one actual record binder")
  check (definition.kind? == some Kinds.lambda && named.m.doc.name? named.m.library binder == some "rec" &&
    (named.m.at? lambdaPath).bind (·.field? Kinds.name) == some (.text "routeLayout"))
    "Name and parameter are ordinary authored graph cells"
  IO.println "Computed projection stage: actual lambda and named binder"
  let bodyPath := lambdaPath ++ [.key Kinds.body]
  let (column, keys) ← callAt named bodyPath Builtin.Layout.column
  check (keys == [Builtin.Layout.columnChildren]) "Actual column parameter identity"
  let children := bodyPath ++ [.key Builtin.Layout.columnChildren]
  let (one, partPath) ← nextChild column children
  let (part, _) ← callAt one partPath Builtin.Layout.part
  let partArg := partPath ++ [.key Builtin.Layout.partField]
  let part ← hole part partArg
  let part ← choose part "minutes" (fun o => o.action == .field && o.reference == some minutes)
  check (part.m.at? partArg == some (.cell minutes)) "Live part refers to the actual minutes label"
  let (twoItems, faintPath) ← nextChild part children
  let (faint, _) ← callAt twoItems faintPath Builtin.Layout.faint
  let labelArg := faintPath ++ [.key Builtin.Layout.faintContent]
  let faint ← hole faint labelArg
  let faint ← play faint r#""Total <space> including <space> 5 <space> min <space> buffer <enter>"#
  check (faint.m.at? labelArg == some (.text "Total including 5 min buffer")) "Author the real summary caption"
  IO.println "Computed projection stage: actual linked part and caption"
  let (third, wordsPath) ← nextChild faint children
  let (words, _) ← callAt third wordsPath Builtin.Layout.words
  let showId := cell! "c8347cfca879562783d426f91328b1b8"
  let addId := cell! "6f49af7620696d771b7a9d00550795aa"
  let countId := cell! "a8e0ae90f569e8485cf51e759233a475"
  let showPath := wordsPath ++ [.key Builtin.Layout.wordsContent]
  let (showCall, showKeys) ← callAt words showPath showId
  let [showArg] := showKeys | throw (IO.userError "Unexpected show signature")
  let addPath := showPath ++ [.key showArg]
  let (addCall, addKeys) ← callAt showCall addPath addId
  let [a,b] := addKeys | throw (IO.userError "Unexpected add signature")
  let countPath := addPath ++ [.key a]
  let (countCall, countKeys) ← callAt addCall countPath countId
  let [countArg] := countKeys | throw (IO.userError "Unexpected count signature")
  let fieldPath := countPath ++ [.key countArg]
  let (fieldCall, fieldKeys) ← callAt countCall fieldPath Builtin.Layout.field
  check (fieldKeys == [Builtin.Layout.fieldOf,Builtin.Layout.fieldLabel]) "Actual field signature"
  let recordArg := fieldPath ++ [.key Builtin.Layout.fieldOf]
  let recordHole ← hole fieldCall recordArg
  let record ← choose recordHole "rec" (fun o => o.reference == some binder && o.detail == "local")
  let fieldArg := fieldPath ++ [.key Builtin.Layout.fieldLabel]
  let fieldHole ← hole record fieldArg
  let field ← choose fieldHole "minutes" (fun o => o.reference == some minutes && o.action == .field)
  let baseArg := addPath ++ [.key b]
  let baseHole ← hole field baseArg
  let authored ← play baseHole "5 <enter>"
  check (authored.m.at? partArg == some (.cell minutes) &&
    authored.m.at? recordArg == some (.cell binder) &&
    authored.m.at? fieldArg == some (.cell minutes) &&
    authored.m.at? baseArg == some (.u64 5) &&
    authored.m.doc.root == two.m.doc.root &&
    (authored.m.doc.definition? id).bind (·.field? Kinds.fields) ==
      (two.m.doc.definition? id).bind (·.field? Kinds.fields))
    "Actual graph function uses stable local binder and declared field identity; both records unchanged"
  IO.println "Computed projection stage: actual nested computed body authored"
  snap "computed-projection-source" authored
  let output ← play authored "<c-[>"
  check (output.m.focus.isNone && output.m.projectionErrors.val.isEmpty) "Return to the actual computed instances"
  let some lambdaSource := output.m.doc.definition? functionId | throw (IO.userError "Computed function source gone")
  let .ok (commands, term) := Skinny.function output.m.doc output.m.library (.cell functionId)
    | throw (IO.userError "Independent compile rejected the authored graph")
  let .ok eval ← rt.function commands term | throw (IO.userError "Independent actual runtime rejected the authored lambda")
  let expected (n : Nat) := Progred.Prelude.column [
    Progred.Prelude.part minutes.hex, Progred.Prelude.faint "Total including 5 min buffer",
    Progred.Prelude.words (toString n)]
  let answers (w : Boxed.Window) (n m : Nat) : IO Unit := do
    let some left := w.m.at? first | throw (IO.userError "Missing original instance")
    let some right := w.m.at? peer | throw (IO.userError "Missing second instance")
    let answer (record : Value) (n : Nat) :=
      w.m.layouts.val.any fun
        | .computed src data result => src == lambdaSource && data == record && result == expected n
        | _ => false
    check (eval left == expected n && eval right == expected m &&
      answer left n && answer right m && w.m.projectionErrors.val.isEmpty &&
      (text w).contains (toString n) && (text w).contains (toString m))
      "Actual independent evaluation and editor layouts agree per instance"
  answers output 35 35
  snap "computed-projection-before" output
  let p ← firstTextPoint output (.u64 30) (· == peer ++ [.key minutes])
  let edited ← play output (tap p ++ " <c-a> 45 <enter>")
  let some want := output.m.doc.set (peer ++ [.key minutes]) (.u64 45)
    | throw (IO.userError "Expected ordinary field edit")
  check (sameDocument edited.m.doc want && edited.m.at? (first ++ [.key minutes]) == some (.u64 30) &&
    edited.m.undo.length == output.m.undo.length + 1 &&
    edited.m.doc.definition? functionId == some lambdaSource)
    "Edit one live input through the computed projection, only its stored field changes"
  answers edited 35 50
  let some portableLeft := edited.m.at? first | throw (IO.userError "Portable source first record missing")
  let some portableRight := edited.m.at? peer | throw (IO.userError "Portable source second record missing")
  let localSteps (path : Path) : IO TreePath := do
    let tail := path.drop lambdaPath.length
    let steps := tail.filterMap Step.tree?
    check (lambdaPath.isPrefixOf path && steps.length == tail.length)
      "Portable acceptance needs actual inline source location"
    return steps
  Spike.PortableProjectionCheck.checkActual rt edited.m.doc id functionId binder minutes gear stop
    (← localSteps addPath) (← localSteps countPath) (← localSteps fieldPath) (← localSteps partArg)
    portableLeft portableRight
  snap "computed-projection-after" edited
  let undone ← play edited "<c-z>"
  check (sameDocument undone.m.doc output.m.doc) "Undo restores exact graph"
  answers undone 35 35
  let redone ← play undone "<c-s-z>"
  check (sameDocument redone.m.doc edited.m.doc) "Redo restores exact graph"
  answers redone 35 50
  let saved ← play redone "<c-s> <c-a> computed-stop.gid <enter>"
  let reopened ← play saved "<c-n> <c-o> computed-stop.gid <enter>"
  check (sameDocument reopened.m.doc redone.m.doc && reopened.m.undo.isEmpty)
    "Ordinary Save/Open restores the exact graph, stable identities and computed source"
  answers reopened 35 50
  IO.println "Computed projection: actual blank graph authored lambda, checked field and binder identities, independent and editor per-instance results, exact history and persistence passed"

  -- Use the same authoring workflow, ordinary record and actual kind
  -- action, not a CLI profile or an alternate projected editor.
  let roomPaths (w : Boxed.Window) : Array Path := Id.run do
    let mut paths := #[]
    for (_,piece) in w.presented.placed do
      for (mark,_,_) in piece.fitted.placed.rooms do
        if let .text path := mark then paths := paths.push path
    return paths
  let describePath (path : Path) : String := String.intercalate "/" (path.map fun
    | .key id => id.short
    | .element _ => "#"
    | .follow => "→")
  let point (w : Boxed.Window) (stage : String) (value : Value) (path : Path) : IO Point := do
    IO.println s!"Portable phase 3B locating {stage}: {describePath path}"
    try
      let found ← firstTextPoint w value (· == path)
      IO.println s!"Portable phase 3B exact editable room found: {stage}"
      return found
    catch error =>
      let paths := roomPaths w
      let location := w.m.doc.location? path
      IO.println s!"Portable phase 3B editable room diagnostic for {stage}: path exists={w.m.at? path == some value}, exact room={paths.contains path}, focus={(w.m.focus.map (fun f => describePath f.path)).getD "root"}, rooms={paths.size}"
      IO.println s!"Same-location rooms: {(paths.filter (fun p => location.isSome && w.m.doc.location? p == location)).map describePath}"
      IO.println s!"Same-value rooms: {(paths.filter (fun p => w.m.at? p == some value)).map describePath}"
      IO.println s!"Actual presented text:\n{text w}"
      throw error
  let selected ← play reopened (tap (← point reopened "first instance input before mark" (.u64 30) (first ++ [.key minutes])))
  check (selected.m.can .makePortableProjection) "Actual native instance offers the bounded profile action"
  let kindPath := first ++ [.key Kinds.isa,.follow]
  let profilePath := kindPath ++ [.key Kinds.projectionProfile]
  let some wanted := selected.m.doc.set profilePath (.cell Kinds.portableProjectionV1) |
    throw (IO.userError "Actual profile field must belong to the kind cell")
  let rawInput (w : Boxed.Window) (keys : String) : Boxed.Window :=
    (script keys).foldl (fun w e => w.input e) w.sent
  let pending := rawInput selected "<c-s-v>"
  check (sameDocument pending.m.doc wanted && pending.m.portableDirty &&
    pending.m.currentLayouts.val.isEmpty && pending.m.currentResults.isEmpty)
    "Physical mark event fences old ordinary answers before any worker response"
  let rapidUndo := rawInput pending "<c-z>"
  check (sameDocument rapidUndo.m.doc selected.m.doc && rapidUndo.m.portableDirty &&
    rapidUndo.m.currentLayouts.val.isEmpty)
    "Rapid mark then Undo before the first worker reply cannot resurrect ordinary answers"
  let rapidClear := rawInput pending "<c-s-u>"
  check (sameDocument rapidClear.m.doc selected.m.doc && rapidClear.m.portableDirty &&
    rapidClear.m.currentLayouts.val.isEmpty)
    "Rapid mark then Use Local Compiler before the first worker reply remains fenced"

  -- Actual async owner/worker split. The source scan happens in the
  -- worker; measure acknowledgement separately from the final pass.
  let pendingReady : Model := {pending.m with stale := false}
  let ordinaryAt ← IO.monoMsNow
  let ordinaryPass ← Outside.startPass rt (← IO.mkRef []) (← IO.mkRef {}) selected.m
    (← Std.Mutex.new 0) 0
  let ordinaryAck ← IO.monoMsNow
  let .ok (some ordinaryFinal) := ordinaryPass.final.get |
    throw (IO.userError "Unmarked native worker did not finish")
  let ordinaryDone ← IO.monoMsNow
  check (ordinaryFinal.layouts == selected.m.layouts.val &&
    ordinaryFinal.projErrs == selected.m.projectionErrors.val)
    "Ordinary native worker still supplies exactly the original answer"
  let portableAt ← IO.monoMsNow
  let portablePass ← Outside.startPass rt (← IO.mkRef []) (← IO.mkRef {}) pendingReady
    (← Std.Mutex.new 0) 0
  let portableAck ← IO.monoMsNow
  let some firstTask := portablePass.first | throw (IO.userError "Missing actual interim promise")
  let some early := firstTask.get | throw (IO.userError "Missing actual portable interim picture")
  let interim := Protocol.finishedProfile pendingReady none early false (← portablePass.profile.atomically get)
  check (interim.1.portableDirty && interim.1.currentResults.isEmpty &&
    interim.1.currentLayouts.val.any ProjectionAnswer.isPortable)
    "Actual interim worker picture may show current bounded output, but cannot un-fence native results"
  let .ok (some portableFinal) := portablePass.final.get |
    throw (IO.userError "Portable final worker did not finish")
  let portableDone ← IO.monoMsNow
  let final := Protocol.finishedProfile interim.1 none portableFinal true (← portablePass.profile.atomically get)
  check (!final.1.portableDirty && final.1.portableActive &&
    final.1.currentLayouts.val == portableFinal.layouts)
    "Only actual final worker reply releases the current portable fence"
  IO.println s!"Portable phase 3B worker timing (ms): ordinary ack={ordinaryAck-ordinaryAt}, final={ordinaryDone-ordinaryAt}; portable ack={portableAck-portableAt}, final={portableDone-portableAt}"

  let marked ← play selected "<c-s-v>"
  let portableAnswers (w : Boxed.Window) (n m : Nat) : IO Unit := do
    let some left := w.m.at? first | throw (IO.userError "Portable first record missing")
    let some right := w.m.at? peer | throw (IO.userError "Portable second record missing")
    let answer (record : Value) (n : Nat) := w.m.currentLayouts.val.any fun
      | .portable owner _ data result d r =>
        owner == id && record == data && result == expected n &&
          d == w.m.documentRevision && r == w.m.reviewRevision
      | _ => false
    check (answer left n && answer right m &&
      !(w.m.currentLayouts.val.any (· matches .computed ..)) &&
      w.m.currentProjectionErrors.val.isEmpty &&
      (text w).contains (toString n) && (text w).contains (toString m))
      "Actual portable projection shows independent ordered results and no ordinary fallback"
  check (sameDocument marked.m.doc wanted && marked.m.undo.length == selected.m.undo.length+1 &&
    marked.m.portableActive && !marked.m.portableDirty && marked.m.can .clearPortableProjection)
    "One actual native graph edit declares the kind profile; no launch mode"
  portableAnswers marked 35 50
  check (!Outside.nativePickerAllowed marked.m baseArg &&
    Outside.nativePickerAllowed selected.m baseArg &&
    Outside.nativePickerAllowed marked.m (first ++ [.key minutes]))
    "Actual protected source occurrence cannot ask native completion; ordinary instance and unmarked source retain their path"

  -- Fresh runtime and caches. The ordinary projection compiler must
  -- explicitly fail without the Prelude flag, but the actual marked host
  -- route succeeds from the checked bounded source. No layer callback.
  let sentinel := {rt with prelude := false}
  let .error _ ← sentinel.function commands term |
    throw (IO.userError "Native refusal sentinel did not refuse")
  let calls ← IO.mkRef 0
  let runLayer : Evaluation.Request → IO Outside.LayerAnswer := fun _ => do
    calls.modify (·+1)
    return .error [⟨0,"Unexpected native layer fallback"⟩]
  let cache ← IO.mkRef ({} : Outside.Projections)
  let (now,later) := (Outside.jobs marked.m).partition (!·.deferred)
  check (now.any (fun j => match j with | .portable owner => owner == id | _ => false) &&
    !(now.any fun j => j matches .function ..) && later.isEmpty)
    "The real host scheduler chooses only the bounded job"
  let (bounded,errs) ← Outside.project sentinel runLayer cache marked.m now later (fun _ _ => pure ())
  check (bounded == marked.m.currentLayouts.val && errs.isEmpty && (← calls.get) == 0)
    "Independent Prelude-disabled native refusal sentinel cannot be bypassed by portable route"
  let exactScope := PortableOwnership.classify marked.m.doc marked.m.library
  let .ok records := exactScope.records id 150000 |
    throw (IO.userError "Actual bounded record discovery failed")
  check (records.records == [portableLeft,portableRight] && records.spent > 0 &&
    (exactScope.records id records.spent).isOk &&
    !(exactScope.records id (records.spent-1)).isOk)
    "Actual record discovery preserves source order and obeys its shared charged budget"
  let manyDoc := {marked.m.doc with root := some (Value.listOf (List.replicate 65 portableLeft))}
  let many := marked.m.opened manyDoc none
  let (manyNow,manyLater) := (Outside.jobs many).partition (!·.deferred)
  let (manyAnswers,manyErrors) ← Outside.project sentinel runLayer cache many manyNow manyLater (fun _ _ => pure ())
  check (manyAnswers.any (fun a => match a with | .portableFailure owner .. => owner == id | _ => false) &&
    !(manyAnswers.any (· matches .portable ..)) && manyErrors.isEmpty)
    "Actual host refuses record count overflow rather than displaying a partial batch"
  let emptyDoc := {marked.m.doc with root := none}
  let emptyModel : Model := {doc := emptyDoc}
  let emptyPass ← Outside.startPass sentinel (← IO.mkRef []) (← IO.mkRef {}) emptyModel
    (← Std.Mutex.new 0) 0
  let .ok (some emptyFinal) := emptyPass.final.get |
    throw (IO.userError "Empty marked profile worker did not finish")
  let emptyAccepted := Protocol.finishedProfile {emptyModel with stale := false} none emptyFinal true
    (← emptyPass.profile.atomically get)
  check (emptyFinal.layouts.isEmpty && emptyAccepted.1.portableActive &&
    !emptyAccepted.1.portableDirty)
    "Worker carries exact profile presence even with zero records and no output tag, without an owner-side document scan"
  let (manual,manualErrs) ← Outside.project sentinel runLayer cache marked.m
    [.function id lambdaSource (.cell functionId)] [] (fun _ _ => pure ())
  check (manual.isEmpty && manualErrs.isEmpty && (← calls.get) == 0)
    "Protected owner cannot enter a deliberately supplied ordinary job"
  IO.println "Portable phase 3B native local authoring: real marker event, output parity, rapid Undo/unmark and native-refusal sentinel passed"
  Spike.PortableLibraryCheck.checkActual marked.m.doc marked.m.library id functionId
    (← localSteps baseArg) portableLeft portableRight (expected 35) (expected 50)
  checkPortableCrossDocument rt marked id functionId minutes first (← localSteps baseArg) out

  -- Change only the real graph helper's literal, not either record or
  -- the kind's source reference. The old reply is no longer authority.
  let focused ← play marked "<c-s-p>"
  let some activeFocus := focused.m.focus |
    throw (IO.userError "Actual marked instance did not open its kind source")
  let relativeBase := baseArg.drop focus.path.length
  let currentBase := activeFocus.path ++ relativeBase
  let some originalPlace := marked.m.doc.location? baseArg |
    throw (IO.userError "Original authored helper location missing")
  let steps ← localSteps baseArg
  check (focus.path.isPrefixOf baseArg && activeFocus.place == focus.place &&
    originalPlace.start == .cell functionId && originalPlace.steps == steps &&
    focused.m.doc.location? currentBase == some originalPlace &&
    focused.m.at? currentBase == some (.u64 5))
    "Actual active occurrence resolves the same original authored function cell and relative helper path"
  -- The original authoring kept the cell open, but a saved kind may
  -- display a normal closed function reference on a later visit. Use
  -- only the actual visible reference and normal Go to Definition.
  let (editableSource,editablePath) ← if (roomPaths focused).contains currentBase then do
    IO.println "Portable phase 3B helper source: direct kind occurrence is open"
    pure (focused,currentBase)
  else do
    let paths := roomPaths focused
    IO.println s!"Portable phase 3B helper source: direct occurrence not drawn, exact-location rooms={(paths.filter (fun p => focused.m.doc.location? p == some originalPlace)).map describePath}"
    IO.println s!"Kind source presented text:\n{text focused}"
    let reference := activeFocus.path ++ [.key Kinds.projection]
    check (focused.m.at? reference == some (.cell functionId))
      "Actual active kind contains the exact original projection reference"
    let link ← placedMarkPoint focused (fun mark => mark.stop?.any (fun o =>
      (o.path == reference && o.cell == some functionId) ||
      (o.path == reference ++ [.follow,.key Kinds.name])))
    let linked ← play focused (tap link)
    check (linked.m.selectedCell == some functionId && linked.m.can .goDefinition)
      "Physical projection reference selects the exact authored function identity"
    let followed ← play linked "<c-g>"
    let some openedFunction := followed.m.focus |
      throw (IO.userError "Native Go to Definition did not focus the actual function")
    let suffix := steps.map fun
      | .key key => Step.key key
      | .element pos => Step.element pos
    let openedBase := openedFunction.path ++ suffix
    check (openedFunction.place.start == .cell functionId && openedFunction.place.steps.isEmpty &&
      followed.m.doc.location? openedBase == some originalPlace &&
      followed.m.at? openedBase == some (.u64 5) && sameDocument followed.m.doc marked.m.doc)
      "Normal native follow reaches original authored function and exact helper path without writing"
    IO.println "Portable phase 3B helper source: physically followed projection reference to exact function"
    pure (followed,openedBase)
  let literal ← point editableSource "helper source literal" (.u64 5) editablePath
  let literalSelected ← play editableSource (tap literal)
  let dirty := rawInput literalSelected "<c-a> 6 <enter>"
  let some wantedHelper := marked.m.doc.set baseArg (.u64 6) |
    throw (IO.userError "Exact expected helper graph change missing")
  check (dirty.m.portableDirty && dirty.m.currentLayouts.val.isEmpty &&
    sameDocument dirty.m.doc wantedHelper && dirty.m.doc.root == marked.m.doc.root &&
    dirty.m.documentRevision != marked.m.documentRevision)
    "Helper-only graph edit hides the old picture before outside work"
  let oldReply : Protocol.EvalOutput := ⟨[],marked.m.currentLayouts.val,[]⟩
  let rejected := Protocol.finishedProfile {dirty.m with stale := false} none oldReply true
  check (!rejected.2 && rejected.1.portableDirty && rejected.1.currentLayouts.val.isEmpty)
    "Even a delivered older tagged reply cannot clear the current fence"
  let backToInstances (w : Boxed.Window) : IO Boxed.Window := do
    let mut returned := w
    for _ in [:3] do
      if returned.m.focus.isNone then break
      returned ← play returned "<c-[>"
    check (returned.m.focus.isNone && sameDocument returned.m.doc w.m.doc &&
      returned.m.undo.length == w.m.undo.length)
      "Return through normal native Back trail without another graph edit"
    return returned
  let changed ← backToInstances (← play literalSelected "<c-a> 6 <enter>")
  portableAnswers changed 36 51
  IO.println "Portable phase 3B helper physical edit and stale reply guard passed"
  let restored ← backToInstances (← play changed "<c-z>")
  check (sameDocument restored.m.doc marked.m.doc) "Portable helper Undo restores the exact source graph"
  portableAnswers restored 35 50
  let replay ← backToInstances (← play restored "<c-s-z>")
  check (sameDocument replay.m.doc changed.m.doc) "Portable helper Redo restores the exact edited source graph"
  portableAnswers replay 36 51
  IO.println "Portable phase 3B helper exact Undo/Redo passed"
  let savedMarked ← play replay "<c-s-s> <c-a> portable-stop.gid <enter>"
  let loadedMarked ← play savedMarked "<c-n> <c-o> portable-stop.gid <enter>"
  check (sameDocument loadedMarked.m.doc replay.m.doc && loadedMarked.m.undo.isEmpty &&
    loadedMarked.m.portableActive && !loadedMarked.m.portableDirty)
    "Saved graph restores the exact marked profile, authorship and fresh results"
  portableAnswers loadedMarked 36 51
  IO.println "Portable phase 3B exact marked Save/Open passed"
  let selectedAgain ← play loadedMarked (tap (← point loadedMarked "first instance after marked Save/Open" (.u64 30) (first ++ [.key minutes])))
  let cleared ← play selectedAgain "<c-s-u>"
  check (!cleared.m.portableActive && !cleared.m.portableDirty &&
    ((cleared.m.doc.definition? id).bind (·.field? Kinds.projectionProfile)).isNone &&
    cleared.m.currentLayouts.val.any (· matches .computed ..) &&
    !(cleared.m.currentLayouts.val.any ProjectionAnswer.isPortable))
    "Explicit unmark returns to ordinary local compiler only after its fresh final answer"

  -- Independently challenge the actual automatic routes with poorly
  -- typed owned source, not merely a direct Skinny lookup test.
  let other ← CellId.new
  check ((marked.m.doc.definition? other).isNone && !(Builtin.library.any (·.1 == other)))
    "Fresh unrelated evaluation identity"
  let forbidden := Value.ofKind Kinds.evaluation [(Kinds.expression,.u64 999)]
  let permitted := Value.ofKind Kinds.evaluation [(Kinds.expression,.u64 17)]
  let some badFn := lambdaSource.set [.key Kinds.body] forbidden |
    throw (IO.userError "Malformed owned source fixture")
  let badDoc := {marked.m.doc with cells := (marked.m.doc.cells.insert functionId badFn).insert other permitted}
  let bad := marked.m.opened badDoc none
  let (now,later) := (Outside.jobs bad).partition (!·.deferred)
  let (badLayouts,badErrors) ← Outside.project sentinel runLayer cache bad now later (fun _ _ => pure ())
  let actualEval ← Outside.evaluate rt (← IO.mkRef []) bad
  check (badLayouts.any (fun a => match a with | .portableFailure owner .. => owner == id | _ => false) &&
    !(badLayouts.any (· matches .computed ..)) && badErrors.isEmpty &&
    !(actualEval.any (·.1 == .u64 999)) &&
    actualEval.any (fun (v,o) => v == .u64 17 && (o matches .value ..)) &&
    (← calls.get) == 0)
    "Actual auto evaluation excludes the invalid portable-owned source while unrelated native evaluation remains usable"
  let badReply : Protocol.EvalOutput := ⟨actualEval,badLayouts,badErrors⟩
  let badAccepted := (Protocol.applyProfileEval bad badReply true).1
  check (!badAccepted.currentProjectionErrors.val.isEmpty) "Actual bounded failure is shown through current error projection"
  let some newlyOwnedFn := badFn.set [.key Kinds.body] (.cell other) |
    throw (IO.userError "Actual changed ownership source fixture")
  let some newOwner := badAccepted.write [.define functionId newlyOwnedFn] |
    throw (IO.userError "New source ownership edit")
  let newEval ← Outside.evaluate rt (← IO.mkRef []) newOwner
  check (newOwner.portableDirty && newOwner.currentResults.isEmpty &&
    newOwner.currentProjectionErrors.val.isEmpty && !(newEval.any (·.1 == .u64 17)))
    "A formerly ordinary evaluation becomes protected by an actual helper-only graph reference edit; stale errors also disappear"
  let some definition := marked.m.doc.definition? id | throw (IO.userError "Actual kind source missing")
  let some staticKind := definition.set [.key Kinds.projection] (Progred.Prelude.words "static") |
    throw (IO.userError "Static profile fixture")
  let staticDoc := {marked.m.doc with cells := marked.m.doc.cells.insert id staticKind}
  let static := marked.m.opened staticDoc none
  let (staticNow,staticLater) := (Outside.jobs static).partition (!·.deferred)
  let (staticAnswers,_) ← Outside.project sentinel runLayer cache static staticNow staticLater (fun _ _ => pure ())
  check (staticAnswers.any (fun a => match a with | .portableFailure owner .. => owner == id | _ => false) &&
    (Derived.projection (static.doc.lookup? static.library) staticAnswers id).isNone)
    "A marked static projection does not escape the checked profile through Node.readProjection"
  let corrected := badAccepted.opened marked.m.doc none
  check (corrected.currentProjectionErrors.val.isEmpty && corrected.currentLayouts.val.isEmpty)
    "Replacement clears stale portable failure and output"
  IO.println "Portable phase 3B current answers: helper-only physical edit, stale reply refusal, exact Undo/Redo/Save/Open, unsupported owned auto evaluation exclusion, unrelated native positive passed"


private def checkLayoutExpression (check : Bool → String → IO Unit) (text : Boxed.Window → String)
    (play : Boxed.Window → String → IO Boxed.Window) (blank : Boxed.Window)
    (out : Option System.FilePath := none) : IO Unit := do
  let snap (name : String) (w : Boxed.Window) : IO Unit := do
    if let some dir := out then
      IO.FS.createDirAll dir
      IO.FS.writeFile (dir / (name ++ "-scene.json")) (WebWire.resetPacket w.scene Editor.paper).compress
  let headPoint (w : Boxed.Window) (path : Path) (id : CellId) : IO Point :=
    placedMarkPoint w (fun mark => mark.stop?.any (fun o =>
      o.path == path ++ [.key Kinds.function] && o.kind == .value && o.cell == some id))
  let notebook ← play blank "%1100,760 <c-o> starter-notebook.gid <enter>"
  let p ← firstTextPoint notebook (.text "Ridge junction")
  let selected ← play notebook (tap p)
  let source ← play selected "<c-s-p>"
  let some focus := source.m.focus | throw (IO.userError "Expected actual kind source")
  let projection := focus.path ++ [.key Kinds.projection]
  let children := projection ++ [.key Builtin.Layout.columnChildren]
  let some (.list rows) := source.m.at? children | throw (IO.userError "Immutable real projection rows missing")
  let [(p1,_),(p2,_),(p3,_)] := rows.toList | throw (IO.userError "Three authored row calls expected")
  let first := children ++ [.element p1]
  let second := children ++ [.element p2]
  let third := children ++ [.element p3]
  let h1 ← headPoint source first Builtin.Layout.row
  let h2 ← headPoint source second Builtin.Layout.row
  let h3 ← headPoint source third Builtin.Layout.row
  let columnHead ← headPoint source projection Builtin.Layout.column
  check (columnHead.y.count < h1.y.count && h1.y.count < h2.y.count && h2.y.count < h3.y.count &&
    h1.x == h2.x && h2.x == h3.x)
    "Actual column source children are stacked, in declared order, with one selectable constructor each"
  let label ← placedMarkPoint source (fun mark => mark.stop?.any (fun o =>
    o.kind == .label && o.path == projection))
  let offers ← placedMarkPoint source (fun mark => mark.stop?.any (fun o =>
    o.kind == .label && o.path == focus.path ++ [.key Kinds.offers]))
  check (label.y.count < columnHead.y.count && label.x.count < columnHead.x.count &&
    h3.y.count < offers.y.count && columnHead.x.count < 360)
    "Actual kind source places projection under its own label, offers below it, not after a multiline row"
  let sourceTokens := source.presented.placed.flatMap fun (_, piece) =>
    piece.fitted.placed.leaves.flatMap fun (_, _, shapes) =>
      shapes.filterMap fun shape =>
        match shape with
        | .text _ _ size color words => some (words,size,color)
        | _ => none
  check (sourceTokens.contains ("column", source.d.px 18, source.look.color .sourceHeadingKeyword) &&
    sourceTokens.contains ("faint", source.look.size, source.look.color .dim) &&
    sourceTokens.contains ("part", source.look.size, source.look.color .keyword))
    "Actual structural, styling and live-reference source tokens have distinct measured reading roles"
  snap "27-layout-source-wide" source
  let kindPath := projection ++ [.key Kinds.function]
  let constructor ← play source (tap columnHead)
  check (constructor.m.selection.map (·.path) == some kindPath &&
    constructor.m.selectedCell == some Builtin.Layout.column && sameDocument constructor.m.doc source.m.doc)
    "Click the one displayed column constructor and select its real function cell"
  let rowChildren := first ++ [.key Builtin.Layout.rowChildren]
  let some (.list args) := source.m.at? rowChildren | throw (IO.userError "First real row arguments missing")
  let [(captionPos,_),(partPos,_)] := args.toList | throw (IO.userError "Actual caption and part expected")
  let captionPath := rowChildren ++ [.element captionPos]
  let partPath := rowChildren ++ [.element partPos]
  let caption ← headPoint source captionPath Builtin.Layout.faint
  let part ← headPoint source partPath Builtin.Layout.part
  check (caption.y == part.y && caption.x.count < part.x.count)
    "At ordinary width, actual row caption and part are compact inline source"
  let argPath := partPath ++ [.key Builtin.Layout.partField]
  let some (.cell actualField) := source.m.at? argPath | throw (IO.userError "Actual part field reference missing")
  let actualPoint ← placedMarkPoint source (fun mark => mark.stop?.any (fun o =>
    o.path == argPath && o.cell == some actualField && o.kind == .value))
  let actualSelection ← play source (tap actualPoint)
  check (actualSelection.m.selection.map (·.path) == some argPath &&
    actualSelection.m.selectedCell == some actualField && sameDocument actualSelection.m.doc source.m.doc)
    "Part notation leaves the actual declared field-cell reference selectable"
  let narrow ← play source "%280,1000"
  let captionN ← headPoint narrow captionPath Builtin.Layout.faint
  let partN ← headPoint narrow partPath Builtin.Layout.part
  check (captionN.y.count < partN.y.count && sameDocument narrow.m.doc source.m.doc &&
    narrow.across == 0 && narrow.page.width ≤ narrow.setting.room)
    "Narrow source wraps at actual child boundaries; same graph and real function cells"
  snap "28-layout-source-narrow" narrow
  let ordinaryA ← firstTextPoint notebook (.text "Tripod")
  let ordinaryB ← firstTextPoint notebook (.text "Tape")
  check (ordinaryA.y == ordinaryB.y)
    "An ordinary list projected as field data remains inline; no ambient layout-source mode"
  let raw ← play source "<c-3>"
  let plain ← play source "<c-2>"
  check (raw.m.preset == .raw && plain.m.preset == .plain &&
    sameDocument raw.m.doc source.m.doc && sameDocument plain.m.doc source.m.doc &&
    text raw != text source && text plain != text source)
    "Raw and Plain preserve the original graph and bypass native layout notation"

  -- Reorder the second actual child call directly from its constructor.
  let rowSelected ← play source (tap h2)
  let some site := rowSelected.m.moveSite? false | throw (IO.userError "Layout child not reorderable")
  check (site.path == children && site.previous == p2)
    "Selecting the real row function chooses its enclosing column list, not another hidden tree"
  let some expected := ListReorder.move? site.entries site.previous false | throw (IO.userError "No adjacent move")
  let some expectedDoc := rowSelected.m.doc.set children (.list expected.entries) | throw (IO.userError "Cannot write layout rows")
  let moved ← play rowSelected "<c-s-b>"
  check (sameDocument moved.m.doc expectedDoc && moved.m.doc.root == notebook.m.doc.root &&
    moved.m.selection.map (·.path) ==
      some (children ++ [.element expected.position, .key Kinds.function]) &&
    moved.m.undo.length == rowSelected.m.undo.length + 1)
    "Move the actual source row and retain its function selection, one atomic edit"
  snap "29-layout-source-reordered" moved
  let output ← play moved "<c-[>"
  check ((((text output).splitOn "Equipment: ").headD "").contains "minutes:" &&
    output.m.doc.root == notebook.m.doc.root)
    "Every live record now presents minutes before Equipment without altering any instance"
  snap "30-layout-output-reordered" output
  let undone ← play output "<c-z>"
  check (sameDocument undone.m.doc notebook.m.doc) "Undo restores original source order and all output"
  let redone ← play undone "<c-s-z>"
  check (sameDocument redone.m.doc output.m.doc) "Redo restores exact source and display"
  let saved ← play redone "<c-s-s> <c-a> layout-source-notebook.gid <enter>"
  let reopened ← play saved "<c-n> <c-o> layout-source-notebook.gid <enter>"
  check (sameDocument reopened.m.doc saved.m.doc && reopened.m.undo.isEmpty &&
    (((text reopened).splitOn "Equipment: ").headD "").contains "minutes:")
    "Normal GID Save/Open retains the exact reordered source and live output"
  if let some dir := out then IO.FS.writeFile (dir / "layout-source-notebook.gid") (GidText.write reopened.m.doc reopened.m.library)

  -- Author a new actual column child through ordinary list insertion.
  let afterOne ← play source (tap h1 ++ " <c-u> <enter> faint <enter>")
  let added ← play afterOne r#""Review <space> note <enter>"#
  let some (.list appended) := added.m.at? children | throw (IO.userError "Source child list lost")
  check (appended.size == rows.size + 1 && added.m.doc.root == notebook.m.doc.root &&
    appended.toList.any (fun (_, v) => v.field? Kinds.function == some (.cell Builtin.Layout.faint) &&
      v.field? Builtin.Layout.faintContent == some (.text "Review note")))
    "New layout label authored as an ordinary graph call in the existing column children"
  snap "31-layout-source-authored" added
  let newOutput ← play added "<c-[>"
  check (((text newOutput).splitOn "Review note").length == 4 && newOutput.m.doc.root == notebook.m.doc.root)
    "All three instances read the actual newly authored label"
  snap "32-layout-output-authored" newOutput
  let n := newOutput.m.undo.length - source.m.undo.length
  let restored ← play newOutput (String.intercalate " " (List.replicate n "<c-z>"))
  check (sameDocument restored.m.doc source.m.doc) "Ordinary undo operations recover exact original source"

  -- A user function with the same spelling has no special layout role.
  let custom ← CellId.new
  let argument ← CellId.new
  let body := Value.ofKind Kinds.lambda [(Kinds.name,.text "column"),(Kinds.params,Value.listOf [.cell argument]),
    (Kinds.body,.text "ordinary function")]
  let values := Value.listOf [.text "Alpha",.text "Beta"]
  let call := Value.ofKind Kinds.call [(Kinds.function,.cell custom),(argument,values)]
  let ordinary : Model := {doc := {root := some call, cells := (({} : Std.ExtTreeMap CellId Value).insert custom body).insert argument (Builtin.named "items")}}
  let ordinaryWindow := unseen ordinary 1000
  let alpha ← firstTextPoint ordinaryWindow (.text "Alpha")
  let beta ← firstTextPoint ordinaryWindow (.text "Beta")
  let ordinaryTokens := ordinaryWindow.presented.placed.flatMap fun (_, piece) =>
    piece.fitted.placed.leaves.flatMap fun (_, _, shapes) =>
      shapes.filterMap fun shape =>
        match shape with
        | .text _ _ size color words => some (words,size,color)
        | _ => none
  check (alpha.y == beta.y && Boxed.layoutSourceName? custom [argument] == none &&
    Boxed.layoutSourceName? Builtin.Layout.column [argument] == none &&
    !ordinaryTokens.contains ("column", ordinaryWindow.d.px 18, ordinaryWindow.look.color .sourceHeadingKeyword))
    "Same-spelled user functions and wrong parameter identities use ordinary call/list fallback"

  -- An incomplete known layout call still exposes its ordinary parameter
  -- label and hole. Completing it via actual pointer/keys becomes a block.
  let incomplete := unseen {doc := {root := some (Value.ofKind Kinds.call [(Kinds.function,.cell Builtin.Layout.column)])}} 1000
  check ((text incomplete).contains "children") "Incomplete call uses ordinary labelled fallback"
  let phole ← placedMarkPoint incomplete (fun mark => mark.stop?.any (fun o =>
    o.path == [.key Builtin.Layout.columnChildren] && o.kind == .hole))
  let completed ← play incomplete (tap phole ++ r#" [ "Alpha <enter> <enter> "Beta <enter>"#)
  let ca ← firstTextPoint completed (.text "Alpha")
  let cb ← firstTextPoint completed (.text "Beta")
  check (ca.y.count < cb.y.count &&
    (completed.m.at? [.key Builtin.Layout.columnChildren]).any (fun
      | .list values => values.toList.map Prod.snd == [.text "Alpha", .text "Beta"]
      | _ => false))
    "Completing an actual missing argument switches to structured source and retains user values"

  -- A registered layout role follows a real shared list definition.
  let listId ← CellId.new
  let sharedCall := Value.ofKind Kinds.call [(Kinds.function,.cell Builtin.Layout.column),
    (Builtin.Layout.columnChildren,.cell listId)]
  let shared := unseen {doc := {root := some sharedCall, cells := ({} : Std.ExtTreeMap CellId Value).insert listId values}} 1000
  let refPoint ← placedMarkPoint shared (fun mark => mark.stop?.any (fun o =>
    o.path == [.key Builtin.Layout.columnChildren] && o.cell == some listId && o.kind == .value))
  let opened ← play shared (tap refPoint ++ " <space>")
  let alpha ← firstTextPoint opened (.text "Alpha") (·.contains .follow)
  let beta ← firstTextPoint opened (.text "Beta") (·.contains .follow)
  check (alpha.y.count < beta.y.count && opened.m.doc.definition? listId == some values)
    "Layout role follows a real shared list reference; original stored cell is unchanged"

  -- A graph-authored replacement for Call still wins, including the
  -- local list hint; unrelated fields are rendered by the normal extra-field fallback.
  let directCall := Value.ofKind Kinds.call [(Kinds.function,.cell Builtin.Layout.column),(Builtin.Layout.columnChildren,values)]
  let replacement := Value.ofKind Kinds.def_ [(Kinds.name,.text "call"),(Kinds.fields,Value.listOf [.cell Kinds.function]),
    (Kinds.projection,Value.ofKind Kinds.call [(Kinds.function,.cell Builtin.Layout.words),
      (Builtin.Layout.wordsContent,.text "Custom call")])]
  let overwritten := unseen {doc := {root := some directCall, cells := ({} : Std.ExtTreeMap CellId Value).insert Kinds.call replacement}} 1000
  let alpha ← firstTextPoint overwritten (.text "Alpha")
  let beta ← firstTextPoint overwritten (.text "Beta")
  check ((text overwritten).contains "Custom call" && alpha.y == beta.y)
    "Graph-authored Call projection takes precedence and suppresses native layout-child role"
  IO.println "Layout expression: actual responsive column/row source, live constructor and reference identities, generic fallback, graph precedence, author/reorder/history/export passed"

private unsafe def checkDomainDesign (rt : Run.Runtime) (give : Outside.Effects)
    (check : Bool → String → IO Unit) (text : Boxed.Window → String)
    (play : Boxed.Window → String → IO Boxed.Window) (blank : Boxed.Window)
    (openExample : String → IO Boxed.Window) : IO Unit := do
  let tally ← openExample "<c-5>"
  Walk.presets tally
  let caption ← shownPoint tally (·.startsWith "Count")
  check ((← play tally (tap caption)).m.selection.isNone) "Count is a caption"
  let num ← firstTextPoint tally (.u64 1)
  let amount ← firstTextPoint tally (.u64 7)
  let numerator ← play tally (tap num)
  let fractions ← play numerator "<c-p>"
  check ((text fractions).contains "fraction {over: 1, under: 2}" &&
    (text fractions).contains "fraction {over: 3, under: _}" && (text fractions).contains "Count  7" &&
    fractions.m.selection == numerator.m.selection && !fractions.m.dirty)
    "Inspect both fractions without disturbing the tally or moving the caret"
  let viaMenu ← play numerator "<f10> <right> <right> <down> <down> <enter>"
  check (text viaMenu == text fractions && viaMenu.m.menu.isNone)
    "The View menu and Ctrl+P inspect the same kind"
  let plain ← play numerator "<c-2> <c-p>"
  check (!(plain.m.can .toggleProjection) && plain.m.preset == .plain)
    "The kind toggle leaves the Plain preset alone"
  let copied ← play tally (tap amount ++ " <c-u> <c-c>")
  let num ← firstTextPoint copied (.u64 1)
  let label ← play copied (tap num ++ " <c-u> <c-enter> note <enter>")
  let nestedTally ← play label "<c-v> <c-p>"
  check ((text nestedTally).contains "note: tally {amount: 7}" && !(text nestedTally).contains "fraction")
    "Inspect the nested tally without changing its enclosing fraction"
  for width in [320, 480, 1000, 1600] do
    let sized := nestedTally.step (.resize width 720)
    let hit := sized.page.pieces.any fun piece =>
      piece.fitted.placed.rooms.any fun (mark, at_, room) => Id.run do
        let some o := mark.stop? | return false
        unless o.kind == .label do return false
        let some (.key key) := o.path.getLast? | return false
        unless sized.m.doc.name? sized.m.library key == some "note" do return false
        let point : Point := ⟨at_.x + room.width.half, at_.y⟩
        return (Boxed.hitAt piece point).any fun h => h.target.path == o.path && h.target.kind == .value
    check (hit && (text sized).contains "note:" && wrong sized == []) s!"Expose the extra field at {width}"
  let outer ← play nestedTally "<c-u> <c-p>"
  check ((text outer).contains "fraction {over: 1, under: 2, note: tally {amount: 7}}")
    "Select the enclosing fraction and inspect both kinds"
  let both ← play outer "<c-z>"
  check (sameDocument label.m.doc tally.m.doc && sameDocument both.m.doc tally.m.doc &&
    both.m.preset == outer.m.preset && !(text both).contains "note:")
    "Undo the paste and its fresh label without undoing the view choices"
  let projected ← play both "<c-\\> <c-s-\\> <c-1>"
  check (projected.m.split == some (both.m.preset, true) && text projected == text tally)
    "Show the same document fully projected in the other pane"
  let justTally ← play projected "<c-s-\\> <c-p>"
  check ((text justTally).contains "tally {amount: 7}" && !(text justTally).contains "fraction" &&
    (← play justTally "<c-1>").m.preset == .all) "Restore one kind or reset the whole pane"
  let live ← play tally (tap amount ++ " <c-p> <c-a> 3 <c-p>")
  check (live.m.preset == .all && (text live).contains "Count  3  • • •" &&
    sameDocument (← play live "<c-z>").m.doc tally.m.doc) "Edit the record and restore its live projection"
  let changed ← play tally (tap amount ++ " <c-a> 3")
  check ((text changed).contains "Count  3  • • •" && !(text changed).contains "• • • •") "Redraw the tally"
  check (sameDocument (← play changed "<c-z>").m.doc tally.m.doc) "Undo a projected edit"
  let tree ← openExample "<c-6>"
  Walk.presets tree
  checkLayers rt check text tree
  let controls ← sectionArrow tree "Flowering tree"
  let closed ← play tree s!"@{controls.x.count},{controls.y.count}"
  check ((text closed).contains "▸ Flowering tree" && !(text closed).contains "trunk length =" &&
    (text closed).contains "▾ Program" && !closed.m.dirty && closed.m.undo.isEmpty) "Fold only the controls"
  let opened ← play closed "<space>"
  check (text opened == text tree && !opened.m.dirty) "Space reopens the section"
  let arrow ← sectionArrow opened "Program"
  let program ← play opened s!"@{arrow.x.count},{arrow.y.count}"
  check ((text program).contains "▸ Program" && (text program).contains "trunk length =" &&
    !(text program).contains "def sky (") "Fold only the program"
  let heading ← firstTextPoint closed (.text "Flowering tree")
  let title ← play closed s!"@{heading.x.count},{heading.y.count} <end> !"
  check ((text title).contains "▸ Flowering tree!") "Edit the folded title"
  let links := closed.presented.placed.flatMap fun (base,piece) =>
    piece.fitted.placed.rooms.flatMap fun (mark, at_, _) =>
      match mark with
      | .drawing links => links.filterMap fun l => do
        let .cell c := l.target | none
        guard (closed.m.doc.name? closed.m.library c == some "branch length")
        let .line x y x' y' .. := l.graphic | none
        let center : Point := ⟨Look.coordOffset l.density ((x+x')/2),
          Look.coordOffset l.density ((y+y')/2)⟩
        let p := base + at_ + center
        let screen := closed.origin + p
        guard (screen.x.count ≥ 0 && screen.y.count ≥ closed.bar.count &&
          screen.x.count < closed.width.count && screen.y.count < closed.height.count)
        guard ((Boxed.linkUnder closed.presented p).any (fun (target,_,_) => target == l.target))
        return screen
      | _ => []
  let some branch := links.head? | throw (IO.userError "Missing actual drawn branch link")
  let jumped ← play closed s!"@c:{branch.x.count},{branch.y.count}"
  let some header := closed.m.selection | throw (IO.userError "Section was not selected")
  check (jumped.m.selection.any (fun s => (header.path ++ [Step.key Kinds.sectionBody]).isPrefixOf s.path)
    && (text jumped).contains "▾ Flowering tree") "Follow a branch into the folded controls"
  check (text (← play jumped "<esc>") == text closed) "Restore the fold on leaving the body"
  let trunk ← firstTextPoint tree (.f64 97)
  let (x, y) := (trunk.x.count, trunk.y.count)
  let dragged ← play tree s!"@ch:{x},{y} ~{x+20},{y} ~{x+40},{y} ^"
  check (dragged.m.undo.length == 1 && !sameDocument dragged.m.doc tree.m.doc) "Scrub a number"
  check (sameDocument (← play dragged "<c-z>").m.doc tree.m.doc) "Undo the whole drag"
  checkScrubbing give check text play tree
  checkRefusedCut give check play blank
  checkCutTargets check play blank
  checkFields check text play
  checkLabels check text play
  checkSearch check play blank
  checkListGaps check play
  checkTracker give check text play

/-- Exercise the bundled examples at a fixed window size, including
pointer hits on the text and shapes they actually draw. Fail the run on
a missed interaction, a stranded selection or a stale page or scene. -/
unsafe def smoke (rt : Run.Runtime) (give : Outside.Effects) (start : Boxed.Window) : IO Unit := do
  let check (ok : Bool) (what : String) : IO Unit := do
    unless ok do throw (IO.userError what)
  let play (w : Boxed.Window) (keys : String) : IO Boxed.Window := do
    -- The helper starts from the supplied snapshot already drawn. A
    -- fixture may have obtained it by a direct resize or edit.
    let mut w := w.sent
    for event in script keys do
      let (next, problems) ← played give w [event]
      for problem in problems ++ wrong next do
        throw (IO.userError s!"{keys} — {problem}")
      w := next
    return w
  let text (w : Boxed.Window) :=
    String.intercalate "\n" (w.presented.pieces.flatMap fun p => plainOf p.fitted.placed)
  checkStorage check
  checkSubscripts check
  checkOpenLibraries check text
  checkAliases check
  for src in [Progred.Embedded.oddSquares, Progred.Embedded.printShop] do
    let .ok doc ← GidText.parse src | throw (IO.userError "Navigation example did not parse")
    Walk.presets (← Outside.given give (unseen {doc})).1
  let blank ← play start "%640,450 <c-n>"
  check ((text blank).contains "Tab") "Explain how to start an empty document"
  checkAuthoring check text play blank
  checkKindAuthoring check text play blank
  checkListReorder check play blank
  checkContextActions check play blank
  checkProjectionStarter check text play blank
  checkLayoutExpression check text play blank
  let nativeComputed := blank.edited ({blank.m with nativeLibraries := true} : Model).emitted
  checkComputedProjection rt check text play nativeComputed
  checkContainers check text play blank
  checkBlobs check text play blank
  checkCompletions check play blank
  checkTypeHints rt check play
  let emptyBook ← play blank "<enter> <enter> <esc>"
  check ((text emptyBook).contains "+ Add entry" && emptyBook.m.selection.isNone)
    "Leave a way back into the empty notebook after Escape"
  let p ← shownPoint emptyBook (·.contains "Add entry")
  let first ← play emptyBook (tap p)
  check ((first.laid.roomOf (.offer 0)).isSome && (← play emptyBook "<enter>").m.selection == first.m.selection)
    "Click or press Return to resume the notebook"
  checkOfferScroll check first
  let stock ← play first "{ sku <enter> \"Red <enter> <c-s> <enter>"
  let field ← play stock "<enter> qty <enter>"
  check (!field.m.dirty && sameDocument field.m.doc stock.m.doc && (text field).contains "qty:")
    "A new field name is visible without a write"
  let aborted ← play field "42 <esc>"
  check (text aborted == text stock && !aborted.m.dirty && sameDocument aborted.m.doc stock.m.doc &&
    aborted.m.undo.length == stock.m.undo.length) "Escape leaves no hidden definition or undo step"
  let filled ← play field "<enter> 12 <enter>"
  let removed ← play filled "<c-z>"
  check ((text filled).contains "qty: 12" && sameDocument removed.m.doc stock.m.doc &&
    text removed == text stock && !removed.m.dirty && sameDocument (← play removed "<c-s-z>").m.doc filled.m.doc)
    "Undo and redo a fresh label and its value together"
  let tags ← play filled "<enter> tags <enter> [ \"sale <enter> <enter> \"ABC <enter>"
  let loadedStock ← play tags "<c-s> <c-n> <c-o> untitled.gid <enter>"
  check (sameDocument tags.m.doc loadedStock.m.doc && (text loadedStock).contains "tags: [\"sale\", \"ABC\"]")
    "Save and reopen a nested list under a new label"
  Walk.navigation loadedStock
  let tooBig ← play first "18446744073709551616 <enter>"
  check (sameDocument tooBig.m.doc first.m.doc && tooBig.m.offers.isEmpty && tooBig.m.selection.any
    (fun s => s.editing.any (fun e => (tooBig.m.draftProblem? e).isSome)))
    "An oversized integer remains editable without wrapping or creating a named cell"
  let maximum ← play tooBig "<back> 5 <enter>"
  check ((text maximum).contains "18446744073709551615") "Accept the largest unsigned integer"
  let p ← shownPoint blank (·.contains "Click")
  let clicked ← play blank (tap p)
  check ((clicked.laid.roomOf (.offer 0)).isSome && !(text clicked).contains "Tab")
    "Click the starting prompt to open the picker"
  let sum ← play clicked "<enter> \"Shopping <enter> <enter> eva <enter> add <enter> 1 <enter> <tab> 2 <enter>"
  check ((text sum).contains "Shopping" && (text sum).contains "↦ 3 : Nat") "Evaluate a new notebook"
  let loaded ← play sum "<c-s> <enter> <c-n> <c-o> untitled.gid <enter>"
  check (sameDocument loaded.m.doc sum.m.doc && text loaded == text sum && !loaded.m.dirty)
    "Reopen the notebook with its evaluated result"
  let callee ← play blank "<tab> <enter> = <enter> call <enter> add"
  check ((text callee).contains "add {}" && !(text callee).contains "function: add" &&
    callee.m.offers.head?.any (·.detail == "function")) "Pick a function once in an explicit call"
  let plus ← play callee "<enter> 2 <enter> <tab> 3 <enter> <home> <left>"
  check ((text plus).contains "2 + 3 ↦ 5 : Nat") "Open the first argument of the existing call"
  let byTab ← play blank "<tab> <enter> = <tab> + <tab> 2 <tab> 3 <enter>"
  checkDiagnostics check play blank
  check (sameDocument byTab.m.doc plus.m.doc) "Tab fills a new call from the first argument"
  checkFocusedPane check text play blank byTab
  let decimalSum ← play byTab "<c-a> 4.5 <enter>"
  check ((text decimalSum).contains "↦ 6.5 : Float" &&
    sameDocument (← play decimalSum "<c-z>").m.doc byTab.m.doc)
    "Change an integer to a decimal live and undo the kind and value together"
  checkScrubMotion check text play blank
  let signed ← play byTab "<c-a> -3 <enter>"
  check ((text signed).contains "↦ -1 : Float") "Change the sign of an integer in place"
  let unfinished ← play byTab "<c-a> . <enter>"
  check (sameDocument unfinished.m.doc byTab.m.doc && unfinished.m.selection.any
    (fun s => s.editing.any (fun e => (unfinished.m.draftProblem? e).isSome)) &&
    (text (← play unfinished "5 <enter>")).contains "↦ 2.5 : Float")
    "A bare decimal point needs a digit and can be corrected after Return"
  -- Exercise a fresh clipboard before any copy, including the file prompt.
  let call ← play byTab "<c-u>"
  discard <| give.copy (.plain "")
  let emptyPaste ← play call "<c-v>"
  check (sameDocument emptyPaste.m.doc call.m.doc && emptyPaste.m.selection == call.m.selection &&
    emptyPaste.m.undo.length == call.m.undo.length) "An empty clipboard must not replace a calculation"
  let filePrompt ← play call "<c-s> <c-a>"
  check ((← play filePrompt "<c-v>").m.prompt == filePrompt.m.prompt) "Keep the selected filename on empty paste"
  let customer ← play blank "<tab> <enter> \"ACME <space> \"East\" <space> desk\" <enter> <c-s> <enter> <c-a>"
  let selected ← play customer "<c-v>"
  check (selected.m.typedSelected == some "ACME \"East\" desk" && !selected.m.dirty)
    "Preserve interior quotes and keep the text selected on empty paste"
  let spelling ← play blank "<tab> <enter> = <tab> add"
  let cut ← play blank "<enter> <enter> \"hello <enter> <c-x>"
  let p ← placedMarkPoint cut (fun mark => mark.stop?.any (fun o => o.kind == .hole || o.kind == .entryPoint))
  let slot ← play cut (tap p)
  check (!slot.m.offers.isEmpty && slot.m.selection.any (·.anchor.isSome))
    "Click the hole left by cutting a notebook entry to reopen its picker"
  let replaced ← play slot "\"world <enter>"
  check ((text replaced).contains "world") "Fill the reopened notebook slot"
  let query ← play spelling "<c-a> <c-x> <c-v>"
  check (query.m.selection == spelling.m.selection && sameDocument query.m.doc spelling.m.doc &&
    query.m.offers.head?.any (·.detail == "call")) "Pasting a cut query keeps the completion list open"
  let receipt ← play query "<tab> 21 <tab> 7 <enter> <c-u> <c-s> <enter>"
  let identical ← play receipt "<c-c> <c-v>"
  check ((text identical).contains "↦ 28 : Nat" && !identical.m.dirty &&
    identical.m.undo.length == receipt.m.undo.length) "Pasting the same call makes no edit"
  let edited ← play customer "<end> !"
  let unchanged ← play edited "<c-z> <c-a> <c-c> <c-v>"
  check (!unchanged.m.dirty && unchanged.m.typedSelected.isNone &&
    sameDocument (← play unchanged "<c-s-z>").m.doc edited.m.doc) "An identical paste keeps redo available"
  let exact ← play blank "<tab> <enter> 1.123456789 <enter> <c-s> <enter>"
  let decimal ← play exact "<c-a> <c-c> <c-v>"
  check (!decimal.m.dirty && sameDocument exact.m.doc decimal.m.doc)
    "Pasting a displayed decimal over itself preserves the stored precision"

  let evaluation ← play call "<c-u>"
  check (call.m.selection.bind (fun s => (call.m.at? s.path).bind Value.kind?) == some Kinds.call &&
    evaluation.m.selection.bind (fun s => (evaluation.m.at? s.path).bind Value.kind?) == some Kinds.evaluation &&
    !(evaluation.m.can .selectParent) && (← play evaluation "<c-u>").m.selection == evaluation.m.selection)
    "Select the call, then its evaluation, stopping at the top of the notebook"
  let duplicate ← play call "<c-c> <c-u> <enter> = <tab> <c-v>"
  check (((text duplicate).splitOn "2 + 3 ↦ 5 : Nat").length == 3) "Copy a calculation by selecting its parent"
  let explicit ← play callee "<tab> 2 <tab> 3 <enter>"
  check (sameDocument explicit.m.doc plus.m.doc) "Tab after choosing a function also fills its first argument"
  let changing ← play plus "mul"
  check ((text changing).contains "2 mul 3" && sameDocument changing.m.doc plus.m.doc)
    "Show the query at the operator without committing it"
  let cancelled ← play changing "<esc>"
  check (text cancelled == text plus && sameDocument cancelled.m.doc plus.m.doc)
    "Escape restores the operator"
  let times ← play cancelled "* <enter>"
  check ((text times).contains "2 * 3 ↦ 6 : Nat") "Changing the operator keeps both operands"
  let sumAgain ← play times "<c-z>"
  check (sameDocument sumAgain.m.doc plus.m.doc && text sumAgain == text plus)
    "Undo the entire operator replacement in one step"
  check (sameDocument (← play sumAgain "<c-s-z>").m.doc times.m.doc) "Redo the operator replacement"
  -- Switch through a non-infix call so both operators have stored operands.
  let extra ← play plus "range <tab> 4 <enter> <home> <left> * <tab> 5 <tab> 6 <enter> <home> <left>"
  let occupied ← play extra "+ <enter>"
  check ((text occupied).contains "2 + 3" && (text occupied).contains "a: 5" &&
    (text occupied).contains "b: 6" && (text occupied).contains "count: 4" &&
    sameDocument (← play occupied "<c-z>").m.doc extra.m.doc)
    "Keep existing operands, expose the other values and undo without losing a field"
  let odd ← play blank ("<tab> <enter> \"Odd <enter> <enter> lam <enter> odd <enter> <tab> n <enter>" ++
    " : Nat <enter> : Bool <enter> <tab> = <enter> % <enter> n <enter> <tab> 2 <enter> <tab> 1 <enter>")
  let square ← play odd ("<enter> lam <enter> square <enter> <tab> n <enter> : Nat <enter>" ++
    " : Nat <enter> <tab> * <enter> n <enter> <tab> n <enter>")
  let combine ← play square "<enter> = <enter> fold <enter>"
  check ((combine.m.offers.take 2).map (fun o => (o.text, o.detail)) ==
    [("odd", "function"), ("square", "function")]) "Suggest the document's functions by name before typing"
  let squares ← play combine ("+ <enter> <tab> 0 <enter> <tab> map <enter> square <enter>" ++
    " <tab> filter <enter> odd <enter> <tab> range <enter> 10 <enter>")
  check ((text squares).contains "↦ 165 : Nat") "Pass functions to fold, map and filter"
  check ((text (← play squares "<c-a> 12")).contains "↦ 286 : Nat") "Recompute the sum of odd squares"
  -- Build two functions with distinct cells for identical parameter names.
  let subtotal ← play blank ("%720,470 <tab> <enter> \"Print <space> shop <enter> <enter> lam <enter> subtotal <enter>" ++
    " <tab> copies <enter> : Nat <enter> <tab> price <enter> : Nat <enter>" ++
    " : Nat <enter> <tab> mul <enter> copies <enter> <tab> price <enter>")
  check ((text subtotal).contains "price : Nat) : Nat") "A second colon sets the function's return type"
  let header ← play subtotal ("<enter> lam <enter> quote <enter> <tab> copies <enter> : Nat <enter>" ++
    " <tab> price <enter> : Nat <enter> <tab> setup <enter> : Nat <enter> <tab> <tab>")
  let choosing ← play header "let <enter> base <enter> <tab> subtotal <enter> copies"
  check (choosing.m.offers.head?.any fun o => o.text == "copies" && o.detail == "local")
    "Offer the current function's parameter before other cells named copies"
  let quoteFn ← play choosing ("<enter> <tab> price <enter> <tab> add <enter> setup <enter>" ++
    " <tab> if <enter> less <enter> copies <enter> <tab> 50 <enter> <tab> base <enter>" ++
    " <tab> divide <enter> mul <enter> base <enter> <tab> 9 <enter> <tab> 10 <enter>")
  let order (n : Nat) := s!"<enter> eva <enter> quote <enter> {n} <enter> <tab> 25 <enter> <tab> 300 <enter>"
  let shop ← play quoteFn (String.intercalate " " ([49, 50, 100].map order))
  let totals (w : Boxed.Window) (middle : Nat) :=
    let page := text w
    [1525, middle, 2550].all fun n => page.contains s!"↦ {n} : Nat"
  check (totals shop 1425) "Apply the discount starting at exactly 50 copies"
  checkGraph check text play shop
  let direct ← play shop "<enter> = <tab> sbttl <tab> 14 <tab> 25 <enter>"
  check ((text direct).contains "subtotal 14 25 ↦ 350 : Nat")
    "Use an abbreviated function name in a new calculation"
  let point ← firstTextPoint shop (.u64 50) (·.contains (.key Kinds.body))
  let threshold ← play shop s!"@{point.x.count},{point.y.count} <c-a> 51"
  check (totals threshold 1550) "Changing the threshold updates the affected quote"
  let restoredShop ← play threshold "<c-z>"
  check (sameDocument restoredShop.m.doc shop.m.doc && totals restoredShop 1425) "Undo the threshold edit"
  let point ← firstTextPoint restoredShop (.text "copies") (fun path => path.contains (.key Kinds.params) &&
    (restoredShop.m.at? (path.take 2)).any (fun v => match v with
      | .cell c => restoredShop.m.doc.name? restoredShop.m.library c == some "quote"
      | _ => false))
  let renamed ← play restoredShop s!"@{point.x.count},{point.y.count} <c-a> quantity"
  check (totals renamed 1425 && (text renamed).contains "subtotal quantity price" &&
    (text renamed).contains "quote 49 25 300" && (text renamed).contains "quantity < 50")
    "Rename a parameter in place without replacing its cell or renaming the other function's parameter"
  let reload ← play renamed "<c-s> <enter> <c-n> <c-o> untitled.gid <enter>"
  check (sameDocument reload.m.doc renamed.m.doc && totals reload 1425)
    "Reopen the program with its parameter references intact"
  let nested ← play header ("let <enter> copies <enter> : Nat <enter> <tab> add <enter> copies <enter>" ++
    " <tab> 1 <enter> <tab> subtotal <enter> copies")
  check ((text nested).contains "let copies : Nat" &&
    (nested.m.offers.take 2).map (·.detail) == ["local", "outer"]) "Distinguish the shadowed parameter"
  let shadow ← play nested ("<enter> <tab> price <enter> " ++ order 100)
  check ((text shadow).contains "↦ 2525 : Nat") "A let shadows the parameter in its body only"
  let note ← play start "<c-n> <tab> note <enter> \"hello <enter>"
  let pasted ← play note "<c-a> <c-c> <end> <c-v>"
  check ((text pasted).contains "hellohello") "Paste into a text line"
  let undo ← play pasted "<c-z>"
  check (sameDocument undo.m.doc note.m.doc) "Undo a paste"
  let redo ← play undo "<c-s-z>"
  check (sameDocument redo.m.doc pasted.m.doc) "Redo a paste"
  let discard ← play redo "<c-n>"
  check (discard.m.prompt.isSome && sameDocument discard.m.doc pasted.m.doc) "Ask before replacing edits"
  let saved ← play discard "<esc> <c-s> <enter>"
  check (!saved.m.dirty && saved.m.file == some "untitled.gid") "Save the notebook"
  let reopened ← play saved "<c-n> <c-o> untitled.gid <enter>"
  check (sameDocument reopened.m.doc pasted.m.doc && reopened.m.undo.isEmpty) "Reopen the saved document"
  let checkpoint ← play note "abc <c-s> <enter>"
  let continued ← play checkpoint "xyz"
  check (continued.m.dirty && (text continued).contains "helloabcxyz") "Keep typing after Save"
  let back ← play continued "<c-z>"
  check (!back.m.dirty && sameDocument back.m.doc checkpoint.m.doc) "Undo stops at Save"
  check ((← play back "<c-n>").m.prompt.isNone) "No discard prompt at the saved version"
  let earlier ← play back "<c-z>"
  check (earlier.m.dirty && sameDocument earlier.m.doc note.m.doc) "Undo past Save"
  let forward ← play earlier "<c-s-z>"
  check (!forward.m.dirty && sameDocument forward.m.doc checkpoint.m.doc) "Redo to Save"
  let branch ← play earlier "xyz"
  check (branch.m.dirty && branch.m.redo.isEmpty && (← play branch "<c-n>").m.prompt.isSome)
    "An edit replacing saved history must still ask before discard"
  let moved ← play note "abc <left> ! <c-z>"
  check (sameDocument moved.m.doc checkpoint.m.doc) "Moving the caret ends a run of typing"
  let multiline ← play note "<s-enter> world"
  check ((text multiline).contains "hello" && (text multiline).contains "world" &&
    !(text multiline).contains "hello\"" && !(text multiline).contains "world\"")
    "Notebook prose never adds literal quotes"
  let quoted ← play blank "<tab> <enter> { message <enter> \"hello <enter> <s-enter> world"
  check ((text quoted).contains "world\"" && !(text quoted).contains "hello\"")
    "An ordinary graph string retains its closing quote on the last line"
  let fieldText (w : Boxed.Window) :=
    (Boxed.typing w.m w.presented).map fun (f, _, _) => f.text
  check (fieldText (← play multiline "<home> X") == some "hello\nXworld") "Home stays on this row"
  check (fieldText (← play multiline "<s-home> X") == some "hello\nX") "Select back to this row's start"
  check (fieldText (← play multiline "<c-home> <end> X") == some "helloX\nworld") "End stays on this row"
  check (fieldText (← play multiline "<c-home> X <c-end> Y") == some "Xhello\nworldY")
    "Ctrl+Home and Ctrl+End reach the whole field"
  let accent ← play note "<c-a> éclair <s-enter> z <up> X"
  check (fieldText accent == some "éXclair\nz") "Up keeps a combining accent with its letter"
  let narrow ← play note "<c-a> iiiiii <s-enter> W <up> X"
  check (fieldText narrow == some "iiiiXii\nW")
    "Up uses the drawn horizontal position in a proportional font"
  let short ← play note "<s-enter> i <s-enter> hello <up>"
  check (fieldText (← play short "<up> X") == some "helloX\ni\nhello")
    "Crossing a short row keeps the original horizontal position"
  check (fieldText (← play short "<home> <up> X") == some "Xhello\ni\nhello")
    "Home resets the horizontal position for the next Up"
  check (fieldText (← play multiline "<s-up> <s-down> X") == some "hello\nworldX")
    "Reversing a vertical selection returns to its anchor"
  let cut ← play multiline "<c-a> <c-x>"
  check (!(text cut).contains "hello" && !(text cut).contains "world") "Cut all lines"
  let restored ← play cut "<c-v>"
  check (sameDocument restored.m.doc multiline.m.doc) "Paste all lines"
  let untyped ← play restored "! <c-z>"
  check (sameDocument untyped.m.doc multiline.m.doc) "Typing after paste is separate"
  let unpasted ← play untyped "<c-z>"
  check (sameDocument unpasted.m.doc cut.m.doc) "Undo paste without undoing cut"
  check (sameDocument (← play unpasted "<c-z>").m.doc multiline.m.doc) "Undo cut without undoing typing"
  let openExample (keys : String) := play start ("%640,450 " ++ keys)
  let tour ← openExample "<c-4>"
  check ((text tour).contains "Progred, in Lean") "Open the tour"
  checkCards check play blank tour
  Walk.presets tour
  let menu ← play tour "<f10> <right>"
  check (menu.m.menu.map Prod.fst == some 1) "Reach Edit from the keyboard"
  let split ← play menu "<esc> <c-\\> <c-s-\\>"
  check (split.m.split == some (.all, true) && split.m.preset == .raw) "Switch to the raw pane"
  let wheeled ← play split "<wheel-down> <wheel-down> <wheel-down>"
  check (wheeled.otherScroll.count > 0 && wheeled.scroll == split.scroll) "Scroll only the inactive pane"
  let fresh ← play wheeled "<c-n>"
  check (fresh.scroll == 0 && fresh.otherScroll == 0 && fresh.m.split.isSome) "New resets both panes"
  let resized ← play wheeled "%640,2000"
  check (resized.otherScroll == 0) "A resized pane cannot scroll past the end"
  let some k := fresh.other | throw (IO.userError "Missing second pane")
  let otherPage : Boxed.Page := ⟨k.pieces⟩
  let inactive := otherPage.presented (fresh.viewAt fresh.otherOrigin)
  let p ← shownPointIn inactive fresh.otherOrigin (·.contains "Click")
  let overStart ← play fresh s!"~{p.x.count},{p.y.count}"
  let hover := overStart.hovered ⟨inactive, overStart.otherOrigin, overStart.laid.overs⟩ true
  check (hover.isSome && (overStart.hovered overStart.laid).isNone) "Preview a click in the inactive pane"
  let switched ← play overStart (tap p)
  check (switched.m.preset == .all && (switched.laid.roomOf (.offer 0)).isSome)
    "Click a starting prompt in the inactive pane"
  let wide ← play blank "<c-\\> <c-s-\\> <c-1> <tab> <enter> \"abcdefghijklmnopqrstuvwxyz0123456789abcdefghijklmnopqrstuvwxyz <enter>"
  let caretVisible (w : Boxed.Window) := (Boxed.typing w.m w.presented).any fun (f, at_, _) =>
    let x := w.origin.x + at_.x + Boxed.caretAlong w.look f.text f.caret
    w.activeX.count ≤ x.count && x.count < (w.activeX + w.width.half).count
  check (wide.across.count > 0 && wide.otherAcross == 0 && caretVisible wide) "Keep typing in the right pane"
  let panned ← play wide "<wheel-right>"
  check (panned.otherAcross.count > 0 && panned.across == wide.across) "Pan only the inactive pane"
  let some k := panned.other | throw (IO.userError "Missing panned pane")
  let page : Boxed.Page := ⟨k.pieces⟩
  let at_ ← shownPointIn (page.presented (panned.viewAt panned.otherOrigin)) panned.otherOrigin (·.contains "abcdefghijklmnopqrstuvwxyz")
  let inText : Point := ⟨panned.otherX + panned.sideMargin + panned.d.px 25, at_.y⟩
  let other ← play panned (tap inText ++ " <end>")
  check (other.activeX == 0 && caretVisible other && other.otherAcross == wide.across)
    "Keep the previous pane's position when clicking across the divider"
  let home ← play other "<home>"
  check (home.across == 0 && home.otherAcross == wide.across && caretVisible home) "Home pans only this pane"
  let shortened ← play home "<c-a> x"
  check (shortened.otherAcross == 0 && caretVisible shortened) "Shortening the line brings both panes back"
  let undone ← play shortened "<c-z>"
  check (sameDocument undone.m.doc wide.m.doc && caretVisible undone) "Undo shows the caret on the restored line"
  let picker ← play tour "<s-tab> <down> <down> <down> <down> <down>"
  check (picker.m.selection.bind (·.anchor) == some Display.entriesPath) "Shift+Tab starts at the end"
  let small ← play picker "%550,158"
  for w in [picker, small] do
    let some (at_, room) := w.laid.roomOf (.offer 4) | throw (IO.userError "Missing chosen offer")
    check ((at_.y - room.ascent).count ≥ w.bar.count && (at_.y + room.descent).count ≤ w.height.count)
      "Chosen offer is outside the window"
    let x := (at_.x + room.width.half).count
    let picked ← play w s!"@{x},{at_.y.count}"
    check (picked.m.dirty && !picked.m.undo.isEmpty) "Click the chosen offer"
    check (sameDocument (← play picked "<c-z>").m.doc tour.m.doc) "Undo the insertion"
  checkDomainDesign rt give check text play blank openExample
  IO.println "Editor examples passed"

/-- With arguments, plays each as a step, from an empty document, or from
the file that's the first argument; with none, plays the walk below.
With `walk`, try Tab and arrows at three widths in every preset.
With `smoke`, exercise the editor and the example documents. With
`fuzz`, a number of runs and a seed, plays forty steps at random each run,
then takes every step back, and says what went wrong; and with
`candidates` too, how the candidate laws fared. With `unwind`, plays
the steps after it, takes every step back, and says whether that's the
document it began from. -/
unsafe def main (args : List String) : IO Unit := do
  let rt ← Run.Runtime.load
  let memo ← IO.mkRef []
  let projections ← IO.mkRef ({} : Outside.Projections)
  let clipboard ← Outside.Clipboard.inMemory
  -- As in the window, explicit libraries are read once before play starts.
  let mut remaining := args
  let mut libs := []
  -- Accept a legacy test command but it never controls rendering.
  if remaining.head? == some "--slim" then remaining := remaining.drop 1
  while remaining.head? == some "--lib" do
    let _ :: path :: rest := remaining | throw (IO.userError "--lib needs a .gid file")
    libs := path :: libs
    remaining := rest
  let flags ← Outside.loadLibraries Outside.Files.onDisk "" libs.reverse
  -- A file before the keys is the document to start from.
  let (doc, args) ← match remaining with
    | path :: rest =>
      if path.endsWith ".gid" then
        match ← GidText.parse (← IO.FS.readFile path) with
        | .ok d => pure (d, rest)
        | .error e => throw (IO.userError s!"{path}: {e}")
      else pure (({} : Document), remaining)
    | [] => pure (({} : Document), remaining)
  let baseDir := (remaining.head?.map Model.folderOf).getD ""
  let libraries ← if LibraryAttach.hasStatic doc then do
      let some file := remaining.head? | throw (IO.userError "Static libraries require a saved graph")
      match ← Outside.loadDocumentLibraries Outside.Files.onDisk file doc flags.cells with
      | .ok libraries => pure libraries
      | .error e => throw (IO.userError e)
    else Outside.loadLibraries Outside.Files.onDisk baseDir doc.libraryPaths
  let extra := Library.merge flags.cells libraries.cells
  let words := args.filter (· != "")
  -- Files that are only in memory. In a fuzz, one that was never written reads as the document begun
  -- from, so that what's opened is a document.
  let files ← Outside.Files.inMemory
    (if words.head? == some "fuzz" then some (GidText.write doc Builtin.library) else none)
  let give := Outside.edits rt (← IO.mkRef {}) memo projections files .none clipboard
  let give2 := Outside.edits rt (← IO.mkRef {}) (← IO.mkRef []) (← IO.mkRef {}) files .none clipboard
  let tally : Tally ← IO.mkRef []
  let looking := words.contains "candidates"
  let start : IO Boxed.Window := do
    let m : Model := {
      doc, folds := {left := LeanData.initialFolds doc}, preset := .all, sessionLib := flags.cells, sessionSources := flags.sources,
      documentSources := libraries.sources, extraLib := ⟨extra⟩ }
    return (← Outside.given give (unseen m)).1.sent
  -- Every step taken back: Escape leaves a menu or a prompt, and again leaves what's being typed.
  let unwound (w : Boxed.Window) : IO Boxed.Window := do
    let mut w := w
    let mut steps := 0
    while steps < 200 && (steps < 2 || !w.m.undo.isEmpty) do
      w := (← played give w (script (if steps < 2 then "<esc>" else "<c-z>"))).1
      steps := steps + 1
    return w
  if words.head? == some "walk" then
    return ← Walk.presets (← start)
  if words.head? == some "walk-slim" then
    return ← Walk.navigation (← start)
  if words.head? == some "smoke" then
    unless args == ["smoke"] do throw (IO.userError "Usage: progred_play smoke")
    smoke rt give (← start)
    checkLibraryAttach rt ".lake/build/library-smoke"
    return ← checkLibraryExport rt ".lake/build/library-export-smoke"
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
          if looking then candidates tally give2 clipboard w e next s!"seed {seed + r}: {" ".intercalate done}"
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
      if looking then tabsVisit tally w s!"seed {seed + r}: {" ".intercalate done}"
      -- Every step taken back gives the document the run began from.
      if !failed then
        w ← unwound w
        if !sameDocument w.m.doc base then
          bad := bad + 1
          IO.println s!"seed {seed + r}: every step taken back doesn't give the document back, after: {" ".intercalate done}"
    IO.println s!"{runs} runs of forty steps, {bad} with something wrong"
    for (name, tried, failed, first) in (← tally.get).toArray.qsort (fun a b => a.1 < b.1) do
      IO.println s!"{name}: tried {tried}, failed {failed}{if first.isEmpty then "" else "\n    first: " ++ first}"
    return
  if words.head? == some "library-test" then
    return ← checkLibraryAttach rt ((words[1]?.map System.FilePath.mk).getD ".lake/build/library-evidence")
  if words.head? == some "library-export-test" then
    return ← checkLibraryExport rt ((words[1]?.map System.FilePath.mk).getD ".lake/build/library-export-evidence")
  if ["kind-test", "reorder-test", "context-test", "starter-test", "layout-test", "computed-projection-test"].contains (words.headD "") then
    let check (ok : Bool) (message : String) : IO Unit := unless ok do throw (IO.userError message)
    let play (w : Boxed.Window) (keys : String) : IO Boxed.Window := do
      let mut w := w.sent
      for event in script keys do
        let (next, problems) ← played give w [event]
        for problem in problems ++ wrong next do throw (IO.userError s!"{keys} — {problem}")
        w := next
      return w
    let text (w : Boxed.Window) :=
      String.intercalate "\n" (w.presented.pieces.flatMap fun p => plainOf p.fitted.placed)
    let blank ← start
    if words.head? == some "computed-projection-test" then
      let nativeBlank := blank.edited ({blank.m with nativeLibraries := true} : Model).emitted
      return ← checkComputedProjection rt check text play nativeBlank (words[1]?.map System.FilePath.mk)
    checkKindAuthoring check text play blank (words[1]?.map System.FilePath.mk)
    if words.head? != some "kind-test" then checkListReorder check play blank (words[1]?.map System.FilePath.mk)
    if ["context-test", "starter-test", "layout-test"].contains (words.headD "") then checkContextActions check play blank (words[1]?.map System.FilePath.mk)
    if ["starter-test", "layout-test"].contains (words.headD "") then checkProjectionStarter check text play blank (words[1]?.map System.FilePath.mk)
    if words.head? == some "layout-test" then checkLayoutExpression check text play blank (words[1]?.map System.FilePath.mk)
    return
  if words.head? == some "append-test" then
    let some domain := words[1]? | throw (IO.userError "append-test expects evidence or layers")
    checkAppend give files (← start) domain
    return
  if words.head? == some "choice-test" then
    let some wanted := words[1]?.bind String.toNat? | throw (IO.userError "choice-test needs a control count")
    checkChoices give (← start) wanted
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
      "<enter> lam <enter> fact <enter> <tab> n <enter> : Nat <enter> : Nat <enter> <tab> if <enter> equ <enter> n <enter> <tab> 0 <enter> <tab> 1 <enter> <tab> mul <enter> n <enter> <tab> fact <enter> sub <enter> n <enter> <tab> 1 <enter>"),
    ("and an evaluation of it", script "<up> <enter> eva <enter> fact <enter> 10 <enter>")]
  for (name, es) in steps do
    w := (← played give w es).1
    IO.println s!"-- {name}"
    show_ w
  discard <| clipboard.set (.plain "from elsewhere")
  w := (← played give w (enter ++ type "\"" ++ key 'v'.toNat.toUInt32 2 ++ enter)).1
  IO.println "-- text from elsewhere pasted as a new entry"
  show_ w
  IO.println "-- as a file"
  IO.println (GidText.write w.m.doc w.m.library)
