import Progred.Form
import Progred.Colors
import Progred.Editing

/-!
What's over the document, as boxes: the card of offers for what's being
typed, the menu bar and the menu that's open, and the card a prompt asks
on. Each is a box of its own, with its own size, and no part of the
document's: the window places it, from the room of what it's for.

Their boxes are marked with what a press on them is (`Target`), in the
words the editor's handlers are told it in.
-/

namespace Progred

open Deui Deui.Boxes

namespace Look

variable {M : Type}

def wide (l : Look) (text : String) : Pixels := Font.sans.advance l.size text

/-- Text of the editor's, by where its baseline starts. -/
def words (l : Look) (x : Offset) (face : Face) (text : String) : Shape :=
  .text ⟨x, 0⟩ .sans l.size (l.color face) text

/-- A leaf `width` wide and `high` high, a line of text's baseline where
it is with the line in the middle. -/
def band (l : Look) (width : Pixels) (high : Nat) (draw : Extent → List Shape) : Box M :=
  let ascent := Font.sans.ascent l.size
  let descent := Font.sans.descent l.size
  let spare := l.density.px high - (ascent + descent)
  .leaf ⟨width, ascent + spare.half, descent + (spare - spare.half)⟩ draw

/-- A card: what's on it, on the card's color with a line round it. -/
def carded (l : Look) (kid : Box M) : Box M :=
  let line := l.density.px 1
  .layers [
    .leaf ⟨0, 0, 0⟩ fun given =>
      let top : Offset := -(given.ascent : Offset)
      [.fill (rectangle 0 top given.width given.height) (l.color .delimiter),
       .fill (rectangle line (top + line) (given.width - line - line) (given.height - line - line)) Editor.card],
    .pad line line line line kid]

end Look

namespace Boxed

/-- What a box over the document is marked with. -/
inductive Target where
  /-- An offer of the picker's, by its place among them. -/
  | offer (index : Nat)
  /-- Something of the menu bar's, as `Model.menuPressed` is told of it:
  a heading by its place, the bar, the open menu, or one of its entries. -/
  | menu (on : Nat)
  /-- Something of a prompt's, as `Model.promptPressed` is told of it: one
  of its buttons, or the path it asks for. -/
  | prompt (on : Nat)
  deriving DecidableEq, Inhabited

/-- All of a room filled. -/
def filled (given : Extent) (color : UInt32) : Shape :=
  .fill (rectangle 0 (-(given.ascent : Offset)) given.width given.height) color

/-- One under another, the first's baseline the column's. -/
def stack {M : Type} (gap : Pixels) : List (Box M) → Box M
  | [] => .leaf ⟨0, 0, 0⟩ fun _ => []
  | first :: rest => .column gap [] first rest

/-! ## The offers -/

/-- Underline the matching letters using the carets of the full shaped label. -/
private def matchesIn (l : Look) (query : String) (o : Model.Offer) (label : String) : List Shape :=
  match Model.nameMatch? query o.text with
  | none => []
  | some hit =>
    let carets := Font.sans.caretsAt l.size label
    let start := if o.isNew then "new ".length else 0
    hit.positions.map fun i =>
      let left := carets.getD (start + i) 0
      let right := carets.getD (start + i + 1) left
      .fill (rectangle (l.density.px 8 + left) (l.density.px 2) (right - left)
        (l.density.px 1)) (l.color .name)

/-- The card of offers for what's being typed: up to 8, the chosen one
marked, each with what it is at its right. None, where nothing's
offered. -/
def offersCard (l : Look) (m : Model) (capacity : Nat) (start : Option Nat) : Option (Box Target) :=
  match m.selection.bind (·.editing) with
  | some e =>
    let offers := if e.picker then Model.offers m else []
    if offers.isEmpty then
      (m.draftProblem? e).map fun message =>
        l.carded (l.band (l.wide message + l.density.px 16) Model.lineHeight fun _ =>
          [l.words (l.density.px 8) .error message])
    else
      let rows := min 8 (max 1 capacity)
      let from_ := min (offers.length - rows) (start.getD (e.choice + 1 - rows))
      let shown := (offers.drop from_).take rows
      let name (o : Model.Offer) : String := if o.isNew then "new " ++ o.text else o.text
      let width := shown.foldl (fun acc o => max acc (l.wide (name o) + l.wide o.detail + l.density.px 40))
        (l.density.px 220)
      let query := match e with
        | .query field _ => field.text
        | _ => ""
      let rows := shown.zipIdx.map fun (o, i) =>
        Box.marked (Target.offer (from_ + i)) <| l.band width Model.lineHeight fun given =>
          (if from_ + i == e.choice then [filled given Editor.chosen] else []) ++
            matchesIn l query o (name o) ++
            [l.words (l.density.px 8) (if o.isNew then .dim else .ink) (name o),
             l.words (given.width - (l.wide o.detail + l.density.px 8)) .dim o.detail]
      some (l.carded (stack 0 rows))
  | none => none

/-! ## The menu bar -/

/-- A heading of the bar's: the menu's name, marked when it's the one
that's open. -/
def heading (l : Look) (i : Nat) (menu : Menu) (opened : Bool) : Box Target :=
  .marked (.menu i) <| l.band (l.wide menu.label + l.density.px 18) Model.bar fun given =>
    (if opened then
        [Shape.fill (rectangle 0 (l.density.px 2 - (given.ascent : Offset)) given.width
          (given.height - l.density.px 5)) Editor.chosen]
      else []) ++
      [l.words (l.density.px 9) .ink menu.label]

/-- The menu bar, `width` wide: a heading for each menu, and at the
right the file's name, with a dot before it when the document has
changes that aren't saved. -/
def menuBar (l : Look) (width : Pixels) (m : Model) : Box Target :=
  let d := l.density
  let headings := Menu.all.zipIdx.map fun (menu, i) => heading l i menu (m.menu.map (·.1) == some i)
  let back := Box.marked (Target.menu Menu.backTag) <|
    l.band (l.wide "← Back" + d.px 18) Model.bar fun _ => [l.words (d.px 9) .name "← Back"]
  let headings := if m.trail.isEmpty then headings else back :: headings
  let used := d.px 4 + (Extent.beside .baseline 0 (Box.naturals headings)).width
  let name := (m.file.map Model.nameOf).getD "untitled"
  let name := match m.focus.map (·.place.start) with
    | some (.cell c) =>
      let readOnly := if (m.doc.definition? c).isSome then "" else " (read-only)"
      m.doc.shown m.library c ++ readOnly ++ "  ·  " ++ name
    | _ => name
  let nameAt := width - min width (l.wide name + d.px 14)
  .marked (.menu Menu.barTag) <| .layers [
    l.band width Model.bar fun given =>
      let top : Offset := -(given.ascent : Offset)
      [filled given Editor.barColor,
       .fill (rectangle 0 (top + given.height - d.px 1) given.width (d.px 1)) (l.color .delimiter)] ++
        (if nameAt < used + d.px 28 then []
          else
            (if m.dirty then
                [Shape.fill (rectangle ((nameAt : Offset) - d.px 14) (top + d.px 10) (d.px 7) (d.px 7)) (l.color .dim)]
              else []) ++
              [l.words nameAt .dim name]),
    .pad (d.px 4) 0 0 0 (.row .baseline 0 headings)]

/-- An open menu: a row for each command with its key at the right, the
one the pointer or the keys are on marked, those that can't be done
dimmed and not to be pressed, and a line between groups. -/
def menuCard (l : Look) (m : Model) (menu : Menu) (cursor : Option Nat) (enabled : List Bool) : Box Target :=
  let d := l.density
  let commands := menu.commands
  let toggleLabel := if commands.contains .toggleProjection then
      match m.projectionKind? with
      | some k =>
        let name := m.doc.shown m.library k
        let name := if l.wide name > d.px 160 || name.contains '\n' then k.short else name
        if m.preset.hiddenKinds.contains k then "Use Projection · " ++ name else "Show Fields · " ++ name
      | none => Command.toggleProjection.label
    else Command.toggleProjection.label
  let label := fun (c : Command) => if c == .toggleProjection then toggleLabel else c.label
  let width := (commands.map fun c => l.wide (label c) + l.wide c.shortcutLabel + d.px 52).foldl max (d.px 140)
  -- Each entry, with its place among the commands.
  let rows := (menu.entries.foldl (fun (acc : List (Box Target) × Nat) e =>
    match e with
    | .separator =>
      (acc.1 ++ [.leaf ⟨width, 0, d.px 9⟩ fun given =>
        [.fill (rectangle (d.px 6) (d.px 4) (given.width - d.px 12) (d.px 1)) (l.color .delimiter)]], acc.2)
    | .command c =>
      let k := acc.2
      let can := enabled.getD k false
      let row : Box Target := l.band width Model.lineHeight fun given =>
        (if cursor == some k && can then
            [Shape.fill (rectangle (d.px 2) (-(given.ascent : Offset)) (given.width - d.px 4) given.height)
              Editor.chosen]
          else []) ++
          [l.words (d.px 10) (if can then .ink else .delimiter) (label c),
           l.words (given.width - (l.wide c.shortcutLabel + d.px 10)) (if can then .dim else .delimiter)
             c.shortcutLabel]
      (acc.1 ++ [if can then .marked (.menu (Menu.entryTag + k)) row else row], k + 1)) ([], 0)).1
  .marked (.menu Menu.popupTag) (l.carded (.pad 0 (d.px 4) 0 (d.px 4) (stack 0 rows)))

/-! ## A prompt -/

/-- A button: its name on a card. The one that Return takes is marked. -/
def button (l : Look) (label : String) (on : Nat) (main : Bool) : Box Target :=
  let d := l.density
  .marked (.prompt on) <| l.band (l.wide label + d.px 24) (Model.lineHeight + 4) fun given =>
    let top : Offset := -(given.ascent : Offset)
    [filled given (l.color .delimiter),
     .fill (rectangle (d.px 1) (top + d.px 1) (given.width - d.px 2) (given.height - d.px 2))
       (if main then Editor.chosen else Editor.paper),
     l.words (d.px 12) .ink label]

/-- What's inside a prompt's card stands in from its sides by this. -/
def cardPad : Nat := 14

/-- And a path's text stands in from its field's by this. -/
def fieldPad : Nat := 6

/-- The path a prompt is asking for, in a field `width` wide: where its
carets stand, and the character the stretch that's shown starts at, which
is where what's before the caret first fits. -/
def pathStretch (l : Look) (width : Pixels) (typed : Deui.Field) : Array Pixels × Nat :=
  let room := width - l.density.px fieldPad - l.density.px fieldPad
  let carets := Font.sans.caretsAt l.size typed.text
  let at_ (i : Nat) : Pixels := carets.getD (min i (carets.size - 1)) 0
  (carets, ((List.range (typed.caret + 1)).find? fun i => at_ typed.caret - at_ i ≤ room).getD typed.caret)

/-- Where a point `x` pixels of the screen's along a path's field is along
the whole of the path, with where its carets stand: what
`Model.promptFieldPressed` is told. -/
def pathAlong (l : Look) (width : Pixels) (typed : Deui.Field) (x : Nat) : Array Nat × Nat :=
  let (carets, from_) := pathStretch l width typed
  (carets.map (·.count), x - (l.density.px fieldPad).count + (carets.getD (min from_ (carets.size - 1)) 0).count)

/-- The field a path is typed in: as much of it as fits from where the
stretch the caret is in starts, what's selected of it washed, and the
caret. -/
def pathField (l : Look) (width : Pixels) (typed : Deui.Field) : Box Target :=
  let d := l.density
  .marked (.prompt Prompt.fieldTag) <| l.band width (Model.lineHeight + 6) fun given =>
    let (carets, from_) := pathStretch l given.width typed
    let room := given.width - d.px fieldPad - d.px fieldPad
    let at_ (i : Nat) : Pixels := carets.getD (min i (carets.size - 1)) 0
    let within (i : Nat) : Pixels := min room (at_ i - at_ from_)
    let fits := ((List.range (typed.text.length + 1)).filter fun i => from_ ≤ i && at_ i - at_ from_ ≤ room).getLast?
    let shown := ((typed.text.drop from_).take ((fits.getD from_) - from_)).toString
    let top : Offset := -(given.ascent : Offset)
    let line := Font.sans.ascent l.size
    let left : Offset := d.px fieldPad
    [filled given (l.color .delimiter),
     .fill (rectangle (d.px 1) (top + d.px 1) (given.width - d.px 2) (given.height - d.px 2)) Editor.paper,
     .fill (rectangle (left + within typed.lo) (-(line : Offset)) (within typed.hi - within typed.lo)
       (line + Font.sans.descent l.size)) Editor.picked,
     l.words left .ink shown,
     .fill (rectangle (left + within typed.caret - d.px 1) (-(line : Offset)) (d.px 2)
       (line + Font.sans.descent l.size)) Editor.accent]

/-- As much of the start of a text as fits a width. -/
def fitting (l : Look) (width : Pixels) (text : String) : String :=
  let rec go : Nat → String
    | 0 => ""
    | n + 1 => if l.wide (text.take (n + 1)).toString ≤ width then (text.take (n + 1)).toString else go n
  if l.wide text ≤ width then text else go text.length

private def shortened (l : Look) (width : Pixels) (s : String) : String :=
  let text := ((s.take 160).toString.replace "\n" " ").replace "\r" " "
  if s.length ≤ 160 && l.wide text ≤ width then text else
  if width < l.wide "…" then "" else fitting l (width - l.wide "…") text ++ "…"

def browserCapacity (l : Look) (height : Pixels) : Nat :=
  let rowHeight := max (l.density.px 26) (Font.sans.ascent l.size + Font.sans.descent l.size)
  min 12 (max 1 ((height - l.density.px 130).count / rowHeight.count))

/-- A searchable list and its trail of inspected cells. The row labels,
keyboard choices and pointer targets come from the same ordered list. -/
def browserCard (l : Look) (width height : Pixels) (m : Model) (b : Browser) : Box Target :=
  let d := l.density
  let pad := d.px 12
  let inside := min (d.px 640) (width - d.px 16) - pad - pad
  let rows := m.browseRows b
  let title := match b.view with
    | .catalog => "Cells and libraries"
    | .libraries => "Libraries"
    | .libraryFile path => Graph.fileName path ++ "  ·  Read-only"
    | .definition c steps =>
      let name := m.doc.shown m.library c
      let origin := Graph.source m c
      if steps.isEmpty then name ++ "  ·  " ++ origin ++ " " ++ c.short
      else name ++ "  /  " ++ (((m.doc.lookup? m.library c).bind (·.at? steps)).map (Graph.summary m)).getD "—"
    | .references c => "References to " ++ m.doc.shown m.library c
  let back := if b.history.isEmpty && b.view == .catalog then [] else
    [button l "Back" Model.browserBack false]
  let close := button l "Close" Prompt.cancelTag false
  let buttons := if b.view == .catalog then [button l "Libraries" Model.browserLibraries false]
    else if b.view == .libraries then [button l "All" Model.browserCatalog false] else []
  let controls := if inside < d.px 335 then back ++ [close] else back ++ buttons ++ [close]
  let controlsWidth := (Extent.beside .baseline (d.px 6) (Box.naturals controls)).width
  let available := inside - controlsWidth - d.px 6
  let header := Box.row .baseline (d.px 6)
    (l.line available (fun _ => [l.words 0 .ink (shortened l available title)]) :: controls)
  let capacity := browserCapacity l height
  let first := b.firstRow capacity rows.length
  let line (row : Graph.Row) (i : Nat) : Box Target :=
    let active := i == b.choice
    let detailWidth := min (max (inside.half - d.px 8) (inside - l.wide (row.name.take 160).toString - d.px 30))
      (l.wide (row.detail.take 160).toString)
    let detail := shortened l detailWidth row.detail
    let room := inside - detailWidth - d.px 28
    let name := shortened l room row.name
    .marked (.prompt (Model.browserRow + i)) <| l.band inside 26 fun given =>
      (if active then [filled given Editor.chosen] else []) ++
        [l.words (d.px 8) (if active then .name else .ink) name,
         l.words (inside - d.px 8 - l.wide detail) .dim detail]
  let entries := if rows.isEmpty then
      [l.band inside 26 fun _ =>
        [l.words (d.px 8) .dim (if b.query.text.isEmpty then "No entries" else "No matches")]]
    else ((rows.drop first).take capacity).zipIdx.map fun (row, i) => line row (first + i)
  let count := if rows.isEmpty then "0" else s!"{b.choice + 1} / {rows.length}"
  let hint := "Type to filter   ·   ↑ ↓ select   ·   Return open   ·   Esc close"
  let footer := l.band inside 20 fun _ =>
    [l.words 0 .dim (shortened l (inside - l.wide count - d.px 12) hint),
     l.words (inside - l.wide count) .dim count]
  l.carded (.pad pad (d.px 10) pad (d.px 8)
    (stack (d.px 6) [header, pathField l inside b.query, stack 0 entries, footer]))

/-- A prompt's card, in a window `width` wide; none, for what the
platform is asking in a dialog of its own. A path's has what it's for,
the path typed so far with the caret in it, what went wrong with the
last one given, and its two buttons; one that asks whether to lose
changes has the question and its two. -/
def promptCard (l : Look) (width height : Pixels) (m : Model) (p : Prompt) : Option (Box Target) :=
  let d := l.density
  let pad := d.px cardPad
  -- At most 620 wide, and 16 in from each side of the window.
  let inside := min (d.px 620) (width - d.px 32) - pad - pad
  -- The two buttons, at the card's right: the one that goes on, then Cancel.
  let buttons (accept : String) : Box Target :=
    let made := [button l accept Prompt.acceptTag true, button l "Cancel" Prompt.cancelTag false]
    let taken := (Extent.beside .baseline (d.px 10) (Box.naturals made)).width
    .row .baseline (d.px 10) (l.line (inside - taken - d.px 10) (fun _ => []) :: made)
  let card (rows : List (Box Target)) : Box Target :=
    l.carded (.pad pad (d.px 10) pad pad (stack (d.px 8) rows))
  match p with
  | .browse b => some (browserCard l width height m b)
  | .path saving typed problem =>
    some (card [
      .text .sans l.size (l.color .ink) (if saving then "Save the document as" else "Open a file"),
      pathField l inside typed,
      l.line inside fun given => [l.words 0 .error (fitting l given.width (problem.getD ""))],
      buttons (if saving then "Save" else "Open")])
  | .discard _ true =>
    some (card [
      l.line inside fun _ => [l.words 0 .ink "Discard the changes that aren't saved?"],
      buttons "Discard"])
  -- Asked by the platform, in its own box or dialog: nothing's drawn here.
  | .discard _ false | .file _ _ _ => none

end Boxed

end Progred
