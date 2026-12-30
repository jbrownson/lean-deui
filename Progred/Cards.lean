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
      [.fill (rounded 0 top given.width given.height (l.density.px 8)) Editor.card,
       Deui.frame 0 top given.width given.height (l.density.px 8) line Editor.cardEdge],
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

/-- As much of the start of a text as fits a width. -/
def fitting (l : Look) (width : Pixels) (text : String) (size : Pixels := l.size) : String :=
  let rec go : Nat → String
    | 0 => ""
    | n + 1 => if Font.sans.advance size (text.take (n + 1)).toString ≤ width then (text.take (n + 1)).toString else go n
  if Font.sans.advance size text ≤ width then text else go text.length

private def shortened (l : Look) (width : Pixels) (s : String) (size : Pixels := l.size)
    (font : Font := .sans) : String :=
  let text := ((s.take 160).toString.replace "\n" " ").replace "\r" " "
  if s.length ≤ 160 && font.advance size text ≤ width then text else
  if width < font.advance size "…" then "" else
    let rec takeFit : Nat → String
      | 0 => ""
      | n + 1 =>
        let part := (text.take (n + 1)).toString
        if font.advance size (part ++ "…") ≤ width then part else takeFit n
    takeFit text.length ++ "…"

private def bandHeight (l : Look) (high : Nat) : Pixels :=
  max (l.density.px high) (Font.sans.ascent l.size + Font.sans.descent l.size)

/-! ## The offers -/

/-- Underline the matching letters using the carets of the full shaped label. -/
private def matchesIn (l : Look) (query : String) (o : Model.Offer) (label : String) : List Shape :=
  match Model.nameMatch? query o.text with
  | none => []
  | some hit =>
    let carets := Font.sans.caretsAt l.size label
    let start := o.labelPrefix.length
    (hit.positions.filter fun i => start + i < label.length).map fun i =>
      let left := carets.getD (start + i) 0
      let right := carets.getD (start + i + 1) left
      .fill (rectangle (l.density.px 8 + left) (l.density.px 2) (right - left)
        (l.density.px 1)) (l.color .name)

/-- The card of offers for what's being typed: up to 8, the chosen one
marked, each with what it is at its right. None, where nothing's
offered. -/
def offersCard (l : Look) (width : Pixels) (m : Model) (capacity : Nat) (start : Option Nat) : Option (Box Target) :=
  let inside := width - l.density.px 1 - l.density.px 1
  let pad := l.density.px 8
  match m.selection.bind (·.editing) with
  | some (.query field none) =>
    -- Leave name search available while hints are pending. A blank
    -- picker has no moving pointer targets before its first ranking.
    if field.text.isEmpty && (m.pickerReply matches .checking) then
      some (l.carded (l.band (min inside (l.density.px 220)) Model.lineHeight fun given =>
        [l.words pad .dim (shortened l (given.width - pad - pad) "Loading suggestions…")]))
    else card (.query field none)
  | some e => card e
  | none => none
where
  card (e : Editing) : Option (Box Target) :=
    let inside := width - l.density.px 1 - l.density.px 1
    let pad := l.density.px 8
    let offers := if e.picker then Model.offers m else []
    if offers.isEmpty then
      (m.draftProblem? e).map fun message =>
        l.carded (l.band (min inside (l.wide message + pad + pad)) Model.lineHeight fun given =>
          [l.words pad .error (shortened l (given.width - pad - pad) message)])
    else
      let hints := m.pickerHints
      let heading := if capacity > 1 then hints.map (·.heading) else none
      let rows := min 8 (max 1 (capacity - (if heading.isSome then 1 else 0)))
      let from_ := min (offers.length - rows) (start.getD (e.choice + 1 - rows))
      let shown := (offers.drop from_).take rows
      let annotated := shown.map fun o =>
        let info := hints.bind o.hint?
        let detail := (info.map (·.text)).getD o.detail
        (o, detail, info.any (·.preferred))
      let minimum := max (l.density.px 220) ((heading.map l.wide).getD 0 + pad + pad)
      let width := min inside <| annotated.foldl (fun acc (o, detail, _) =>
        max acc (l.wide o.label + l.wide detail + l.density.px 40)) minimum
      let header : List (Box Target) := heading.toList.map fun s =>
        l.band width Model.lineHeight fun given =>
          [l.words pad .name (shortened l (given.width - pad - pad) s)]
      let query := match e with
        | .query field _ => field.text
        | _ => ""
      let rows := annotated.zipIdx.map fun ((o, description, preferred), i) =>
        Box.marked (Target.offer (from_ + i)) <| l.band width Model.lineHeight fun given =>
          let room := given.width - pad - pad
          let label := shortened l room o.label
          let detail := shortened l (room - l.wide label - pad) description
          (if m.highlighted e && from_ + i == e.choice then [filled given Editor.chosen] else []) ++
            matchesIn l query o label ++
            [l.words pad (if o.isNew then .dim else .ink) label,
             l.words (given.width - l.wide detail - pad) (if preferred then .result else .dim) detail]
      some (l.carded (stack 0 (header ++ rows)))

/-! ## The menu bar -/

/-- A heading of the bar's: the menu's name, marked when it's the one
that's open. -/
def heading (l : Look) (i : Nat) (menu : Menu) (opened : Bool) (barHeight : Nat) : Box Target :=
  .marked (.menu i) <| l.band (l.wide menu.label + l.density.px 18) barHeight fun given =>
    (if opened then
        [Shape.fill (rounded (l.density.px 2) (l.density.px 4 - (given.ascent : Offset))
          (given.width - l.density.px 4) (given.height - l.density.px 8) (l.density.px 6)) Editor.chromeSelected]
      else []) ++
      [.text ⟨l.density.px 9,0⟩ .sans l.size Editor.chromeInk menu.label]

/-- A quiet, single-occurrence action affordance in the reading gutter.
The surrounding document geometry is unchanged. -/
def contextButton (l : Look) (width : Pixels) (opened : Bool) : Box Target :=
  let d := l.density
  .marked (.menu Menu.contextIndex) <| l.band width 22 fun given =>
    let radius := d.px 5
    let bg := if opened then Editor.chromeSelected else Editor.paper
    let inset := d.px 1
    let area := rounded inset (inset - (given.ascent : Offset))
      (given.width - d.px 2) (given.height - d.px 2) radius
    let x : Offset := given.width.half
    let y := (given.height.half : Offset) - given.ascent
    let dots := [x - d.px 4, x, x + d.px 4].map fun at_ =>
      Shape.fill (circle at_ y (d.px 1)) Editor.chromeInk
    [.fill area bg, .stroke area (d.px 1) Editor.ruleColor] ++ dots

/-- When the full bar cannot fit, Menu opens File. While open, the
arrows on either side of the title visit the same menus as Left and Right. -/
private def compactHeadings (l : Look) (room : Pixels) (m : Model) (back : Box Target) (canBack : Bool) (barHeight : Nat) : List (Box Target) :=
  let d := l.density
  let control (tag : Nat) (width : Pixels) (text : String) (active := false) : Box Target :=
    .marked (.menu tag) <| l.band width barHeight fun given =>
      let label := shortened l width text
      (if active then [.fill (rounded 0 (-(given.ascent : Offset)) given.width given.height (d.px 5)) Editor.chromeSelected] else []) ++
        [.text ⟨(width - l.wide label).half,0⟩ .sans l.size Editor.chromeInk label]
  match m.menu.filter (fun p => p.1 != Menu.contextIndex) with
  | none =>
    let button := control 0 (min room (l.wide "Menu" + d.px 18)) "Menu"
    if canBack && button.natural.width + back.natural.width ≤ room then [button, back] else [button]
  | some (i, _) =>
    let n := Menu.all.length
    let arrow := min (d.px 32) room.half.half
    let title := (Menu.all[i]?.map (·.label)).getD "Menu"
    let width := min (room - arrow - arrow) (d.px 96)
    [control (Menu.switchTag + (i + n - 1) % n) arrow "←",
     control i width title true, control (Menu.switchTag + (i + 1) % n) arrow "→"]

/-- A stable, brief label for a local inspection of the active pane. The normal view has no title prefix. -/
def presetTitle : Preset → String
  | .all => "Normal"
  | .plain => "Inspect fields"
  | .raw => "Inspect raw GID"
  | .exceptKinds _ => "Inspect selected kinds"

/-- Only the exact current preset is indicated; a per-kind override is not All. -/
def commandPreset : Command → Option Preset
  | .presetAll => some .all
  | .presetPlain => some .plain
  | .presetRaw => some .raw
  | _ => none

/-- Keep the document's identity to hand, not at the far end of a busy
menu strip. The menu occupies its own measured row, becoming compact
before it can squeeze out the title. Narrow windows keep every command
reachable on that same row. -/
def menuBar (l : Look) (width : Pixels) (m : Model) (barHeight : Nat) : Box Target :=
  let d := l.density
  let headings := Menu.all.zipIdx.map fun (menu, i) => heading l i menu (m.menu.map (·.1) == some i) barHeight
  let back := Box.marked (Target.menu Menu.backTag) <|
    l.band (l.wide "Back" + d.px 31) barHeight fun _ =>
      let y : Offset := -(l.size.part 35 100 : Offset)
      let x : Offset := d.px 9
      [Shape.stroke [.move ⟨x + d.px 9,y⟩, .line ⟨x,y⟩,
        .move ⟨x + d.px 4,y - d.px 4⟩, .line ⟨x,y⟩, .line ⟨x + d.px 4,y + d.px 4⟩]
        (d.px 1) Editor.chromeMuted,
       .text ⟨d.px 22,0⟩ .sans l.size Editor.chromeMuted "Back"]
  let canBack := m.can .goBack
  let full := Box.row .baseline 0 (if canBack then back :: headings else headings)
  let inset := min (d.px 18) (width.part 1 20)
  let room := width - inset - inset
  let reserve := if width < d.px 360 then 0 else min (d.px 180) room.half
  let menuRoom := room - reserve
  let row := if full.natural.width ≤ menuRoom then full
    else .row .baseline 0 (compactHeadings l menuRoom m back canBack barHeight)
  let menuAt := width - inset - row.natural.width
  let titleAt := if width < d.px 640 then inset else min (d.px 56) (width.part 5 100)
  let titleRoom := menuAt - titleAt - d.px 12
  let source := LeanData.sourcePath? m.doc
  let fileName := (m.file.map Model.nameOf).getD (source.map Model.nameOf |>.getD "Untitled")
  let title := if m.preset == .all then fileName else presetTitle m.preset ++ " · " ++ fileName
  let context := match m.focus.map (·.place.start) with
    | some (.cell c) => if (m.doc.definition? c).isSome then "Focused entry" else "Focused entry · read-only"
    | _ => if (LeanData.importProblem? m.doc).isSome then "Source snapshot · direct check unavailable"
      else if m.file.isNone && LeanData.isAuthoritative m.doc then "Imported Lean · unsaved GID"
      else if m.file.isNone && source.isSome then "Imported Lean · unsaved GID"
      else if m.file.isNone then (if m.doc.root.isNone then "New document" else "Unsaved graph") else if m.dirty then "Edited" else ""
  let context := if m.dirty && context != "Edited" then
    if context.isEmpty then "Edited" else context ++ " · edited"
    else context
  let titleSize := d.px (if barHeight < 38 then 15 else 17)
  let detailSize := d.px 12
  let title := shortened l titleRoom title titleSize .strong
  let context := shortened l titleRoom context detailSize
  .marked (.menu Menu.barTag) <| .layers [
    l.band width barHeight fun given =>
      let top : Offset := -(given.ascent : Offset)
      [filled given Editor.barColor,
       .fill (rectangle 0 (top + given.height - d.px 1) given.width (d.px 1)) Editor.ruleColor] ++
        (if titleRoom < d.px 38 then [] else
          if context.isEmpty || barHeight < 38 then [.text ⟨titleAt, 0⟩ .strong titleSize Editor.chromeInk title]
          else [.text ⟨titleAt, top + d.px 17⟩ .strong titleSize Editor.chromeInk title,
                .text ⟨titleAt, top + d.px 32⟩ .sans detailSize Editor.chromeMuted context]),
    .pad menuAt 0 0 0 row]

/-- The page starts at a multiple of its capacity. Hovering another
command on this page cannot move the menu out from under the pointer. -/
def menuFirst (capacity choice : Nat) := choice - choice % capacity

/-- The selected command falls within the current page. -/
theorem menu_choice_visible (capacity choice : Nat) (room : 0 < capacity) :
    menuFirst capacity choice ≤ choice ∧ choice < menuFirst capacity choice + capacity := by
  unfold menuFirst
  have := Nat.mod_lt choice room
  omega

def menuRows (commands : List Command) (capacity choice : Nat) : List (Command × Nat) :=
  let first := menuFirst capacity choice
  ((commands.drop first).take capacity).zipIdx first

/-- Paging to a keyboard choice shows that same command with its
original index for the pointer, even on a short last page. -/
theorem menu_choice_kept (commands : List Command) (capacity choice : Nat) (room : 0 < capacity)
    (c : Command) (selected : commands[choice]? = some c) :
    (menuRows commands capacity choice)[choice - menuFirst capacity choice]? = some (c, choice) := by
  obtain ⟨before, after⟩ := menu_choice_visible capacity choice room
  have index : choice - menuFirst capacity choice < capacity := by omega
  simp only [menuRows, List.getElem?_zipIdx, List.getElem?_take_of_lt index, List.getElem?_drop,
    Nat.add_sub_of_le before, selected, Option.map_some]

/-- Drop shortcut hints before shortening commands. In a short window
keep the command indices and page through whole rows, omitting separators. -/
def menuCard (l : Look) (available height : Pixels) (m : Model) (menu : Menu)
    (cursor : Option Nat) (enabled : List Bool) : Box Target :=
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
  -- These are the actual targets of the three navigation commands.
  -- A field's key may be a different cell from the reference in its value.
  let navTarget (c : Command) : Option CellId :=
    match c with
    | .goDefinition => m.selectedCell
    | .findUses => m.referenceCell?
    | .fieldDefinition => m.selectedField?
    | _ => none
  let label (c : Command) :=
    if c == .toggleProjection then toggleLabel
    else match navTarget c with
      | none => c.label
      | some cell =>
        let name := m.doc.shown m.library cell
        let name := if l.wide name > d.px 160 || name.contains '\n' then cell.short else name
        c.label ++ " · " ++ name
  let modeRoom := if commands.any (fun c => (commandPreset c).isSome) then d.px 18 else 0
  let wide := (commands.map fun c => l.wide (label c) + l.wide c.shortcutLabel + d.px 52 + modeRoom).foldl max (d.px 140)
  let border := d.px 1 + d.px 1
  let inside := min wide (available - border)
  let high := bandHeight l Model.lineHeight
  let capacity := max 1 ((height - border).count / high.count)
  let rows := min capacity commands.length
  let spare := height - border - Pixels.ofDevice (rows * high.count)
  let pad := min (d.px 4) spare.half
  let room := height - border - pad - pad
  let pages := capacity < commands.length
  let first := menuFirst capacity (cursor.getD 0)
  let arrows := if pages then min (d.px 24) inside.half.half else 0
  let width := inside - arrows - arrows
  let row (c : Command) (k : Nat) : Box Target :=
    let can := enabled.getD k false
    let band : Box Target := l.band width Model.lineHeight fun given =>
      let gap := d.px 10
      let markerRoom := if given.width < d.px 64 then 0 else modeRoom
      let labelAt := gap + markerRoom
      let space := given.width - labelAt - gap
      let text := shortened l space (label c)
      let hint := if l.wide text + l.wide c.shortcutLabel + gap ≤ space then
          [l.words (given.width - l.wide c.shortcutLabel - gap) (if can then .dim else .delimiter) c.shortcutLabel]
        else []
      (if cursor == some k && can then
          [Shape.fill (rounded (d.px 2) (-(given.ascent : Offset)) (given.width - d.px 4) given.height
              (d.px 5)) Editor.chosen]
        else []) ++
       (if markerRoom > 0 && commandPreset c == some m.preset then [l.words gap .name "•"] else []) ++
       [l.words labelAt (if can then .ink else .delimiter) text] ++ hint
    if can then .marked (.menu (Menu.entryTag + k)) band else band
  let body : Box Target := if pages then
      let arrow (text : String) (index : Nat) (active : Bool) : Box Target :=
        let button : Box Target := l.band arrows Model.lineHeight fun _ =>
          [l.words (arrows - l.wide text).half (if active then .name else .delimiter) text]
        if active then .marked (.menu (Menu.pageTag + index)) button else button
      let rows := (menuRows commands capacity (cursor.getD 0)).map fun (c, i) => row c i
      .row .baseline 0 [arrow "↑" (first - capacity) (first > 0), stack 0 rows,
        arrow "↓" (first + capacity) (first + capacity < commands.length)]
    else
      let separators := commands.length * high.count + (menu.entries.length - commands.length) * (d.px 9).count ≤ room.count
      let rows := (menu.entries.foldl (fun (acc : List (Box Target) × Nat) e =>
        match e with
        | .separator =>
          if separators then
            (acc.1 ++ [.leaf ⟨width, 0, d.px 9⟩ fun given =>
              [.fill (rectangle (d.px 6) (d.px 4) (given.width - d.px 12) (d.px 1)) Editor.ruleColor]], acc.2)
          else acc
        | .command c => (acc.1 ++ [row c acc.2], acc.2 + 1)) ([], 0)).1
      stack 0 rows
  .marked (.menu Menu.popupTag) (l.carded (.pad 0 pad 0 pad body))

/-! ## A prompt -/

/-- A button: its name on a card. The one that Return takes is marked. -/
def button (l : Look) (label : String) (on : Nat) (main : Bool) (limit : Pixels) : Box Target :=
  let d := l.density
  let width := min limit (l.wide label + d.px 24)
  let text := shortened l (width - d.px 4) label
  .marked (.prompt on) <| l.band width (Model.lineHeight + 4) fun given =>
    let top : Offset := -(given.ascent : Offset)
    [.fill (rounded 0 top given.width given.height (d.px 6)) (if main then Editor.chosen else Editor.card),
     Deui.frame 0 top given.width given.height (d.px 6) (d.px 1) (if main then Editor.accent else Editor.cardEdge),
     l.words (width - l.wide text).half .ink text]

/-- What's inside a prompt's card stands in from its sides by this. -/
def cardPad : Nat := 14

/-- And a path's text stands in from its field's by this. -/
def fieldPad : Nat := 6

/-- The path a prompt is asking for, in a field `width` wide: where its
carets stand, and the character the stretch that's shown starts at, which
is where what's before the caret first fits. -/
def pathStretch (l : Look) (width : Pixels) (typed : Deui.Field) (font : Font := .sans) : Array Pixels × Nat :=
  let room := width - l.density.px fieldPad - l.density.px fieldPad
  let carets := font.caretsAt l.size typed.text
  let at_ (i : Nat) : Pixels := carets.getD (min i (carets.size - 1)) 0
  (carets, ((List.range (typed.caret + 1)).find? fun i => at_ typed.caret - at_ i ≤ room).getD typed.caret)

/-- Where a point `x` pixels of the screen's along a path's field is along
the whole of the path, with where its carets stand: what
`Model.promptFieldPressed` is told. -/
def pathAlong (l : Look) (width : Pixels) (typed : Deui.Field) (x : Nat) (font : Font := .sans) : Array Nat × Nat :=
  let (carets, from_) := pathStretch l width typed font
  (carets.map (·.count), x - (l.density.px fieldPad).count + (carets.getD (min from_ (carets.size - 1)) 0).count)

/-- The field a path is typed in: as much of it as fits from where the
stretch the caret is in starts, what's selected of it washed, and the
caret. -/
def pathField (l : Look) (width : Pixels) (typed : Deui.Field) (font : Font := .sans) : Box Target :=
  let d := l.density
  .marked (.prompt Prompt.fieldTag) <| l.band width (Model.lineHeight + 6) fun given =>
    let (carets, from_) := pathStretch l given.width typed font
    let room := given.width - d.px fieldPad - d.px fieldPad
    let at_ (i : Nat) : Pixels := carets.getD (min i (carets.size - 1)) 0
    let within (i : Nat) : Pixels := min room (at_ i - at_ from_)
    let fits := ((List.range (typed.text.length + 1)).filter fun i => from_ ≤ i && at_ i - at_ from_ ≤ room).getLast?
    let shown := ((typed.text.drop from_).take ((fits.getD from_) - from_)).toString
    let top : Offset := -(given.ascent : Offset)
    let line := font.ascent l.size
    let left : Offset := d.px fieldPad
    [.fill (rounded 0 top given.width given.height (d.px 5)) Editor.card,
     Deui.frame 0 top given.width given.height (d.px 5) (d.px 1) Editor.cardEdge,
     .fill (rectangle (left + within typed.lo) (-(line : Offset)) (within typed.hi - within typed.lo)
       (line + font.descent l.size)) Editor.picked,
     .text ⟨left,0⟩ font l.size (l.color .ink) shown,
     .fill (rectangle (left + within typed.caret - d.px 1) (-(line : Offset)) (d.px 2)
       (line + font.descent l.size)) Editor.accent]

/-- The Lean clause draft is real code, with the bundled mathematical
    monospace glyphs. Use the same font for native drawing, caret/hit
    measurement and IME placement; other generic fields remain sans. -/
def promptFieldFont (p : Prompt) : Font :=
  match p with
  | .browse b => if b.view matches .equationInsertDraft _ _ _ _ then .mono else .sans
  | _ => .sans

/-- Reserve the header, search field and (on taller windows) footer. -/
private def browserRoom (l : Look) (height : Pixels) : Pixels :=
  let d := l.density
  let fixed := d.px 1 + d.px 1 + bandHeight l (Model.lineHeight + 4) + bandHeight l (Model.lineHeight + 6)
  let extra := if height < d.px 150 then d.px 2 + d.px 2 else
    d.px 10 + d.px 8 + d.px 6 + d.px 6 + d.px 6 + bandHeight l 20
  height - fixed - extra

/-- Short windows spend their one result line on the match itself. -/
private def showLocation (l : Look) (height : Pixels) (view : BrowseView) : Bool :=
  (view matches .references _) && decide (bandHeight l 26 + bandHeight l 20 ≤ browserRoom l height)

/-- Give the match its room first. A long introduction can lose its end
without pushing the reference out of the card. -/
private def referenceLine (l : Look) (inside : Pixels) (m : Model) (u : Graph.Use)
    (active location : Bool) : Box Target :=
  let d := l.density
  let preview := u.preview m
  let inset := d.px 8
  let room := inside - inset - inset
  let hit := shortened l room preview.hit
  let hitWidth := l.wide hit
  let beforeRoom := room - hitWidth
  let clipped := preview.before.length > 160 || l.wide preview.before > beforeRoom
  let gap := if clipped then min beforeRoom (d.px 4) else 0
  let before := shortened l (beforeRoom - gap) preview.before
  let start := inset + l.wide before + gap
  let finish := start + hitWidth
  let after := shortened l (inside - inset - finish) preview.after
  let band := fun (given : Extent) => if active then [filled given Editor.chosen] else []
  let main : Box Target := l.band inside 26 fun given =>
    band given ++
      [.fill (rectangle start (-(Font.sans.ascent l.size : Offset)) hitWidth
        (Font.sans.ascent l.size + Font.sans.descent l.size)) Editor.picked,
       l.words inset .ink before, l.words start .name hit, l.words finish .ink after]
  if !location then main else
    let path := (if u.key then "Field name  ·  " else "") ++ u.label
    let size := d.px 12
    let label := shortened l room path size
    stack 0 [main, l.band inside 20 fun given =>
      band given ++ [.text ⟨inset, -(d.px 3 : Offset)⟩ .sans size (l.color .dim) label]]

/-- Room for the search field and controls first, then as many complete
rows as fit. The footer and extra padding yield to the first result. -/
def browserCapacity (l : Look) (height : Pixels) (view : BrowseView) : Nat :=
  let row := bandHeight l 26 + (if showLocation l height view then bandHeight l 20 else 0)
  let room := if view == .sourceWorkspace || view == .sourceWorkspacePath ||
      (view matches .sourceFile _ | .sourceLoading _ _ _ | .fileLoading _ _ _ | .equationSwap _ | .equationSwapWorking _ _ | .equationInsert _ _ | .equationInsertDraft _ _ _ _ | .equationInsertWorking _ _) || view.isCheck then browserRoom l height - l.density.px 52
    else browserRoom l height
  let cap := match view with
    | .checkDiagnostic report i => if i ≥ report.diagnostics.length then 24 else 12
    | _ => 12
  min cap (max 1 (room.count / row.count))

/-- A searchable list and its trail of inspected cells. The row labels,
keyboard choices and pointer targets come from the same ordered list. -/
def browserCard (l : Look) (width height : Pixels) (m : Model) (b : Browser) : Box Target :=
  let d := l.density
  let short := height < d.px 150
  let narrow := width < d.px 260
  let pad := if narrow then d.px 4 else d.px 12
  let proofDetail := match b.view with
    | .checkDiagnostic report i => (Graph.tacticAt? m report i).isSome
    | _ => false
  let termDetail := match b.view with
    | .checkResults report => (Graph.currentTerm? m report).isSome
    | _ => false
  let equationSwap := b.view matches .equationSwap _ | .equationSwapWorking _ _ | .equationInsert _ _ | .equationInsertDraft _ _ _ _ | .equationInsertWorking _ _
  let rows := m.browseRows b
  let wideTerm := termDetail && rows.any (fun row => row.name.length > 70)
  let inside := min (d.px (if proofDetail || wideTerm || equationSwap then 900 else 640)) (width - (if narrow then d.px 4 else d.px 16)) - pad - pad - d.px 1 - d.px 1
  let title := match b.view with
    | .catalog => "Cells and libraries"
    | .outline =>
      let source := LeanData.sourcePath? m.doc
      (source.map (· ++ " · ")).getD "" ++ "Outline"
    | .sourceWorkspace => "Lean workspace"
    | .sourceWorkspacePath => "Open Lean workspace"
    | .sourceFile path => "Import " ++ Model.nameOf path
    | .sourceLoading intent label _ => (if intent == .import_ then "Importing " else "Opening ") ++ Model.nameOf label
    | .fileLoading path _ _ => "Opening " ++ Model.nameOf path
    | .equationSwap _ => "Swap adjacent Lean equations"
    | .equationSwapWorking _ _ => "Checking moved equations…"
    | .equationInsert _ kind => if kind == .term then "Replace Lean term…" else "Insert Lean equation before…"
    | .equationInsertDraft _ _ _ kind => if kind == .term then "Replacement Lean term" else "New Lean equation"
    | .equationInsertWorking req _ => if req.kind == .term then "Checking replacement…" else "Checking inserted equation…"
    | .checkLean => "Check current authoritative GID"
    | .checkResults report => Graph.checkTitle report
    | .checkDiagnostic report index =>
      Graph.detailTitle m report index
    | .libraries => "Libraries"
    | .libraryFile path => Graph.fileName path ++ "  ·  Read-only"
    | .definition c steps =>
      let name := m.doc.shown m.library c
      let origin := Graph.source m c
      if steps.isEmpty then name ++ "  ·  " ++ origin ++ " " ++ c.short
      else name ++ "  /  " ++ (((m.doc.lookup? m.library c).bind (·.at? steps)).map (Graph.summary m)).getD "—"
    | .rename _ => "Rename"
    | .defineKind _ _ _ => "Create kind"
    | .references c => "References to " ++ m.doc.shown m.library c
  let gap := d.px 4
  let back := if b.history.isEmpty && (b.view == .catalog || b.view == .outline || b.view == .sourceWorkspace ||
    b.view == .sourceWorkspacePath || (b.view matches .sourceFile _ | .sourceLoading _ _ _ | .fileLoading _ _ _) || b.view == .checkLean ||
    (b.view matches .checkResults _ | .equationSwap _ | .equationSwapWorking _ _ | .equationInsert _ _ | .equationInsertDraft _ _ _ _ | .equationInsertWorking _ _))
    then [] else [("Back", Model.browserBack)]
  let buttons := if b.view == .catalog then [("Libraries", Model.browserLibraries)]
    else if b.view == .libraries then [("All", Model.browserCatalog)]
    else if b.view == .sourceWorkspace then [("Change folder", Model.browserSourceFolder)] else []
  let actions := back ++ buttons ++ [(if b.view == .checkLean || b.view == .sourceWorkspacePath ||
    (b.view matches .sourceFile _ | .sourceLoading _ _ _ | .fileLoading _ _ _ | .equationSwap _ | .equationSwapWorking _ _ | .equationInsert _ _ | .equationInsertDraft _ _ _ _ | .equationInsertWorking _ _) then "Cancel" else "Close", Prompt.cancelTag)]
  let limit := Pixels.ofDevice ((inside.count - (actions.length - 1) * gap.count) / actions.length)
  let controls := actions.map fun (text, tag) => button l text tag false limit
  let controlsWidth := (Extent.beside .baseline gap (Box.naturals controls)).width
  let available := inside - controlsWidth - gap
  let header := if available < l.wide "Cells" then Box.row .baseline gap controls else
    Box.row .baseline gap (l.line available (fun _ => [l.words 0 .ink (shortened l available title)]) :: controls)
  let capacity := browserCapacity l height b.view
  let first := b.firstRow capacity rows.length
  let line (row : Graph.Row) (i : Nat) : Box Target :=
    let active := i == b.choice
    if let .showUse u := row.target then
      .marked (.prompt (Model.browserRow + i)) (referenceLine l inside m u active (showLocation l height b.view))
    else
      let detailWidth := min (max (inside.half - d.px 8) (inside - l.wide (row.name.take 160).toString - d.px 30))
        (l.wide (row.detail.take 160).toString)
      let detail := shortened l detailWidth row.detail
      let room := inside - detailWidth - d.px 28
      let proofLine := (proofDetail || termDetail) && (row.target matches .messageLine)
      let heading := proofLine && (row.name.startsWith "Before tactic ·" || row.name.startsWith "After tactic ·" ||
        row.name == "Expected type" || row.name.startsWith "Local context ·")
      let face := if active && !(row.target matches .messageLine) then Face.name else Face.ink
      let nameFont : Font := if heading then .strong else if proofLine || equationSwap then .mono else .sans
      let name := shortened l room row.name l.size nameFont
      .marked (.prompt (Model.browserRow + i)) <| l.band inside 26 fun given =>
        (if active && !(termDetail && (row.target matches .messageLine)) then [filled given Editor.chosen] else []) ++
          [.text ⟨d.px 8,0⟩ nameFont l.size (l.color face) name,
           l.words (inside - d.px 8 - l.wide detail) .dim detail]
  let entries := if rows.isEmpty then
      [l.band inside 26 fun _ =>
        [l.words (d.px 8) .dim (if b.query.text.isEmpty then
          if let .fileLoading _ _ (some (done,total)) := b.view then s!"Preparing page · {done} / {total}"
          else if b.view matches .sourceLoading _ _ _ | .fileLoading _ _ _ then "Reading graph…"
          else if b.view matches .equationSwapWorking _ _ | .equationInsertWorking _ _ then "Checking current module; no graph changes yet…"
          else if b.view matches .equationInsert _ _ then "No supported insertion site (comments or unfamiliar syntax)"
          else if b.view matches .equationInsertDraft _ _ _ .term then "Enter one complete Lean term"
          else if b.view matches .equationInsertDraft _ _ _ _ then "Enter one complete equation starting with |"
          else if b.view matches .equationSwap _ then "No supported adjacent pair (comments or unfamiliar syntax)"
          else if b.view matches .checkResults _ then "No diagnostics" else "No entries"
        else if b.view matches .equationInsertDraft _ _ _ .term then "Draft must be one complete term on one line (max 512 UTF-8 bytes)"
        else if b.view matches .equationInsertDraft _ _ _ _ then "Draft must be one line beginning with | (max 512 UTF-8 bytes)"
        else "No matches")]]
    else ((rows.drop first).take capacity).zipIdx.map fun (row, i) => line row (first + i)
  let count := if b.view matches .sourceLoading _ _ _ | .fileLoading _ _ _ then ""
    else if rows.isEmpty then "0" else s!"{b.choice + 1} / {rows.length}"
  let hint := if b.view == .sourceWorkspace then "Type to filter · ↑ ↓ select · Return open · Esc close"
    else if b.view == .sourceWorkspacePath then "Enter a folder path · Return to trust · Esc cancel"
    else if b.view matches .sourceLoading _ _ _ | .fileLoading _ _ _ | .equationSwapWorking _ _ | .equationInsertWorking _ _ then "Esc cancel"
    else if b.view matches .sourceFile _ then "Return to import · Esc cancel"
    else if b.view == .checkLean then "Return to check · Esc cancel"
    else if b.view matches .equationSwap _ then "Up/down select · Return swap and check · Esc cancel"
    else if b.view matches .equationInsert _ _ then "Up/down select · Return choose site · Esc cancel"
    else if b.view matches .equationInsertDraft _ _ _ .term then "Edit term · Return replace and check · Esc cancel"
    else if b.view matches .equationInsertDraft _ _ _ _ then "Type one equation · Return insert and check · Esc cancel"
    else if termDetail && !b.view.searchable then "↑ ↓ select · Return copy · Esc close"
    else if b.view.isCheck then "Type to filter · ↑ ↓ select · Return open · Esc close"
    else "Type to filter   ·   ↑ ↓ select   ·   Return open   ·   Esc close"
  let note (text : String) : Box Target :=
    l.band inside 20 fun _ => [l.words 0 .dim (shortened l inside text)]
  let notice := match b.view with
    | .sourceWorkspace => [note (m.sourceFolder.getD "Trusted local folder"),
      note "Import ordinary Lean into a new graph; open saved GIDs unchanged."]
    | .sourceWorkspacePath => [note "Choose a local folder you trust.",
      note "Importing its Lean modules can execute compile-time code."]
    | .sourceFile path => [note path, note "Import creates a new graph. Lean can execute trusted compile-time code."]
    | .sourceLoading _ label _ | .fileLoading label _ _ => [note label, note "Cancel keeps the current document and its edits."]
    | .outline => (LeanData.importProblem? m.doc).toList.map (fun problem =>
      note ("Reading snapshot · " ++ problem))
    | .equationSwap _ =>
      [note "Choose a pair to exchange and run trusted Lean (may execute compile-time code).",
       note "Order can change overlapping patterns. Commit only if the module elaborates."]
    | .equationSwapWorking _ _ =>
      [note "The current graph remains unchanged while checking the new order.", note "Cancel discards this candidate."]
    | .equationInsert _ .term =>
      [note "Choose an actual complete definition or let value.",
       note "Only the chosen value is replaced; outside source and graph positions stay intact."]
    | .equationInsert _ _ =>
      [note "Select an actual existing case; the new equation is inserted immediately before it.",
       note "Original cases, source anchors and whitespace stay in place."]
    | .equationInsertDraft _ _ _ .term =>
      [note "One complete term on one line; original context stays unchanged.",
       note "Replace and check runs trusted Lean (can execute compile-time code)."]
    | .equationInsertDraft _ _ _ _ =>
      [note "One line, beginning with | and containing the complete pattern and body.",
       note "Insert and check runs trusted Lean (can execute compile-time code)."]
    | .equationInsertWorking _ _ =>
      [note "The current graph remains unchanged while checking the candidate.", note "Cancel discards this candidate."]
    | .checkLean =>
      [note "Trusted Lean elaboration can execute compile-time code.",
       note "Checks the unsaved graph directly. No document write or .olean output."] ++
      (if (Graph.termTarget? m).isSome then [note "The selected token’s checked type and local context will be shown."] else [])
    | .checkResults report =>
      [note (Graph.checkSummary report ++ Graph.proofSummary m report ++ Graph.termSummary m report),
       note ((report.moduleName.getD "Unknown module") ++ " · graph snapshot, not live verification")]
    | .checkDiagnostic report index =>
      match report.diagnostics[index]? with
      | some diagnostic =>
        [note ((diagnostic.range.map (·.file)).getD "No reliable source location"),
         note (if diagnostic.truncated then "Message was bounded at the compiler reply." else "Copy diagnostic for exact full message.")]
      | none =>
        match Graph.tacticAt? m report index with
        | some tactic => [note ((tactic.spelling.splitOn "\n").headD ""),
            note s!"{tactic.before.total} before / {tactic.after.total} after · Actual compiler goals, checked snapshot"]
        | none => [note "Proof inspection expired; check again"]
    | _ => []
  let problem := b.problem.toList.map fun text =>
    l.band inside 20 fun _ => [l.words 0 .error (shortened l inside text)]
  let footer := l.band inside 20 fun _ =>
    [l.words 0 .dim (shortened l (inside - l.wide count - d.px 12) hint),
     l.words (inside - l.wide count) .dim count]
  let query := if b.view.searchable then [pathField l inside b.query (promptFieldFont (.browse b))] else []
  let content := [header] ++ query ++ (if short then [] else notice ++ problem) ++ [stack 0 entries]
  if short then l.carded (.pad pad 0 pad 0 (stack (d.px 2) content))
  else l.carded (.pad pad (d.px 10) pad (d.px 8) (stack (d.px 6) (content ++ [footer])))

/-- A prompt's card, in a window `width` wide; none, for what the
platform is asking in a dialog of its own. A path's has what it's for,
the path typed so far with the caret in it, what went wrong with the
last one given, and its two buttons; one that asks whether to lose
changes has the question and its two. -/
def promptCard (l : Look) (width height : Pixels) (m : Model) (p : Prompt) : Option (Box Target) :=
  let d := l.density
  let narrow := width < d.px 260
  let pad := if narrow then d.px 4 else d.px cardPad
  let outside := if narrow then d.px 4 else d.px 32
  let inside := min (d.px 620) (width - outside) - pad - pad - d.px 1 - d.px 1
  let short := height < d.px 148
  let buttons (accept : String) : Box Target :=
    let gap := if narrow then d.px 4 else d.px 10
    let limit := (inside - gap).half
    let made := [button l accept Prompt.acceptTag true limit, button l "Cancel" Prompt.cancelTag false limit]
    let taken := (Extent.beside .baseline gap (Box.naturals made)).width
    .pad (inside - taken) 0 0 0 (.row .baseline gap made)
  let card (rows : List (Box Target)) : Box Target :=
    if short then l.carded (.pad pad 0 pad 0 (stack (d.px 2) rows))
    else l.carded (.pad pad (d.px 10) pad pad (stack (d.px 8) rows))
  let message (text : String) (face : Face) : Box Target :=
    l.line inside fun _ => [l.words 0 face (shortened l inside text)]
  match p with
  | .browse b =>
    match b.view with
    | .rename c =>
      let title := "Rename everywhere · " ++ m.doc.shown m.library c
      let header := if b.query.text.trimAscii.isEmpty then message "Enter a name" .error else message title .ink
      some (card [header, pathField l inside b.query, buttons "Rename"])
    | .defineKind _ _ expected =>
      let count := (KindAuthoring.fields? expected).map (·.size) |>.getD 0
      let header := message "Create reusable kind" .ink
      let details := if short then [] else
        [message s!"Reuse {count} existing field identities; this record becomes its first instance." .dim]
      let status := b.problem.toList.map (message · .error)
      some (card ([header] ++ details ++ [pathField l inside b.query] ++ status ++ [buttons "Create kind"]))
    | _ => some (browserCard l width height m b)
  | .path saving typed problem =>
    let title := match saving with
      | .save => if narrow then "Save as" else "Save the document as"
      | .open_ => "Open a graph"
      | .import_ => "Import source"
      | .attachLibrary => "Attach a GID library"
      | .export_ .leanSource _ => "Export ordinary Lean source (new file)"
      | .export_ (.staticLibrary id) _ => "Export " ++ m.doc.shown m.library id ++ " as new library"
      | .export_ (.portableLibrary id) _ => "Export " ++ m.doc.shown m.library id ++ " as bounded portable library"
    let header := if short && problem.isSome then message (problem.getD "") .error else message title .ink
    let errors := if short then [] else [message (problem.getD "") .error]
    some (card ([header, pathField l inside typed] ++ errors ++ [buttons saving.title]))
  | .appendNat draft =>
    let gap := d.px 6
    let limit := (inside - gap).half
    let pair (a : String) (ta : Nat) (af : Bool) (b : String) (tb : Nat) (bf : Bool) : Box Target :=
      .row .baseline gap [button l a ta af limit, button l b tb bf limit]
    let modeRow := pair "Nat literal" Prompt.appendNumberTag (draft.mode == .number)
      "Nat successor" Prompt.appendSuccessorTag (draft.mode == .successor)
    let bodyLabel := if draft.mode == .number then "Value: " else "Prior Nat: "
    let fieldRow := pair ("Name: " ++ draft.name.text) Prompt.appendNameTag (draft.active == .name)
      (bodyLabel ++ draft.body.text) Prompt.appendBodyTag (draft.active == .body)
    let activeLabel := if draft.active == .name then "Simple ASCII name, without Lean identifier quotes"
      else if draft.mode == .number then "Natural number (1–18 decimal digits)"
      else "Existing simple Nat name; resolved and checked by Lean"
    let status := if m.appendAsked.isSome then message "Checking trusted module…" .dim
      else message (draft.problem.getD activeLabel) (if draft.problem.isSome then .error else .dim)
    let header := message "Append Nat at module end · trusted Lean check" .ink
    let warning := if short then [] else [message "Native only: checking trusted source can execute compile-time code." .dim]
    some (card ([header] ++ warning ++ [modeRow, fieldRow, pathField l inside draft.field,
      status, buttons "Append & check"]))
  | .discard _ true =>
    let question := "Discard the changes that aren't saved?"
    some (card [message (if l.wide question ≤ inside then question else "Discard changes?") .ink, buttons "Discard"])
  -- Asked by the platform, in its own box or dialog: nothing's drawn here.
  | .discard _ false | .file _ _ _ => none

end Boxed

end Progred
