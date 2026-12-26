import Progred.Window

/-! Walk the stops of the actual chosen layout, without assuming a width,
a preset, or coordinates in the example documents. -/

open Progred Deui

/-- A path, said in full. -/
def fullPath (path : Path) : String := " ".intercalate (path.map fun
  | .key c => c.short
  | .element p => s!"#{p}"
  | .follow => "→")

namespace Walk

private def require (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def place (s : Selection) := (s.stage, s.anchor.getD s.path)

private def tabs (w : Boxed.Window) (stops : List Occ) (backward : Bool) : IO (List (Stage × Path)) := do
  let mut current := w
  let mut seen := []
  for _ in [:stops.length + 1] do
    current := (current.step (.key Model.keyTab true (if backward then App.Mods.shift else 0))).sent
    let some sel := current.m.selection | return seen.reverse
    require current.page.drawn "Tab reached an invisible selection"
    require (current.m.undo.length == w.m.undo.length && current.m.dirty == w.m.dirty) "Tab edited the document"
    let stop := place sel
    require (!seen.contains stop) s!"Tab cycled at {fullPath stop.2}"
    seen := stop :: seen
  throw (IO.userError "Tab did not terminate after the painted stops")

private def arrowExit (w : Boxed.Window) : Bool := Id.run do
  let start := w.m.selection.map (·.path)
  for key in [Model.keyUp, Model.keyDown, Model.keyLeft, Model.keyRight] do
    let edge := if key == Model.keyLeft then w.step (.key Model.keyHome true 0)
      else if key == Model.keyRight then w.step (.key Model.keyEnd true 0) else w
    let moved := edge.step (.key key true 0)
    if moved.m.selection.isSome && moved.m.selection.map (·.path) != start then return true
  return false

/-- Compare both independent Tab walks and exercise every arrow target
from the same starting layout, including paths through shared cells. -/
def navigation (start : Boxed.Window) (widths : List UInt32 := [360, 640, 1100]) : IO Unit := do
  for width in widths do
    let mut w := start.step (.resize width 640)
    for _ in [:4] do w := w.step (.key Model.keyEscape true 0)
    require w.m.selection.isNone "Could not clear the selection"
    let stops := w.page.pieces.flatMap fun piece => piece.fitted.occs.filter fun o => Model.isTabStop o.kind
    let forward ← tabs w stops false
    let backward ← tabs w stops true
    require (forward == backward.reverse) s!"Tab directions disagree at {width}"
    for o in stops do
      require (forward.any (·.2 == o.path)) s!"Tab skipped {repr o.kind} at {fullPath o.path}"
    let arrows := w.page.pieces.flatMap fun part => part.lines.flatten
    let mut rooms := []
    for o in arrows do
      let selected := (w.edited (w.m.select o).emitted).settled
      let some room := selected.page.selectedRoom | throw (IO.userError "Missing highlight")
      require (selected.m.selection.any (·.path == o.path)) "An arrow stop selected another path"
      if arrows.length > 1 then require (arrowExit selected) s!"No arrow leaves {fullPath o.path}"
      -- A text caret and a washed value can occupy the same rectangle.
      let highlight := (room, (Boxed.typing selected.m selected.page).isSome)
      for (path, other) in rooms do
        if path != o.path && (path.isPrefixOf o.path || o.path.isPrefixOf path) then
          require (highlight != other) s!"Parent and child have the same highlight {fullPath path}, {fullPath o.path}"
      rooms := (o.path, highlight) :: rooms

/-- Exercise each named preset with the page and cached edits used in the editor. -/
def presets (start : Boxed.Window) : IO Unit := do
  for (key, name, preset) in [('1', "All", Preset.all), ('2', "Plain", .plain), ('3', "Raw", .raw), ('8', "Slim", .slim)] do
    let w := start.step (.key key.toNat.toUInt32 true App.Mods.control)
    require (w.m.preset == preset) s!"Could not switch to {name}"
    for width in [360, 640, 1100] do
      try navigation w [width]
      catch e => throw (IO.userError s!"{name} at {width}: {e}")

end Walk
