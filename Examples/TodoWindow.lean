import Examples.Todo
import Deui.Screen

/-! The to-do list in a window. -/

open Examples.Todo

def main : IO Unit := do
  let w ← Deui.Screen.Window.open "deui" 360 400
  let (width, height) ← w.size
  Deui.Screen.run (app (← w.density) width height) w 0x18191C items
