import Examples.Todo
import Deui.Screen

/-! The to-do list in a window. -/

open Examples.Todo

def main : IO Unit :=
  Deui.Screen.run app "deui" 360 400 1579292 items
