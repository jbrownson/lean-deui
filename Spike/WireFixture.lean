import Deui.WebWire

open Lean Deui Deui.WebWire
def p (x y : Int) : Point := ⟨.ofDevice x, .ofDevice y⟩
def sz (w : Nat) : Pixels := .ofDevice w

def bitmap : Raster := (Raster.make? 2 1 (ByteArray.mk #[255,0,0,255, 0,255,0,127])).getD default

def source : Scene := .group (p 4 7) [
  .target (p (-2) 3) (sz 20) (sz 17) 13,
  .clip (p 10 15) [
    .shape (.fill [.move (p 1 2), .line (p 3 4), .curve (p 9 8) (p 7 6) (p 5 4), .close] 0x20ff8000),
    .shape (.stroke [.move (p 0 0), .line (p 10 10)] (sz 2) 0x7f223344),
    .shape (.text (p 5 10) .mono (sz 14) 0x000000ff "Lean λ 🧪"),
    .shape (.delimiter (p 12 15) .brace true (sz 18) (sz 35) (sz 9) 0x00ff00ff),
    .target (p 0 0) (sz 50) (sz 50) 27,
    .shape (.raster (p 3 9) (sz 12) (sz 8) bitmap)
  ] (sz 24) (sz 30)
]

def operations : List SceneEdit := [
  .translate (p (-5) 12),
  .update 1 (.update 0 (.translate (p 3 (-5)))),
  .update 1 (.update 1 (.translate (p (-1) (-2)))),
  .update 1 (.update 2 (.translate (p (-9) 7))),
  .update 1 (.update 3 (.translate (p 2 4))),
  .update 1 (.update 5 (.translate (p (-3) 8))),
  .update 1 (.shift 2 (p 11 9)),
  .update 1 (.insert 99 (.target (p 0 4) (sz 8) (sz 9) 11)),
  .update 1 (.delete 99),
  .insert 2 (.group (p 0 0) [.target (p 7 8) (sz 30) (sz 9) 30]),
  .update 0 (.insert 0 (.shape (.text (p 0 0) .sans (sz 12) 0 ""))),
  .update 1 (.delete 4), .shift 2 (p 3 3), .delete 99,
  .update 2 (.update 0 (.translate (p 0 10))), .delete 0,
  .insert 0 (.shape (.text (p 0 2) .sans (sz 12) 0 "insert"))
]

def main : IO Unit := do
  let mut current := source
  let mut states := #[scene current]
  for e in operations do
    current := e.apply current
    states := states.push (scene current)
  IO.println <| (Json.mkObj [("operations", edits operations), ("states", .arr states)]).compress
