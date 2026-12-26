import Deui.App

/-! Host-neutral screen event word protocol, shared by native SDL and Canvas. -/

namespace Deui.Screen

open Deui App

/-! ## Events

Each event's words, after its length: its kind, then its fields, a
coordinate as a Float's 64 bits in two words, high first.
  1 x y button down clicks mods   a mouse button, W3C's numbering, down 1 or
                             0, which press in a row (2: a double click),
                             and the modifiers held (App.Mods)
  2 x y               the mouse moved
  3 code down mods    a key, and the modifiers held (App.Mods)
  4 c c ...           text typed, as code points
  5 x y dx dy         the wheel, under (x, y)
  6                   the window asked to close
  7                   the mouse left the window
  8 on                the window gained (1) or lost (0) the focus
  9 width height      the window's new size, in pixels
  10 pixels           how many pixels the system's unit is now, in 480ths
  11 start length c ...  composition selection and text
A coordinate is in pixels. -/

def float (ws : Array UInt32) (i : Nat) : Float :=
  Float.ofBits ((ws.getD i 0).toUInt64 <<< 32 ||| (ws.getD (i + 1) 0).toUInt64)

def event (ws : Array UInt32) : Option Event :=
  let w := ws.getD
  match w 0 0 with
  | 1 => some (.press (float ws 1) (float ws 3) (w 5 0) (w 6 0 != 0) (w 7 1) (w 8 0))
  | 2 => some (.move (float ws 1) (float ws 3))
  | 3 => some (.key (w 1 0) (w 2 0 != 0) (w 3 0))
  | 4 => some (.text (String.ofList ((ws.extract 1 ws.size).toList.map fun c => Char.ofNat c.toNat)))
  | 5 => some (.scroll (float ws 1) (float ws 3) (float ws 5) (float ws 7))
  | 6 => some .close
  | 7 => some .leave
  | 8 => some (.focus (w 1 0 != 0))
  | 9 => some (.resize (w 1 0) (w 2 0))
  | 10 => some (.density ⟨(w 1 480).toNat, 480⟩)
  | 11 => some (.preedit (String.ofList ((ws.extract 3 ws.size).toList.map fun c => Char.ofNat c.toNat))
      (w 1 0).toNat (w 2 0).toNat)
  | _ => .none

/-- The events, from their words. -/
partial def readEvents (ws : Array UInt32) (at_ : Nat := 0) (acc : Array Event := #[]) : Array Event :=
  if at_ < ws.size then
    let n := (ws.getD at_ 0).toNat
    let acc := match event (ws.extract (at_ + 1) (at_ + 1 + n)) with
      | some e => acc.push e
      | .none => acc
    readEvents ws (at_ + 1 + n) acc
  else acc


end Deui.Screen
