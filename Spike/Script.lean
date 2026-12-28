import Deui.App

/-! Events written out as words, for playing through an editor with no
window: keys, what's typed, the pointer, the window resized or moved to a
display of another density; and words picked at random. -/

open Deui

def type (s : String) : List App.Event := [.text s]
def key (code : UInt32) (mods : UInt32 := 0) : List App.Event := [.key code true mods]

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

/-- The window, written out: `%w,h` is the window resized to so many
pixels, and `%n` its display now showing a unit as `n` 480ths of a
pixel. -/
def window (word : String) : Option (List App.Event) :=
  if word.startsWith "%" then
    match ((word.drop 1).toString.splitOn ",").map (·.toNat?) with
    | [some width, some height] => some [.resize width.toUInt32 height.toUInt32]
    | [some pixels] => some [.density ⟨pixels, 480⟩]
    | _ => none
  else none

/-- A step written out: words apart by spaces, each typed as it is, or a
key in angle brackets: `<enter>`, `<tab>`, `<c-z>`, `<s-enter>`, `<wheel-down>`,
`<wheel-up>`, `<wheel-left>`, `<wheel-right>`; or the
pointer (`pointer`); or the window (`window`). -/
def script (s : String) : List App.Event :=
  (s.splitOn " ").flatMap fun word =>
    match (pointer word).orElse fun _ => window word with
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
      | "wheel-left" => [.scroll 0 0 1 0]
      | "wheel-right" => [.scroll 0 0 (-1) 0]
      | "wheel-down" => [.scroll 0 0 0 (-1)]
      | "wheel-up" => [.scroll 0 0 0 1]
      | "close" => [.close]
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
   "<c-enter>", "<s-enter>", "<c-c>", "<c-v>", "<c-x>", "<f10>", "<s-f10>", "<c-n>", "<c-o>", "<c-s>",
   "<s-left>", "<s-left>", "<s-right>", "<home>", "<end>", "<s-home>", "<c-left>", "<c-s-right>", "<c-a>", "<del>",
   "<c-back>", "two words", "<c-\\>", "<c-s-\\>", "<c-1>", "<c-2>", "<c-3>", "<c-4>", "<c-5>", "<c-6>", "<c-e>",
   "<c-g>", "<c-s-g>", "<c-l>", "<c-[>", "<c-s-d>", "<c-s-r>", "<c-s-p>", "<c-s-b>", "<c-s-f>", "<wheel-down>", "<wheel-up>"]

/-- A fuzz's next step: one of the keys, or now and then the pointer,
pressed somewhere in the window, once or twice or three times, with Shift
or held, or moved, or let go; or the window resized, from too narrow for
most lines to wider than any, or its display's density changed. -/
def fuzzWord : IO String := do
  let pick ← IO.rand 0 (fuzzKeys.length + 13)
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
  | 9 => return "^"
  | 10 | 11 | 12 => return s!"%{← IO.rand 120 1400},{← IO.rand 80 900}"
  | _ => return s!"%{[480, 600, 720, 960].getD (← IO.rand 0 3) 480}"
