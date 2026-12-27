/-!
Fonts, and how wide text set in one is. They're part of the program:
a proportional one for reading, a monospace one for what reads better
with its characters in columns, and a proportional semibold for headings. The native side
(native/text.c) asks HarfBuzz, which shapes the text as the screen will
draw it; so what's measured is what's drawn.
-/

namespace Deui

/-- A bundled font. A character one lacks falls back to the regular faces, if available. -/
inductive Font where
  | sans
  | mono
  | strong
  deriving DecidableEq, Repr, Inhabited

@[extern "deui_text_width"]
private opaque textWidth (font : UInt8) (size : UInt32) (text : @& String) : UInt32

/-- How wide text is, set in a font at `size` pixels: to the nearest pixel.
A function of what it's given, since the fonts never change; the laws that
lay text out hold whatever it says. -/
def Font.width (f : Font) (size : UInt32) (text : String) : Nat :=
  (textWidth (match f with | .sans => 0 | .mono => 1 | .strong => 2) size text).toNat

@[extern "deui_text_height"]
private opaque textHeight (font : UInt8) (size : UInt32) : UInt32

/-- How tall text set in a font is: the font's ascent and its descent at
`size` pixels, to the pixel above. Text is drawn within this from its
top, the tails of its letters (g, y) included. -/
def Font.height (f : Font) (size : UInt32) : Nat :=
  (textHeight (match f with | .sans => 0 | .mono => 1 | .strong => 2) size).toNat

@[extern "deui_text_carets"]
private opaque textCarets (font : UInt8) (size : UInt32) (text : @& String) : Array Nat

/-- Where a caret stands before each character of a text set in a font,
and after the last, in pixels from the text's left: one more than the text
has characters. The text is shaped whole, so a caret is where the
characters are drawn; characters drawn as one (fi) share its width. -/
def Font.carets (f : Font) (size : UInt32) (text : String) : Array Nat :=
  textCarets (match f with | .sans => 0 | .mono => 1 | .strong => 2) size text

end Deui
