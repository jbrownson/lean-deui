import Progred.Occ

/-!
The editor's colors, each an opaque 0xRRGGBB: what's washed is the wash's
color on paper, already blended.
-/

namespace Progred.Editor

def paper : UInt32 := 0xFCFBF8
def wash : UInt32 := 0xE4ECE7
def accent : UInt32 := 0x286C63
def card : UInt32 := 0xFFFFFF
def chosen : UInt32 := 0xE2EDE8
def mistaken : UInt32 := 0xFAE5E0
def same : UInt32 := 0xE9EFE9
def picked : UInt32 := 0xC8DFD5
/-- The menu bar's. -/
def barColor : UInt32 := 0xF3F3EF
def chromeInk : UInt32 := 0x283530
def chromeMuted : UInt32 := 0x5A6862
def chromeSelected : UInt32 := 0xDCEAE3
/-- A soft dividing rule, distinct from readable delimiter glyphs. -/
def ruleColor : UInt32 := 0xDADCD6
def cardEdge : UInt32 := 0xCDD3CC
/-- Underline of an ordinary named control, not the selection or caret. -/
def controlRule : UInt32 := 0xA5B7AD
/-- What the pointer is on: a faint wash of the accent, and a ring of it,
lighter than the selection's; and fainter still, the other places the cell
it's on is. As the Rust version's hover marks, on paper. -/
def hoverWash : UInt32 := 0xEFF3ED
def hoverRing : UInt32 := 0x82A79A
def hoverSame : UInt32 := 0xF0F4EE

def color : Face → UInt32
  | .ink => 0x252F2C
  | .name => 0x2E5D57
  | .label => 0x525E58
  | .string | .controlText => 0x424940
  | .number | .controlNumber => 0x266650
  | .dim => 0x5E6C63
  | .delimiter => 0x708078
  | .result => 0x29634D
  | .error => 0xA32F2B
  -- Slim uses quiet code colors; only semantic roles receive accents.
  | .code => 0x28342E
  | .keyword => 0x875237
  | .reference => 0x305A5C
  | .binding => 0x33443B
  | .typeName => 0x486657
  | .operator => 0x38493E
  | .title | .sectionHeading => 0x25332E
  | .sourceHeading => 0x26332D
  | .sourceHeadingKeyword => 0x805338
  | .sourceHeadingName => 0x25473E
  | .sourceNote => 0x536259
  | .sourceProof => 0x48594F
  | .sourceMeta => 0x68736B

end Progred.Editor
