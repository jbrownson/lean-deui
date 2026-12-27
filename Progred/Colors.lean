import Progred.Occ

/-!
The editor's colors, each an opaque 0xRRGGBB: what's washed is the wash's
color on white, already blended.
-/

namespace Progred.Editor

def paper : UInt32 := 0xFFFFFF
def wash : UInt32 := 0xC7E2FF
def accent : UInt32 := 0x007AFF
def card : UInt32 := 0xF1F4F9
def chosen : UInt32 := 0xD3E4FF
def mistaken : UInt32 := 0xFFD9D6
def same : UInt32 := 0xE4ECF7
def picked : UInt32 := 0xB3D7FF
/-- The menu bar's. -/
def barColor : UInt32 := 0xF1F4F9
/-- What the pointer is on: a faint wash of the accent, and a ring of it,
lighter than the selection's; and fainter still, the other places the cell
it's on is. As the Rust version's hover marks, on white. -/
def hoverWash : UInt32 := 0xEBF4FF
def hoverRing : UInt32 := 0x73B6FF
def hoverSame : UInt32 := 0xF2F8FF

def color : Face → UInt32
  | .ink => 0x212B41
  | .name => 0x145BDB
  | .label => 0x7B3FC7
  | .string => 0xC34100
  | .number => 0x0B6E5A
  | .dim => 0x66738B
  | .delimiter => 0x8D9BB3
  | .result => 0x1A7F37
  | .error => 0xC62828
  -- Slim uses quiet code colors; only semantic roles receive accents.
  | .code => 0x283342
  | .keyword => 0x90532D
  | .reference => 0x22598D
  | .binding => 0x39445E
  | .typeName => 0x497063
  | .operator => 0x394251
  | .sourceHeading => 0x203149
  | .sourceHeadingKeyword => 0x86522E
  | .sourceHeadingName => 0x194775
  | .sourceNote => 0x657184
  | .sourceProof => 0x465364
  | .sourceMeta => 0x6C7789

end Progred.Editor
