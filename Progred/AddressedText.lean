import Progred.Kinds

namespace Progred

/-- A projection may name an owned descendant, never follow a cell or
    reconstruct a path from displayed text. The optional anchor is source
    provenance, checked against the current active authoritative graph. -/
structure TextAddress where
  steps : TreePath
  anchor : Option CellId := none
  deriving DecidableEq, Inhabited

namespace TextAddress

def encode (a : TextAddress) : Value :=
  Value.listOf ([Value.listOf (a.steps.map fun s =>
    match s with
    | .key k => .cell k
    | .element p => .blob p.val)] ++ (a.anchor.toList.map Value.cell))

def decode (v : Value) : Option TextAddress := do
  let .list items := v | none
  let (.list steps) :: rest := items.toList.map Prod.snd | none
  let anchor ← match rest with
    | [] => some none
    | [.cell c] => some (some c)
    | _ => none
  let path ← steps.toList.mapM fun (_,v) => do
    match v with
    | .cell k => some (.key k : TreeStep)
    | .blob bytes =>
      if h : bytes.getLast?.getD 0 ≠ 0 then some (.element ⟨bytes,h⟩) else none
    | _ => none
  guard (!path.isEmpty)
  return ⟨path,anchor⟩

end TextAddress

/-- A bound, read-only navigation target. The stored spelling is checked
    again before a command-click enters its ordinary value editor. -/
structure TextLink where
  owner : Path
  address : TextAddress
  expected : String
  record : Value
  deriving DecidableEq, Inhabited

def TextLink.path (l : TextLink) : Path := l.owner ++ l.address.steps.map TreeStep.step

def TextLink.matches (l : TextLink) (d : Document) (lib : Library) : Bool :=
  !l.address.steps.isEmpty && d.at? l.owner == some l.record &&
    d.at? l.path == some (Value.text l.expected) &&
    d.writable lib l.path

end Progred
