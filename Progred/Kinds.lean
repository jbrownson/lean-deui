import Progred.Gid

/-!
The conventions on top of GID: kinds, literals and names, as fixed cells.
The ids are the Rust Progred's, so its files read here. A record's kind is
its `isa` field. A literal is a record of a kind with its `bytes`: text is
UTF-8, a number 8 little-endian bytes. A cell's name is the `name` field of
its definition.
-/

namespace Progred

/-- A fixed cell, from its 32 hex digits. -/
def cell! (hex : String) : CellId := (CellId.ofHex? hex).getD default

namespace Kinds

def isa := cell! "dbd7e1a38e30425fb1b408b2e446bb1b"
def bytes := cell! "fe06bf0459d2598aa29b30302e3b29b8"
def text := cell! "332529b8ea83a7ba10fd7f6d942e5016"
def f64 := cell! "ed11fde03b7c2c1ba2fccc3cdba5d561"
def u64 := cell! "fc77282178c2fa31b80aed2b8b6f7888"
def bool := cell! "b2d13b64336a9e808133d0c7d5e4981e"
def true_ := cell! "04831f9b704935059231eb111770e62e"
def false_ := cell! "8fcc0a2e5f26c72efd9e917a28919801"
def name := cell! "02e562654d6d0828d3a7559e6f75fffe"
def def_ := cell! "a9a53af4187f4715f1eebdf58e0c65c0"
def fields := cell! "003bb68cfb673326a483cd31b03ba27f"
def library := cell! "6a2a379c9d9553cedafcb3987e7891b7"
def defs := cell! "9c1a4dd291087eef39ac1d4020380ed0"
def functions := cell! "6a6a803312ecf3a652470a7cd2a9abcf"
def notebook := cell! "9111dde9a00f4106a817720187b45645"
def entries := cell! "26b6e7f1fc0d482da89e2a4835d2f789"
def section_ := cell! "9d30242da6ce9d5736c24e2adbd820ff"
def sectionBody := cell! "ac7cc432940c7cc64b315a5581108930"
def lambda := cell! "e4a0653134ca48379cab2e008bed03e7"
def params := cell! "195b378d0d31d90ab0d7366c15346b70"
def body := cell! "986143866eda2e2fbf9ab8484357a0c9"
def call := cell! "8dd318828a4c42cf9f2d5d1ba9b068fe"
def function := cell! "751fca4373debdd0b7e6eb73e08d684b"
def valueWrapper := cell! "f615f8d777294ffd9e5296faf34edd9d"
def value := cell! "5adde9ececa6ad57c81a3b2907e75e08"
def async := cell! "4b5ff6f08fa1a1d1772803478dad3db8"
def evaluation := cell! "549dd85073474d6296d773c8df9c0526"
def expression := cell! "ccc55b0eb63b9f564ea74436094d4014"

/-- A function Lean supplies, which the document calls by its cell
(`Progred/Skinny.lean`): `{isa: lean function, name, params}`. New here. -/
def leanFunction := cell! "b8932235933f5a00e98a063a3ff6311d"
/-- How a kind's records are drawn, on the kind's def: a layout, or a
function of the record that gives one. The Rust version's cell. -/
def projection := cell! "873503e2e37a1722a0dd21399be9ee7f"
/-- Explicit per-definition portable projection policy. The field is
ordinary graph metadata, not a launch setting or execution permission. -/
def projectionProfile := cell! "02ef2de56c1409a85e5e45ace1828de3"
def portableProjectionV1 := cell! "6a0256c292fce135c9caa008a066dda8"
/-- Reserved ordinary graph descriptor and persisted reference identities.
The descriptor carries a single exact portable source kind, never a
compiler permission. Host validation supplies the actual source capsule. -/
def portableLibraryDescriptor := cell! "3e8d9bc68e84244d195f22f7722944df"
def portableLibraryRoot := cell! "4aacf18acfe234099f8483f5b8d44335"
def portableLibraries := cell! "62ab8bf6b9aa267101beb858d68a2655"
def portableLibraryRef := cell! "1f1a06d2f677bea2c18d33f2666df146"
def portableLibraryPath := cell! "fb3fcfde2b12db0784fae4d70fb64713"
/-- A parameter's type, on the parameter's definition, and what a lambda
returns, on the lambda: Skinny expressions that are types. New here. -/
def type_ := cell! "c66b9576e877d337b605e9dea35a2c11"
def returns := cell! "6f67b36c0228799e333f2ec9e075a555"
/-- Custom completion offers, on a field or kind definition: a list of cells
or values offered first when filling a hole for that field or kind. -/
def offers := cell! "f19d242378c0c22620d533a99af261c5"
/-- A named template supplied by a library for an empty document. -/
def startingPoint := cell! "d0c3ae5af790046149a890dc44593d65"
/-- External library documents referenced by a document root: a list of
`.gid` file paths whose definitions are merged into the read-only library. -/
def libraries := cell! "5764cb3c03d230997de6bbae85a9894c"
/-- Explicitly attached data-only libraries. Distinct metadata preserves
the static import policy across save/open, without changing legacy paths. -/
def staticLibraries := cell! "d00681f83bad40f6a0698265185fe50f"
/-- A local `let` binding expression: `{isa: let, binding, value, body}`. -/
def let_ := cell! "1334f75321fa8ecbddf07da5247bd66d"
def binding := cell! "db8c95ac5862bbfb4a2e04b1075f6254"

end Kinds

namespace Value

/-- A record's kind: the cell its `isa` holds. -/
def kind? (v : Value) : Option CellId :=
  match v.field? Kinds.isa with
  | some (.cell k) => some k
  | _ => none

/-- A record of a kind, from its other fields. -/
def ofKind (kind : CellId) (fields : List (CellId × Value)) : Value :=
  .record (fields.foldl (fun record (l, v) => record.set l trivial v) (.cons Kinds.isa trivial (.cell kind) .nil))

/-- A literal: a record of a kind with its bytes. -/
def literal (kind : CellId) (bytes : List UInt8) : Value :=
  ofKind kind [(Kinds.bytes, .blob bytes)]

/-- A literal's bytes, if the value is a literal of the kind. -/
def literal? (v : Value) (kind : CellId) : Option (List UInt8) :=
  if v.kind? == some kind then
    match v.field? Kinds.bytes with
    | some (.blob b) => some b
    | _ => none
  else none

def text (s : String) : Value := literal Kinds.text s.toUTF8.toList

def text? (v : Value) : Option String :=
  (v.literal? Kinds.text).bind fun b => String.fromUTF8? (ByteArray.mk b.toArray)

def bytes8 (n : UInt64) : List UInt8 := (List.range 8).map fun i => (n >>> (8 * i).toUInt64).toUInt8

/-- Both kinds of machine number require the entire eight-byte payload. -/
def word8 (b : List UInt8) : Option UInt64 :=
  if b.length == 8 then some (b.reverse.foldl (fun acc x => acc * 256 + x.toUInt64) 0)
  else none

def u64 (n : UInt64) : Value := literal Kinds.u64 (bytes8 n)

def u64? (v : Value) : Option Nat := ((v.literal? Kinds.u64).bind word8).map UInt64.toNat

def f64 (x : Float) : Value := literal Kinds.f64 (bytes8 x.toBits)

def f64? (v : Value) : Option Float := ((v.literal? Kinds.f64).bind word8).map Float.ofBits

set_option maxHeartbeats 800000 in
/-- Reading a freshly encoded payload preserves every bit, including the
high byte and floating-point sign and exponent bits. -/
theorem word8_bytes8 (x : UInt64) : word8 (bytes8 x) = some x := by
  unfold bytes8
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] by rfl]
  simp only [word8, List.length_map]
  apply congrArg some
  apply UInt64.toNat_inj.mp
  have bound := x.toNat_lt
  simp [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  omega

/-- No short payload is padded and no long payload is truncated, even
when its first eight bytes would be a valid number. -/
theorem word8_size (bytes : List UInt8) : (word8 bytes).isSome ↔ bytes.length = 8 := by
  unfold word8
  split <;> simp_all

/-- Only well-sized literals can be treated as numbers by the editor. -/
theorem literal_sizes (v : Value) :
    (v.u64?.isSome ↔ ∃ b, v.literal? Kinds.u64 = some b ∧ b.length = 8) ∧
    (v.f64?.isSome ↔ ∃ b, v.literal? Kinds.f64 = some b ∧ b.length = 8) := by
  constructor
  · cases h : v.literal? Kinds.u64 <;> simp [u64?, h, word8_size]
  · cases h : v.literal? Kinds.f64 <;> simp [f64?, h, word8_size]

end Value

/-- Definitions the program supplies, read-only: cells the document can
refer to but doesn't hold. -/
abbrev Library := List (CellId × Value)

namespace Library

/-- Extract a read-only library from a `.gid` document's definitions. -/
def ofDocument (d : Document) : Library := d.cells.toList

/-- Merge an extra library ahead of a base library (`extra` takes precedence). -/
def merge (extra base : Library) : Library := extra ++ base

end Library

namespace Document

/-- External library file paths listed in a document's `libraries` field. -/
def libraryPaths (d : Document) : List String :=
  match d.root.bind (·.field? Kinds.libraries) with
  | some (.list items) => items.toList.filterMap fun (_, v) => v.text?
  | _ => []

/-- A cell's definition: the document's, else the library's. -/
def lookup? (d : Document) (lib : Library) (c : CellId) : Option Value :=
  (d.definition? c).orElse fun _ => (lib.find? (·.1 == c)).map (·.2)

/-- A cell's name, if its definition has one that isn't empty. -/
def name? (d : Document) (lib : Library) (c : CellId) : Option String :=
  match ((d.lookup? lib c).bind (·.field? Kinds.name)).bind Value.text? with
  | some "" => none
  | n => n

/-- How a cell shows: its name, else `…` and its last 5 hex digits. -/
def shown (d : Document) (lib : Library) (c : CellId) : String :=
  (d.name? lib c).getD c.short

/-- The value along a path from the root, following cells to their
definitions, the library's too. -/
def find? (d : Document) (lib : Library) (path : Path) : Option Value :=
  go d.root path
where
  go : Option Value → Path → Option Value
    | v, [] => v
    | some (.cell c), .follow :: rest => go (d.lookup? lib c) rest
    | some v, s :: rest => go (v.pathStep? s) rest
    | none, _ :: _ => none

/-- Whether a write along a path lands in the document: not in a cell the
library defines. -/
def writable (d : Document) (lib : Library) (path : Path) : Bool :=
  match split path with
  | (none, _) => true
  | (some toCell, _) =>
    match d.find? lib toCell with
    | some (.cell c) => !(lib.any (·.1 == c))
    | _ => false

end Document

end Progred
