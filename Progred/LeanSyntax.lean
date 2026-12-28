import Lean.Elab.Frontend
import Lean.Elab.Import
import Progred.GidText
import Progred.LeanData

/-! Complete pre-expansion Lean Syntax in GID. This versioned compiler
representation is not the existing lossless reading projection. Original source
bytes are stored in ordered anchor chunks only. All original positions and
source-backed substrings refer to anchor cell identities, so edits can
change UTF-8 lengths without invalidating any later source offset. -/

open Lean Progred
namespace Progred.LeanSyntax

def versionKey := LeanData.compilerGraphVersionField
def fileKey := LeanData.compilerFileField
def moduleKey := LeanData.compilerModuleField
def chunksKey := LeanData.compilerSourceOrderField
def headerKey := LeanData.compilerHeaderField

def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

def getOK {a : Type} : Except String a → IO a
  | .ok v => pure v
  | .error e => throw (IO.userError e)

def tagged (t : String) (xs : List Value := []) : Value :=
  Value.listOf (Value.text t :: xs)

def listOf (v : Value) : Except String (List Value) :=
  match v with
  | .list xs => .ok (xs.toList.map (·.2))
  | _ => .error "Expected ordered GID list"

def textOf (v : Value) : Except String String :=
  match v.text? with
  | some s => .ok s
  | none => .error "Expected GID text"

def tagOf (v : Value) : Except String (String × List Value) := do
  let xs ← listOf v
  let t :: rest := xs | throw "Missing syntax constructor tag"
  return (← textOf t, rest)

def natVal (n : Nat) : Value := Value.text (toString n)

def natOf (v : Value) : Except String Nat := do
  let t ← textOf v
  let some n := t.toNat? | throw "Expected decimal natural number"
  return n

def cellOf (v : Value) : Except String CellId :=
  match v with
  | .cell c => .ok c
  | _ => .error "Expected anchor/command cell reference"

def fieldOf (v : Value) (k : CellId) : Except String Value :=
  match v.field? k with
  | some x => .ok x
  | none => .error s!"Missing GID field {k.hex}"

def defnOf (doc : Document) (c : CellId) : Except String Value :=
  match doc.definition? c with
  | some v => .ok v
  | none => .error s!"Missing GID cell {c.hex}"

def rootOf (doc : Document) : Except String Value :=
  match doc.root with
  | some v => .ok v
  | none => .error "Missing GID module root"

def encodeName : Name → Value
  | .anonymous => tagged "anonymous"
  | .str p s => tagged "str" [encodeName p,Value.text s]
  | .num p n => tagged "num" [encodeName p,natVal n]

partial def decodeName (v : Value) : Except String Name := do
  match ← tagOf v with
  | ("anonymous",[]) => return .anonymous
  | ("str",[p,s]) => return .str (← decodeName p) (← textOf s)
  | ("num",[p,n]) => return .num (← decodeName p) (← natOf n)
  | _ => throw "Malformed Lean Name"

def encPreresolved : Syntax.Preresolved → Value
  | .namespace n => tagged "namespace" [encodeName n]
  | .decl n fields => tagged "decl" [encodeName n,Value.listOf (fields.map Value.text)]

def decPreresolved (v : Value) : Except String Syntax.Preresolved := do
  match ← tagOf v with
  | ("namespace",[n]) => return .namespace (← decodeName n)
  | ("decl",[n,fields]) =>
    return .decl (← decodeName n) (← (← listOf fields).mapM textOf)
  | _ => throw "Malformed preresolution"

def substringPoints (source : String) (s : Substring.Raw) : List Nat :=
  if s.str == source then [s.startPos.byteIdx,s.stopPos.byteIdx] else []

def infoPoints (source : String) : SourceInfo → List Nat
  | .none => []
  | .original leading pos trailing endPos =>
    [pos.byteIdx,endPos.byteIdx] ++ substringPoints source leading ++ substringPoints source trailing
  | .synthetic p q _ => [p.byteIdx,q.byteIdx]

partial def syntaxPoints (source : String) : Syntax → List Nat
  | .missing => []
  | .node info _ args => infoPoints source info ++ args.toList.flatMap (syntaxPoints source)
  | .atom info _ => infoPoints source info
  | .ident info raw _ _ => infoPoints source info ++ substringPoints source raw

abbrev Anchors := List (Nat × CellId)

def encodePos (anchors : Anchors) (p : String.Pos.Raw) : Except String Value := do
  let some (_,c) := anchors.find? (fun x => x.1 == p.byteIdx)
    | throw s!"Missing source boundary {p.byteIdx}"
  return .cell c

/-- An ephemeral index of the existing ordered anchor identities. No new
schema, persistence or identity generation. Preserve the first occurrence
for arbitrary lists, including a normalized deleted suffix whose distinct
IDs share one byte position. The ordered list remains the source authority. -/
structure AnchorIndex where
  byPosition : Std.HashMap Nat CellId := {}
  byIdentity : Std.HashMap CellId Nat := {}

def AnchorIndex.of (anchors : Anchors) : AnchorIndex :=
  -- Lean's foldr has a tail-recursive array implementation at runtime.
  -- Inserting from the right means the first original occurrence wins.
  anchors.foldr (fun (p,c) index =>
    { byPosition := index.byPosition.insert p c
      byIdentity := index.byIdentity.insert c p }) {}

/-- The transient lookups equal the old ordered searches for every list,
not only well-formed or unique capture anchors. -/
theorem AnchorIndex.byPosition_find (anchors : Anchors) (p : Nat) :
    (AnchorIndex.of anchors).byPosition[p]? = (anchors.find? (fun x => x.1 == p)).map Prod.snd := by
  induction anchors with
  | nil => simp [AnchorIndex.of]
  | cons a rest ih =>
    rcases a with ⟨q,c⟩
    simp only [AnchorIndex.of, List.foldr_cons, Std.HashMap.getElem?_insert, List.find?_cons]
    change (if q == p then some c else (AnchorIndex.of rest).byPosition[p]?) = _
    rw [ih]
    cases h : q == p <;> simp

theorem AnchorIndex.byIdentity_find (anchors : Anchors) (id : CellId) :
    (AnchorIndex.of anchors).byIdentity[id]? = (anchors.find? (fun x => x.2 == id)).map Prod.fst := by
  induction anchors with
  | nil => simp [AnchorIndex.of]
  | cons a rest ih =>
    rcases a with ⟨q,c⟩
    simp only [AnchorIndex.of, List.foldr_cons, Std.HashMap.getElem?_insert, List.find?_cons]
    change (if c == id then some q else (AnchorIndex.of rest).byIdentity[id]?) = _
    rw [ih]
    cases h : c == id <;> simp

def AnchorIndex.encodePos (index : AnchorIndex) (p : String.Pos.Raw) : Except String Value := do
  let some c := index.byPosition[p.byteIdx]? | throw s!"Missing source boundary {p.byteIdx}"
  return .cell c

def AnchorIndex.decodePos (index : AnchorIndex) (v : Value) : Except String String.Pos.Raw := do
  let id ← cellOf v
  let some p := index.byIdentity[id]? | throw "Unknown source anchor"
  return ⟨p⟩

theorem AnchorIndex.encodePos_eq (anchors : Anchors) :
    (AnchorIndex.of anchors).encodePos = Progred.LeanSyntax.encodePos anchors := by
  funext p
  unfold AnchorIndex.encodePos Progred.LeanSyntax.encodePos
  rw [byPosition_find]
  cases h : anchors.find? (fun x => x.1 == p.byteIdx) with
  | none => rfl
  | some pair => cases pair; rfl

/-- The encoder has one syntax traversal; a lookup is a parameter so
exact first-match linear semantics can be independently compared to the
transient index without maintaining a second encoder. -/
def encodeSubstringWith (source : String) (position : String.Pos.Raw → Except String Value)
    (s : Substring.Raw) : Except String Value := do
  if s.str == source then
    return tagged "slice" [← position s.startPos,← position s.stopPos]
  else
    return tagged "detached" [Value.text s.str,natVal s.startPos.byteIdx,natVal s.stopPos.byteIdx]

def encodeInfoWith (source : String) (position : String.Pos.Raw → Except String Value) : SourceInfo → Except String Value
  | .none => pure (tagged "none")
  | .original leading pos trailing endPos => do
    return tagged "original" [← encodeSubstringWith source position leading,← position pos,
      ← encodeSubstringWith source position trailing,← position endPos]
  | .synthetic p q canonical => do
    return tagged "synthetic" [← position p,← position q,
      Value.text (if canonical then "true" else "false")]

partial def encodeSyntaxWith (source : String) (position : String.Pos.Raw → Except String Value) : Syntax → Except String Value
  | .missing => pure (tagged "missing")
  | .node info k args => do
    return tagged "node" [← encodeInfoWith source position info,encodeName k,
      Value.listOf (← args.toList.mapM (encodeSyntaxWith source position))]
  | .atom info val => do
    return tagged "atom" [← encodeInfoWith source position info,Value.text val]
  | .ident info raw val pre => do
    return tagged "ident" [← encodeInfoWith source position info,← encodeSubstringWith source position raw,
      encodeName val,Value.listOf (pre.map encPreresolved)]

def encodeSubstring (source : String) (anchors : Anchors) (s : Substring.Raw) : Except String Value :=
  encodeSubstringWith source (encodePos anchors) s

def encodeInfo (source : String) (anchors : Anchors) (info : SourceInfo) : Except String Value :=
  encodeInfoWith source (encodePos anchors) info

def encodeSyntax (source : String) (anchors : Anchors) (stx : Syntax) : Except String Value :=
  encodeSyntaxWith source (AnchorIndex.of anchors).encodePos stx

theorem encodeSyntax_eq_linear (source : String) (anchors : Anchors) (stx : Syntax) :
    encodeSyntax source anchors stx = encodeSyntaxWith source (encodePos anchors) stx := by
  unfold encodeSyntax
  rw [AnchorIndex.encodePos_eq]

-- Every command has its own durable GID cell, separate begin-position
-- anchor from its first token (Lean's parser state records leading trivia).
structure Captured where
  beginPos : String.Pos.Raw
  stx : Syntax

structure Decoding where
  source : String
  anchors : Anchors

def decodePos (d : Decoding) (v : Value) : Except String String.Pos.Raw := do
  let id ← cellOf v
  let some (p,_) := d.anchors.find? (fun x => x.2 == id) | throw "Unknown source anchor"
  return ⟨p⟩

theorem AnchorIndex.decodePos_eq (d : Decoding) :
    (AnchorIndex.of d.anchors).decodePos = Progred.LeanSyntax.decodePos d := by
  funext v
  unfold AnchorIndex.decodePos Progred.LeanSyntax.decodePos
  cases h : cellOf v with
  | error e => rfl
  | ok id =>
    change (do
      let some p := (AnchorIndex.of d.anchors).byIdentity[id]? | throw "Unknown source anchor"
      return (⟨p⟩ : String.Pos.Raw) : Except String String.Pos.Raw) = (do
      let some (p,_) := d.anchors.find? (fun x : Nat × CellId => x.2 == id) | throw "Unknown source anchor"
      return (⟨p⟩ : String.Pos.Raw) : Except String String.Pos.Raw)
    rw [byIdentity_find]
    cases h' : d.anchors.find? (fun x => x.2 == id) with
    | none => rfl
    | some pair => cases pair; rfl

def checkedSubstring (source : String) (a b : String.Pos.Raw) : Except String Substring.Raw := do
  unless a.byteIdx ≤ b.byteIdx && b.byteIdx ≤ source.utf8ByteSize do
    throw "Invalid substring bounds"
  unless (String.fromUTF8? (source.toUTF8.extract a.byteIdx b.byteIdx)).isSome do
    throw "Substring cuts through UTF-8"
  return ⟨source,a,b⟩

def decodeSubstringWith (source : String) (position : Value → Except String String.Pos.Raw) (v : Value) : Except String Substring.Raw := do
  match ← tagOf v with
  | ("slice",[a,b]) => checkedSubstring source (← position a) (← position b)
  | ("detached",[s,a,b]) => checkedSubstring (← textOf s) ⟨← natOf a⟩ ⟨← natOf b⟩
  | _ => throw "Malformed source substring"

def decodeInfoWith (source : String) (position : Value → Except String String.Pos.Raw) (v : Value) : Except String SourceInfo := do
  match ← tagOf v with
  | ("none",[]) => return .none
  | ("original",[l,p,t,q]) =>
    return .original (← decodeSubstringWith source position l) (← position p)
      (← decodeSubstringWith source position t) (← position q)
  | ("synthetic",[p,q,b]) =>
    let s ← textOf b
    unless s == "true" || s == "false" do throw "Malformed synthetic canonical flag"
    return .synthetic (← position p) (← position q) (s == "true")
  | _ => throw "Malformed SourceInfo"

partial def decodeSyntaxWith (source : String) (position : Value → Except String String.Pos.Raw) (v : Value) : Except String Syntax := do
  match ← tagOf v with
  | ("missing",[]) => return .missing
  | ("node",[info,k,args]) =>
    return .node (← decodeInfoWith source position info) (← decodeName k)
      (← (← listOf args).mapM (decodeSyntaxWith source position)).toArray
  | ("atom",[info,val]) =>
    return .atom (← decodeInfoWith source position info) (← textOf val)
  | ("ident",[info,raw,val,pre]) =>
    return .ident (← decodeInfoWith source position info) (← decodeSubstringWith source position raw)
      (← decodeName val) (← (← listOf pre).mapM decPreresolved)
  | _ => throw "Malformed Lean Syntax"

def decodeSubstring (d : Decoding) (v : Value) : Except String Substring.Raw :=
  decodeSubstringWith d.source (decodePos d) v

def decodeInfo (d : Decoding) (v : Value) : Except String SourceInfo :=
  decodeInfoWith d.source (decodePos d) v

def decodeSyntax (d : Decoding) (v : Value) : Except String Syntax :=
  decodeSyntaxWith d.source (AnchorIndex.of d.anchors).decodePos v

theorem decodeSyntax_eq_linear (d : Decoding) (v : Value) :
    decodeSyntax d v = decodeSyntaxWith d.source (decodePos d) v := by
  unfold decodeSyntax
  rw [AnchorIndex.decodePos_eq]

-- Source chunks are the sole original-byte store. The last boundary
-- owns an empty chunk. Unchanged fragments keep their cell identities.
def anchorCells (doc : Document) : Except String (List CellId) := do
  let root ← rootOf doc
  (← listOf (← fieldOf root chunksKey)).mapM cellOf

def chunkBytes (doc : Document) (c : CellId) : Except String (List UInt8) := do
  match ← defnOf doc c with
  | .blob b => return b
  | _ => throw "Expected original source byte chunk"

def decodeSource (doc : Document) : Except String Decoding := do
  let ids ← anchorCells doc
  unless !ids.isEmpty && ids.eraseDups == ids do throw "Duplicate/missing source anchors"
  let mut bytes : Array UInt8 := #[]
  let mut anchors : Array (Nat × CellId) := #[]
  for id in ids do
    anchors := anchors.push (bytes.size,id)
    bytes := bytes ++ (← chunkBytes doc id).toArray
  let last ← match ids.getLast? with
    | some c => pure c
    | none => throw "No source boundaries"
  unless (← chunkBytes doc last).isEmpty do throw "Final source anchor must be empty"
  let some source := String.fromUTF8? ⟨bytes⟩ | throw "GID source is not valid UTF-8"
  return ⟨source,anchors.toList⟩

structure DecodedModule where
  file : String
  moduleName : Name
  decoded : Decoding
  header : Syntax
  commands : Array Captured
  /-- Transient positions of the editor's authorized identifier tokens.
  V1 captures have none; editor decoding supplies them from stable anchors. -/
  authoredIdentifiers : List (Nat × CellId) := []
  /-- Authorized numeric token starts for checking the real lexical boundary.
  Fixed/captured and retired source slices are not authoring permits. -/
  authoredNumerals : List (Nat × CellId) := []

def commandCells (doc : Document) : Except String (List CellId) := do
  (← listOf (← fieldOf (← rootOf doc) Kinds.entries)).mapM cellOf

def decodeDocument (doc : Document) : Except String DecodedModule := do
  let root ← rootOf doc
  unless (← textOf (← fieldOf root versionKey)) == "Lean4.34/Syntax1" do
    throw "Unsupported exact Lean syntax schema"
  let file ← textOf (← fieldOf root fileKey)
  let moduleName ← decodeName (← fieldOf root moduleKey)
  let d ← decodeSource doc
  let index := AnchorIndex.of d.anchors
  let header ← decodeSyntaxWith d.source index.decodePos (← defnOf doc (← cellOf (← fieldOf root headerKey)))
  let ids ← commandCells doc
  unless ids.eraseDups == ids do throw "Duplicate command cell identity"
  let commands ← ids.mapM fun c => do
    let ("command",[beginPos,stx]) ← tagOf (← defnOf doc c) | throw "Malformed command cell"
    return { beginPos := ← index.decodePos beginPos, stx := ← decodeSyntaxWith d.source index.decodePos stx : Captured }
  return ⟨file,moduleName,d,header,commands.toArray,[],[]⟩

end Progred.LeanSyntax
