import Lean.Elab.Frontend
import Lean.Elab.Import
import Progred.GidText
import Progred.Builtin

/-! Complete pre-expansion Lean Syntax in GID; a deliberately isolated v1
experiment, not the existing lossless reading projection. Original source
bytes are stored in ordered anchor chunks only. All original positions and
source-backed substrings refer to anchor cell identities, so edits can
change UTF-8 lengths without invalidating any later source offset. -/

open Lean Progred
namespace GidBootstrap

def versionKey := cell! "e169ed7868f4472284df0253a4c81a01"
def fileKey := cell! "e169ed7868f4472284df0253a4c81a02"
def moduleKey := cell! "e169ed7868f4472284df0253a4c81a03"
def chunksKey := cell! "e169ed7868f4472284df0253a4c81a04"
def headerKey := cell! "e169ed7868f4472284df0253a4c81a05"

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

def encodeSubstring (source : String) (anchors : Anchors)
    (s : Substring.Raw) : Except String Value := do
  if s.str == source then
    return tagged "slice" [← encodePos anchors s.startPos,← encodePos anchors s.stopPos]
  else
    return tagged "detached" [Value.text s.str,natVal s.startPos.byteIdx,natVal s.stopPos.byteIdx]

def encodeInfo (source : String) (anchors : Anchors) : SourceInfo → Except String Value
  | .none => pure (tagged "none")
  | .original leading pos trailing endPos => do
    return tagged "original" [← encodeSubstring source anchors leading,← encodePos anchors pos,
      ← encodeSubstring source anchors trailing,← encodePos anchors endPos]
  | .synthetic p q canonical => do
    return tagged "synthetic" [← encodePos anchors p,← encodePos anchors q,
      Value.text (if canonical then "true" else "false")]

partial def encodeSyntax (source : String) (anchors : Anchors) : Syntax → Except String Value
  | .missing => pure (tagged "missing")
  | .node info k args => do
    return tagged "node" [← encodeInfo source anchors info,encodeName k,
      Value.listOf (← args.toList.mapM (encodeSyntax source anchors))]
  | .atom info val => do
    return tagged "atom" [← encodeInfo source anchors info,Value.text val]
  | .ident info raw val pre => do
    return tagged "ident" [← encodeInfo source anchors info,← encodeSubstring source anchors raw,
      encodeName val,Value.listOf (pre.map encPreresolved)]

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

def checkedSubstring (source : String) (a b : String.Pos.Raw) : Except String Substring.Raw := do
  unless a.byteIdx ≤ b.byteIdx && b.byteIdx ≤ source.utf8ByteSize do
    throw "Invalid substring bounds"
  unless (String.fromUTF8? (source.toUTF8.extract a.byteIdx b.byteIdx)).isSome do
    throw "Substring cuts through UTF-8"
  return ⟨source,a,b⟩

def decodeSubstring (d : Decoding) (v : Value) : Except String Substring.Raw := do
  match ← tagOf v with
  | ("slice",[a,b]) => checkedSubstring d.source (← decodePos d a) (← decodePos d b)
  | ("detached",[s,a,b]) => checkedSubstring (← textOf s) ⟨← natOf a⟩ ⟨← natOf b⟩
  | _ => throw "Malformed source substring"

def decodeInfo (d : Decoding) (v : Value) : Except String SourceInfo := do
  match ← tagOf v with
  | ("none",[]) => return .none
  | ("original",[l,p,t,q]) =>
    return .original (← decodeSubstring d l) (← decodePos d p)
      (← decodeSubstring d t) (← decodePos d q)
  | ("synthetic",[p,q,b]) =>
    let s ← textOf b
    unless s == "true" || s == "false" do throw "Malformed synthetic canonical flag"
    return .synthetic (← decodePos d p) (← decodePos d q) (s == "true")
  | _ => throw "Malformed SourceInfo"

partial def decodeSyntax (d : Decoding) (v : Value) : Except String Syntax := do
  match ← tagOf v with
  | ("missing",[]) => return .missing
  | ("node",[info,k,args]) =>
    return .node (← decodeInfo d info) (← decodeName k)
      (← (← listOf args).mapM (decodeSyntax d)).toArray
  | ("atom",[info,val]) =>
    return .atom (← decodeInfo d info) (← textOf val)
  | ("ident",[info,raw,val,pre]) =>
    return .ident (← decodeInfo d info) (← decodeSubstring d raw)
      (← decodeName val) (← (← listOf pre).mapM decPreresolved)
  | _ => throw "Malformed Lean Syntax"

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

unsafe def makeDocument (file : String) (moduleName : Name) (source : String)
    (header : Syntax) (commands : Array Captured) : IO Document := do
  let offsets := (0 :: source.utf8ByteSize :: (syntaxPoints source header ++
    commands.toList.flatMap (fun c => c.beginPos.byteIdx :: syntaxPoints source c.stx))).eraseDups
  let offsets := offsets.mergeSort (fun a b => decide (a ≤ b))
  check (offsets.all (fun p => p ≤ source.utf8ByteSize)) "Syntax location outside input"
  let ids ← offsets.mapM fun _ => CellId.new
  let anchors : Anchors := offsets.zip ids
  let mut cells : Std.ExtTreeMap CellId Value := {}
  let ps := anchors.toArray
  for i in [:ps.size] do
    let (start,id) := ps[i]!
    let stop := if i+1 < ps.size then ps[i+1]!.1 else source.utf8ByteSize
    cells := cells.insert id (.blob (source.toUTF8.extract start stop).data.toList)
  let headerId ← CellId.new
  cells := cells.insert headerId (← getOK (encodeSyntax source anchors header))
  let mut commandIds : Array Value := #[]
  for c in commands do
    let id ← CellId.new
    let value ← getOK do
      return tagged "command" [← encodePos anchors c.beginPos,← encodeSyntax source anchors c.stx]
    cells := cells.insert id value
    commandIds := commandIds.push (.cell id)
  for (id,n) in [(versionKey,"Syntax schema"),(fileKey,"Virtual source filename"),
      (moduleKey,"Logical module name"),(chunksKey,"Exact byte chunks / source anchors"),
      (headerKey,"Lean module header")] do
    cells := cells.insert id (Builtin.named n)
  return { root := some (Value.ofKind Kinds.notebook [
    (versionKey,Value.text "Lean4.34/Syntax1"),(fileKey,Value.text file),
    (moduleKey,encodeName moduleName),(chunksKey,Value.listOf (ids.map .cell)),
    (headerKey,.cell headerId),(Kinds.entries,Value.listOf commandIds.toList)]), cells }

structure DecodedModule where
  file : String
  moduleName : Name
  decoded : Decoding
  header : Syntax
  commands : Array Captured

def commandCells (doc : Document) : Except String (List CellId) := do
  (← listOf (← fieldOf (← rootOf doc) Kinds.entries)).mapM cellOf

def decodeDocument (doc : Document) : Except String DecodedModule := do
  let root ← rootOf doc
  unless (← textOf (← fieldOf root versionKey)) == "Lean4.34/Syntax1" do
    throw "Unsupported exact Lean syntax schema"
  let file ← textOf (← fieldOf root fileKey)
  let moduleName ← decodeName (← fieldOf root moduleKey)
  let d ← decodeSource doc
  let header ← decodeSyntax d (← defnOf doc (← cellOf (← fieldOf root headerKey)))
  let ids ← commandCells doc
  unless ids.eraseDups == ids do throw "Duplicate command cell identity"
  let commands ← ids.mapM fun c => do
    let ("command",[beginPos,stx]) ← tagOf (← defnOf doc c) | throw "Malformed command cell"
    return { beginPos := ← decodePos d beginPos, stx := ← decodeSyntax d stx : Captured }
  return ⟨file,moduleName,d,header,commands.toArray⟩

-- Explicit non-source-parser codec control exercises constructors that the
-- real Toolpaths parser may not populate: missing/empty nodes, synthetic
-- provenance, numeric name components and nonempty preresolutions.
def codecControl : IO Unit := do
  let id ← CellId.new
  let anchors : Anchors := [(0,id)]
  let raw : Substring.Raw := ⟨"quoted",⟨0⟩,⟨6⟩⟩
  let name := Name.num (Name.str .anonymous "scope") 42
  let sample : Syntax := .node (.synthetic 0 0 true) (Name.mkSimple "control") #[
    .missing, .node .none (Name.mkSimple "empty") #[],
    .atom (.synthetic 0 0 false) "token",
    .ident (.synthetic 0 0 true) raw name [
      .namespace (Name.mkSimple "Example"), .decl name ["field"]]]
  let encoded ← getOK (encodeSyntax "" anchors sample)
  let decoded ← getOK (decodeSyntax ⟨"",anchors⟩ encoded)
  check (sample.eqWithInfo decoded) "Full syntax codec control failed"

end GidBootstrap
