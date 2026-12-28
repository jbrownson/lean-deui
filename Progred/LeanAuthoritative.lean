import Progred.LeanCompile
import Progred.LeanNumeric
import Progred.LeanImport

/-! Bounded editable module encoding. Existing LeanData.block source projection
renders the true source chunk leaves. Complete compiler Syntax is preserved
at the same command occurrence, inline (V1) or by ordinary GID reference
(V2), with source-backed numeric and identifier markers.
There is no stored second source string or independently editable atom value.
Original v1 byte-cell definitions move to leaf spellings, not copies. -/

open Lean Progred
open Progred.LeanSyntax Progred.LeanCompile
namespace Progred.LeanAuthoritative

def anchorKey := LeanData.anchorKey
def astKey := LeanData.compilerSyntaxField
def astSealKey := cell! "e169ed7868f4472284df0253a4c81a08"
def modeKey := LeanData.modeKey
def editableKey := LeanData.editableKey

-- Accidental unsupported-edit guards, not a cryptographic authenticity
-- claim. No original source bytes live in the guards.
def mix (a b : UInt64) : UInt64 := (a ^^^ b) * 1099511628211
def byteSeal (bs : List UInt8) : UInt64 :=
  bs.foldl (fun h b => mix h b.toNat.toUInt64) 14695981039346656037

partial def valueSeal : Value → UInt64
  | .blob bs => mix (mix 1 bs.length.toUInt64) (byteSeal bs)
  | .cell c => mix (mix 2 c.hi) c.lo
  | .list xs => xs.toList.foldl (fun h (_,v) => mix h (valueSeal v)) (mix 3 xs.size.toUInt64)
  | .record fs => fs.toList.foldl (fun h (k,v) => mix (mix (mix h k.hi) k.lo) (valueSeal v))
      (mix 4 fs.size.toUInt64)

def bytesValue (bs : List UInt8) : Value :=
  (String.fromUTF8? ⟨bs.toArray⟩).map Value.text |>.getD (.blob bs)

def spellingBytes (v : Value) : Except String (List UInt8) := do
  match ← fieldOf v LeanData.spelling with
  | .blob b => return b
  | text => return (← textOf text).toUTF8.data.toList

def leafValue (category : String) (anchor : CellId) (bytes : List UInt8) : Value :=
  Value.ofKind LeanData.leaf [(LeanData.tag,Value.text category),
    (LeanData.spelling,bytesValue bytes),(anchorKey,.cell anchor)]

def nodeValue (category : String) (parts : List Value) : Value :=
  Value.ofKind LeanData.node [(LeanData.tag,Value.text category),
    (LeanData.children,Value.listOf parts)]

-- Convert the original *projection* Piece tree (actual parser categories)
-- to the one authoritative byte store, with V1's stable anchor IDs.
-- There must be a boundary at each Piece split; never guess alignment.
partial def anchoredPiece (original : Document) (anchors : Anchors)
    (start : Nat) : LeanData.Piece → Except String (Value × Nat)
  | .leaf category bs _ => do
    let stop := start+bs.length
    let pairs := (anchors.zip (anchors.drop 1)).filter
      (fun ((a,_),_) => start ≤ a && a < stop)
    let mut parts : Array Value := #[]
    let mut observed : List UInt8 := []
    let mut at_ := start
    for ((a,id),(b,_)) in pairs do
      unless a == at_ && b ≤ stop do throw "Projection leaf does not align with original source anchors"
      let raw ← chunkBytes original id
      unless raw.length == b-a do throw "Wrong original chunk length"
      observed := observed ++ raw
      parts := parts.push (leafValue category id raw)
      at_ := b
    unless at_ == stop && observed == bs do throw "Projection leaves changed original bytes"
    let value := if parts.size == 1 then parts[0]! else nodeValue category parts.toList
    return (value,stop)
  | .node category parts => do
    let mut out : Array Value := #[]
    let mut at_ := start
    for p in parts do
      let (v,stop) ← anchoredPiece original anchors at_ p
      out := out.push v
      at_ := stop
    return (nodeValue category out.toList,at_)

/-- Constrained native authoring of exact source-backed tokens. Preserve
the parent parser kind; other syntax remains the full generic graph. -/
inductive LiteralMode where
  | natural | scientific | identifier
  deriving DecidableEq, Inhabited

def LiteralMode.name : LiteralMode → String
  | .natural => "natural"
  | .scientific => "scientific"
  | .identifier => "identifier"

def LiteralMode.marker : LiteralMode → String
  | .natural => "sourceNatural"
  | .scientific => "sourceScientific"
  | .identifier => "sourceIdentifier"

def LiteralMode.ofKind (n : Name) : Option LiteralMode :=
  if n == Lean.numLitKind then some .natural
  else if n == Lean.scientificLitKind then some .scientific
  else none

def natural (s : String) : Bool :=
  !s.isEmpty && s.length ≤ 18 && s.toList.all Char.isDigit

/-- The original decimal-only helper remains the typed append CLI's
semantic bound. Existing compiler-backed num/scientific literal markers,
however, admit the pinned Lean lexer/decoder's genuine token forms. -/
def scientific (s : String) : Bool := (LeanNumeric.scientific? s).isSome

/-- A deliberately small lexical subset, not a Lean parser: exactly one
simple ASCII name component, optionally between Lean identifier escapes.
Quoted edits avoid accidental ordinary reserved-word spellings. No dots,
whitespace, delimiters, anonymous placeholder or macro scopes are admitted. -/
def simpleIdentifier (s : String) : Option (Bool × Name) := do
  let (quoted, chars) := match s.toList with
    | '«' :: rest =>
      if rest.getLast? == some '»' then (true, rest.dropLast) else (true, [])
    | chars => (false, chars)
  let first :: rest := chars | none
  guard (chars.length ≤ 128 && (first.isAlpha || first == '_') && chars != ['_'])
  guard (rest.all fun c => c.isAlpha || c.isDigit || c == '_' || c == '\'')
  return (quoted, .str .anonymous (String.ofList chars))

def LiteralMode.accepts (m : LiteralMode) (s : String) : Bool :=
  match m with
  | .natural => (LeanNumeric.natural? s).isSome
  | .scientific => Progred.LeanAuthoritative.scientific s
  | .identifier => (simpleIdentifier s).isSome

structure EditableLiteral where
  token : TokenEdit
  mode : LiteralMode

/-- Only mark original atomic spellings of the matching parser kind,
whose actual raw bytes form one exact source anchor chunk. If an imported
module has no supported literals, it is still readable and directly
compilable. Unsupported syntax remains faithfully represented and fixed. -/
def candidateLiteral (original : Document) (anchors : List CellId) (mode : LiteralMode)
    (child : Value) : Option (Value × EditableLiteral) := do
  let ("atom",[info,val]) ← (tagOf child).toOption | none
  let text ← (textOf val).toOption
  guard (mode.accepts text)
  let e ← (sourceInfoEdit info text text).toOption
  guard ((anchors.zip (anchors.drop 1)).any (fun (a,b) => a == e.start && b == e.stop))
  guard ((chunkBytes original e.start).toOption == some text.toUTF8.data.toList)
  return (tagged mode.marker [info],⟨e,mode⟩)

/-- Only well-understood ordinary declaration grammar. Do not descend
into quotation, custom notation/macro syntax, tactics or declaration
modifiers to infer identifier meaning. Unknown subtrees stay exact and
fixed; ordinary literal support there is unchanged. -/
def identifierContainer (k : Name) : Bool :=
  [`Lean.Parser.Command.declaration,`Lean.Parser.Command.definition,
   `Lean.Parser.Command.theorem,`Lean.Parser.Command.abbrev,
   `Lean.Parser.Command.opaque,`Lean.Parser.Command.declId,
   `Lean.Parser.Command.declSig,`Lean.Parser.Command.optDeclSig,
   `Lean.Parser.Command.declValSimple,`Lean.Parser.Term.typeSpec,
   `Lean.Parser.Term.app,`Lean.Parser.Term.paren,`Lean.Parser.Term.explicitBinder,
   `Lean.Parser.Term.implicitBinder,`Lean.Parser.Term.strictImplicitBinder,
   `Lean.Parser.Term.instBinder,`null].contains k

/-- Match the actual original raw source slice, semantic one-component
Name, and empty preresolution before replacing them with a source marker.
The marker retains the source info and raw slice identities, not a second
editable Name or original spelling. -/
def candidateIdentifier (original : Document) (anchors : List CellId) (v : Value) :
    Option (Value × EditableLiteral) := do
  let ("ident",[info,raw,name,pre]) ← (tagOf v).toOption | none
  guard ((listOf pre).toOption == some [])
  let e ← (sourceInfoEdit info "" "").toOption
  let ("slice",[a,b]) ← (tagOf raw).toOption | none
  guard ((cellOf a).toOption == some e.start && (cellOf b).toOption == some e.stop)
  guard ((anchors.zip (anchors.drop 1)).any (fun (a,b) => a == e.start && b == e.stop))
  let bytes ← (chunkBytes original e.start).toOption
  let text ← String.fromUTF8? ⟨bytes.toArray⟩
  let (_,n) ← simpleIdentifier text
  guard ((decodeName name).toOption == some n)
  return (tagged "sourceIdentifier" [info,raw],⟨{e with old := text,new := text},.identifier⟩)

partial def markLiterals (original : Document) (anchors : List CellId) (v : Value)
    (ordinary : Bool := true) : Except String (Value × List EditableLiteral) := do
  if ordinary then
    if let some (marked,edit) := candidateIdentifier original anchors v then
      return (marked,[edit])
  match ← tagOf v with
  | ("node",[info,k,args]) =>
    let children ← listOf args
    let kind ← decodeName k
    if let some mode := LiteralMode.ofKind kind then
      if let [child] := children then
        if let some (marked,edit) := candidateLiteral original anchors mode child then
          return (tagged "node" [info,k,Value.listOf [marked]],[edit])
    let rs ← children.mapM fun v => markLiterals original anchors v (ordinary && identifierContainer kind)
    return (tagged "node" [info,k,Value.listOf (rs.map (·.1))],rs.flatMap (·.2))
  | _ => return (v,[])

structure Spelling where
  id : CellId
  mode : LiteralMode
  text : String

/-- Earlier verified v2 graphs recorded one editable anchor as a cell.
The production writer uses an ordered list (including empty). -/
def editableAnchors (root : Value) : Except String (List CellId) := do
  let v ← fieldOf root editableKey
  match v with
  | .cell c => return [c]
  | _ => (← listOf v).mapM cellOf

partial def restoreLiterals (spellings : List Spelling) (anchors : List CellId)
    (v : Value) : Except String (Value × List CellId) := do
  match ← tagOf v with
  | ("sourceIdentifier",[info,raw]) =>
    let e ← sourceInfoEdit info "" ""
    let ("slice",[a,b]) ← tagOf raw | throw "Identifier needs its original raw slice"
    let some s := spellings.find? (·.id == e.start)
      | throw "Source-backed identifier has no authorized spelling"
    unless s.mode == .identifier && (← cellOf a) == e.start && (← cellOf b) == e.stop &&
        (anchors.zip (anchors.drop 1)).any (fun (a,b) => a == e.start && b == e.stop) do
      throw "Source-backed identifier no longer points to its single authorized source anchor"
    let some (_,name) := simpleIdentifier s.text
      | throw s!"Invalid identifier at source anchor {s.id.hex}"
    return (tagged "ident" [info,raw,encodeName name,Value.listOf []],[s.id])
  | (marker,[info]) =>
    if marker == "sourceScientific" || marker == "sourceNatural" then
      let e ← sourceInfoEdit info "" ""
      let some s := spellings.find? (·.id == e.start)
        | throw "Source-backed literal has no authorized spelling"
      unless marker == s.mode.marker &&
          (anchors.zip (anchors.drop 1)).any (fun (a,b) => a == e.start && b == e.stop) do
        throw "Source-backed literal no longer points to its single authorized source anchor"
      unless s.mode.accepts s.text do
        throw s!"Invalid {s.mode.name} literal at source anchor {s.id.hex}"
      return (tagged "atom" [info,Value.text s.text],[s.id])
    else return (v,[])
  | ("node",[info,k,args]) =>
    let rs ← (← listOf args).mapM (restoreLiterals spellings anchors)
    return (tagged "node" [info,k,Value.listOf (rs.map (·.1))],rs.flatMap (·.2))
  | _ => return (v,[])

structure BlockInput where
  id : CellId
  beginPos : Nat
  stx : Syntax
  ast : Value
  heading : String
  deriving Inhabited

def heading (source : String) (stx : Syntax) (fallback : String) : String :=
  if let some name := LeanImport.declarationHeading? source.toUTF8 stx then name
  else
    match stx.getRange? with
    | none => fallback
    | some r =>
      let bytes := source.toUTF8.extract r.start.byteIdx r.stop.byteIdx
      let first := (((String.fromUTF8? bytes).getD "").trimAscii.toString.splitOn "\n").headD ""
      let words := (first.splitOn " ").filter (!·.isEmpty)
      if first.isEmpty then fallback
      else if ["def","theorem","lemma","abbrev","structure","inductive","namespace","end"].contains (words.headD "") then
        " ".intercalate (words.take 2)
      else (first.take 70).toString

def sealAnchor (id : CellId) (raw : List UInt8) (edits : List EditableLiteral) : Value :=
  let mode := match edits.find? (fun e => e.token.start == id) with
    | some e =>
      -- Unquoted original spellings round-trip unchanged. Any changed
      -- spelling must use the explicit quoted-name grammar.
      if e.mode == .identifier then tagged "identifier" [natVal raw.length,natVal (byteSeal raw).toNat]
      else tagged e.mode.name
    | none => tagged "fixed" [natVal raw.length,natVal (byteSeal raw).toNat]
  Value.ofKind Kinds.valueWrapper [(Kinds.name, Value.text ("Source anchor " ++ id.hex)),
    (modeKey,mode)]

def mkSection (title : String) (body : Value) : Value :=
  Value.ofKind Kinds.section_ [(Kinds.name,Value.text title),
    (Kinds.sectionBody,Value.listOf [body])]

def blockValue (b : BlockInput) (source : Value) (last : Option Value) : Value :=
  -- AST metadata is nested under the actual source disclosure, not copied
  -- into the rendered code. Generic Plain/Raw exposes the metadata.
  -- Retain the real top parser category when a node is present; the
  -- theorem projection can then peel its genuine declaration wrappers.
  let (category,children) :=
    if source.kind? == some LeanData.node then
      match source.field? LeanData.tag, source.field? LeanData.children with
      | some category, some (.list parts) => (category,parts.toList.map (·.2))
      | _, _ => (Value.text "authoritative source",[source])
    else (Value.text "authoritative source",[source])
  let wrapped := Value.ofKind LeanData.node [
    (LeanData.tag,category),
    (LeanData.children,Value.listOf (children ++ last.toList)),
    (astKey,mkSection "Complete compiler syntax" b.ast),
    (astSealKey,natVal (valueSeal b.ast).toNat)]
  Value.ofKind LeanData.block [(Kinds.name,Value.text b.heading),
    (LeanData.syntaxTree,mkSection "Syntax tree / editable source" wrapped)]

def blockDefinitions : List (CellId × Value) := [
  (LeanData.block,Value.ofKind Kinds.def_ [
    (Kinds.name,Value.text "Lean declaration"),
    (Kinds.fields,Value.listOf [Value.cell Kinds.name,Value.cell LeanData.references,Value.cell LeanData.syntaxTree]),
    (Kinds.projection,.cell LeanData.sourceProjection)]),
  (LeanData.node,Builtin.kind "Syntax node" [LeanData.tag,LeanData.children]),
  (LeanData.leaf,Builtin.kind "Source leaf" [LeanData.tag,LeanData.spelling,anchorKey]),
  (LeanData.tag,Builtin.named "syntax kind"),(LeanData.children,Builtin.named "children"),
  (LeanData.spelling,Builtin.named "exact spelling"),(LeanData.syntaxTree,Builtin.named "syntax"),
  (LeanData.references,Builtin.named "uses"),(anchorKey,Builtin.named "stable source anchor"),
  (astKey,Builtin.named "compiler syntax"),(astSealKey,Builtin.named "compiler structure guard"),
  (modeKey,Builtin.named "source edit guard"),(editableKey,Builtin.named "editable token anchors")]

def blockPieceValue (v : Value) : Except String Value := do
  let sec ← fieldOf v LeanData.syntaxTree
  let [p] ← listOf (← fieldOf sec Kinds.sectionBody) | throw "Malformed source section"
  return p

def astSlot (record : Value) : Except String (TreePath × Value) := do
  let sourceSection ← fieldOf record LeanData.syntaxTree
  let .list body ← fieldOf sourceSection Kinds.sectionBody | throw "Malformed source section"
  let [(p,piece)] := body.toList | throw "Wrong source body"
  let ast ← fieldOf piece astKey
  let .list body ← fieldOf ast Kinds.sectionBody | throw "Malformed AST section"
  let [(q,v)] := body.toList | throw "Wrong AST body"
  return ([.key LeanData.syntaxTree,.key Kinds.sectionBody,.element p,
    .key astKey,.key Kinds.sectionBody,.element q],v)

private def sealAst (v ast : Value) : Except String Value := do
  let p ← blockPieceValue v
  let expectedSeal ← natOf (← fieldOf p astSealKey)
  unless expectedSeal == (valueSeal ast).toNat do throw "Unsupported direct edit to sealed compiler syntax (use supported token field)"
  return ast

def blockAst (v : Value) : Except String Value := do
  let (_,ast) ← astSlot v
  sealAst v ast


structure Chunk where
  anchor : CellId
  raw : List UInt8
  deriving Inhabited

partial def collectChunks (v : Value) : Except String (List Chunk) := do
  if v.kind? == some LeanData.leaf then
    return [⟨← cellOf (← fieldOf v anchorKey),← spellingBytes v⟩]
  else if v.kind? == some LeanData.node then
    let parts ← listOf (← fieldOf v LeanData.children)
    return (← parts.mapM collectChunks).flatten
  else throw "Unsupported value in source chunks"

def rootEntries (doc : Document) : Except String (List CellId) := do
  (← listOf (← fieldOf (← rootOf doc) Kinds.entries)).mapM cellOf

private def nodeParts (s : Syntax) (kind : Name) : Option (List Syntax) :=
  match s with
  | .node _ k xs => if k == kind then some xs.toList else none
  | _ => none

private def emptyNull (s : Syntax) : Bool :=
  s.isOfKind nullKind && s.getArgs.isEmpty

private def exactAtom (s : Syntax) (word : String) : Bool :=
  match s with
  | .atom (.original ..) text => text == word
  | _ => false

/-- A small ordinary-term grammar, not a new parser. The actual captured
parser nodes must be ordinary names, literals, parentheses or applications.
Unknown/custom syntax and quotation/tactic/binder islands are not inferred. -/
private partial def tailTerm : Syntax → Bool
  | .ident (.original ..) _ n pre => pre.isEmpty && !n.hasMacroScopes
  | .node _ k xs =>
    if k == Lean.numLitKind || k == Lean.scientificLitKind || k == Lean.strLitKind then
      match xs.toList with
      | [.atom (.original ..) _] => true
      | _ => false
    else if k == `Lean.Parser.Term.app then
      match xs.toList with
      | [head, args] =>
        if let some operands := nodeParts args nullKind then
          !operands.isEmpty && tailTerm head && operands.all tailTerm
        else false
      | _ => false
    else if k == `Lean.Parser.Term.paren then
      match xs.toList with
      | [left, body, right] => exactAtom left "(" && tailTerm body && exactAtom right ")"
      | _ => false
    else false
  | _ => false

/-- This milestone removes only a trailing ordinary value definition,
without modifiers, binders, explicit universes, deriving, where clauses,
termination arguments, custom commands or proof/tactic syntax. The
declaration and every permitted child are the real Lean parser kinds. -/
private def tailDefinition (s : Syntax) : Bool :=
  let valid : Option Unit := do
    let [mods,defn] ← nodeParts s `Lean.Parser.Command.declaration | none
    let flags ← nodeParts mods `Lean.Parser.Command.declModifiers
    guard (flags.length == 7 && flags.all emptyNull)
    let [keyword,declId,sig,body,deriving_] ← nodeParts defn `Lean.Parser.Command.definition | none
    guard (exactAtom keyword "def" && emptyNull deriving_)
    let [ident,universes] ← nodeParts declId `Lean.Parser.Command.declId | none
    guard (emptyNull universes)
    let .ident (.original ..) raw name pre := ident | none
    guard (pre.isEmpty && (simpleIdentifier raw.toString).any (fun (_,n) => n == name))
    let [binders,type] ← nodeParts sig `Lean.Parser.Command.optDeclSig | none
    guard (emptyNull binders)
    let optionalType ← nodeParts type nullKind
    match optionalType with
    | [] => pure ()
    | [spec] =>
      let [colon,t] ← nodeParts spec `Lean.Parser.Term.typeSpec | none
      guard (exactAtom colon ":" && tailTerm t)
    | _ => none
    let [assign,value,termination,where_] ← nodeParts body `Lean.Parser.Command.declValSimple | none
    guard (exactAtom assign ":=" && tailTerm value && emptyNull where_)
    let suffix ← nodeParts termination `Lean.Parser.Termination.suffix
    guard (suffix.length == 2 && suffix.all emptyNull)
  valid.isSome

private def whitespaceInfo : SourceInfo → Bool
  | .none => true
  | .original leading _ trailing _ =>
    leading.toString.toList.all Char.isWhitespace && trailing.toString.toList.all Char.isWhitespace
  | .synthetic .. => false

/-- Check actual original parser trivia too, independently of the mutable
presentation tags. A comment anywhere in the owned syntax is not whitespace. -/
private partial def tailTrivia : Syntax → Bool
  | .missing => false
  | .node info _ xs => whitespaceInfo info && xs.all tailTrivia
  | .atom info _ | .ident info _ _ _ => whitespaceInfo info

/-- The one currently supported structural operation: remove the last
ordinary value declaration, immediately before the end-of-input command.
Every retained command was elaborated before it. No scope, import, custom
command, or subsequent dependent declaration can be removed this way. -/
def tailDeclaration (m : DecodedModule) : Option Nat := do
  guard (m.commands.size ≥ 2)
  let i := m.commands.size - 2
  let candidate ← m.commands[i]?
  let eoi ← m.commands[i+1]?
  guard (eoi.stx.isOfKind ``Parser.Command.eoi &&
    eoi.beginPos.byteIdx == m.decoded.source.utf8ByteSize)
  guard (tailDefinition candidate.stx && tailTrivia candidate.stx)
  let range ← candidate.stx.getRange?
  guard (range.start == candidate.beginPos &&
    range.stop.byteIdx ≤ m.decoded.source.utf8ByteSize &&
    range.start.byteIdx < range.stop.byteIdx)
  let trailing ← String.fromUTF8? (m.decoded.source.toUTF8.extract range.stop.byteIdx m.decoded.source.utf8ByteSize)
  guard (trailing.toList.all Char.isWhitespace)
  return i

def whitespaceTrivia (piece : Value) : Bool :=
  (LeanData.Piece.decode piece).any fun p =>
    p.runs.all fun (category,text) => category != "trivia" || text.toList.all Char.isWhitespace

/-- The same sealed ownership value is used by initial capture and by a
checked typed command insertion. It records identities, never source bytes. -/
def tailRemovalPermit (id : CellId) (entries : List Value) (owned : List CellId) : Value :=
  let permit := tagged "tailDeclarationDeletion" [.cell id,Value.listOf entries,Value.listOf (owned.map .cell)]
  tagged "tailDeclarationDeletionGuard" [permit,natVal (valueSeal permit).toNat]

/-- The source-order disclosure optionally records exactly one allowed
notebook occurrence removal, its old command order and owned anchors.
Nothing new is required of the generic graph editor. Legacy documents
have only the first body item and retain their former fixed-order guard. -/
structure SourcePlan where
  anchors : List CellId
  activeEntries : List CellId
  originalEntries : List CellId
  removed : Option (CellId × List CellId) := none

def sourcePlan (doc : Document) : Except String SourcePlan := do
  let root ← rootOf doc
  let header ← cellOf (← fieldOf root headerKey)
  let entries ← rootEntries doc
  let h :: _ := entries | throw "Missing header block"
  unless h == header && entries.eraseDups == entries do throw "Header/command identity mismatch"
  let orderSec ← fieldOf root chunksKey
  let order :: rest := (← listOf (← fieldOf orderSec Kinds.sectionBody))
    | throw "Missing source anchor order"
  let anchors ← (← listOf order).mapM cellOf
  unless !anchors.isEmpty && anchors.eraseDups == anchors do throw "Duplicate/missing anchor order"
  match rest with
  | [] => return ⟨anchors,entries,entries,none⟩
  | [guarded] =>
    let ("tailDeclarationDeletionGuard",[permit,checksum]) ← tagOf guarded
      | throw "Malformed trailing declaration removal guard"
    unless (← natOf checksum) == (valueSeal permit).toNat do throw "Trailing declaration removal guard changed"
    let ("tailDeclarationDeletion",[cell,original,owned]) ← tagOf permit
      | throw "Malformed trailing declaration removal ownership"
    let id ← cellOf cell
    let originalEntries ← (← listOf original).mapM cellOf
    let ownedAnchors ← (← listOf owned).mapM cellOf
    let some last := originalEntries.getLast? | throw "Missing original end-of-input"
    unless originalEntries.length ≥ 3 && originalEntries.head? == some header &&
        originalEntries.eraseDups == originalEntries && originalEntries.dropLast.getLast? == some id do
      throw "Removal guard no longer identifies a single original trailing declaration"
    let some final := anchors.getLast? | throw "Missing final anchor"
    let suffix := ownedAnchors ++ [final]
    unless !ownedAnchors.isEmpty && ownedAnchors.eraseDups == ownedAnchors &&
        anchors.length ≥ suffix.length && anchors.drop (anchors.length-suffix.length) == suffix do
      throw "Removal guard no longer owns the original contiguous trailing source"
    let piece ← blockPieceValue (← defnOf doc id)
    let actual ← collectChunks piece
    unless actual.map (·.anchor) == ownedAnchors && whitespaceTrivia piece do
      throw "Trailing declaration ownership or trivia changed"
    if entries == originalEntries then return ⟨anchors,entries,originalEntries,none⟩
    else if entries == originalEntries.dropLast.dropLast ++ [last] then
      return ⟨anchors,entries,originalEntries,some (id,ownedAnchors)⟩
    else throw "Unsupported structural edit: only removing the allowed original trailing declaration is supported"
  | _ => throw "Malformed source anchor/removal order"

/-- V2 keeps the same sealed metadata occurrence in each command, but
large compiler syntax is held in an ordinary cell. Follow that cell exactly
once; never follow arbitrary original source references or graph cycles.
Small commands inserted into a v2 document may retain inline Syntax.
The same existing structural guard authenticates edits in either form. -/
def storedBlockAst (doc : Document) (sourceIds : Std.HashSet CellId)
    (record : Value) : Except String Value := do
  let (_,v) ← astSlot record
  let value ← match v with
    | .cell c =>
      unless !sourceIds.contains c do throw "Compiler AST slot points into source identities"
      defnOf doc c
    | _ => pure v
  sealAst record value

def activeEditableAnchors (doc : Document) : Except String (List CellId) := do
  let root ← rootOf doc
  let ids ← editableAnchors root
  let orderSec ← fieldOf root chunksKey
  let orderItems ← listOf (← fieldOf orderSec Kinds.sectionBody)
  -- The ordinary unchanged legacy case need not scan every source anchor
  -- just to enumerate actual editable occurrence paths.
  if orderItems.length == 1 then return ids
  else
    let plan ← sourcePlan doc
    match plan.removed with
    | none => return ids
    | some (_,owned) => return ids.filter (!owned.contains ·)

-- Import/convert is a one-time v1 compatibility migration. Compiler build
-- of the resulting document uses decodeEditor, not original source parse.
def toEditor (original : Document) (refs : List (Nat × Nat) := [])
    (sourceLabel : Option String := none) : Except String Document := do
  let m ← decodeDocument original
  let root ← rootOf original
  let headerId ← cellOf (← fieldOf root headerKey)
  let headerAst ← defnOf original headerId
  let mut blocks : Array BlockInput := #[⟨headerId,0,m.header,headerAst,"Module imports"⟩]
  let ids ← commandCells original
  let anchors := m.decoded.anchors
  let originalIds := anchors.map (·.2)
  let mut edits : List EditableLiteral := []
  for (cmd,id) in m.commands.toList.zip ids do
    let ("command",[beginPos,stx]) ← tagOf (← defnOf original id) | throw "Malformed v1 command"
    let (stx,es) ← markLiterals original originalIds stx (cmd.stx.isOfKind ``Parser.Command.declaration)
    edits := edits ++ es
    blocks := blocks.push ⟨id,cmd.beginPos.byteIdx,cmd.stx,tagged "command" [beginPos,stx],
      heading m.decoded.source cmd.stx "End of input"⟩
  let editableIds := edits.map (fun e => e.token.start)
  unless editableIds.eraseDups == editableIds do throw "One source chunk backed multiple editable tokens"
  let finalId ← match originalIds.getLast? with
    | some id => pure id
    | none => throw "No source anchors"
  let mut cells := original.cells
  for (_,id) in anchors do
    cells := cells.insert id (sealAnchor id (← chunkBytes original id) edits)
  let bytes := m.decoded.source.toUTF8
  -- The reading links are real compiler info-tree positions mapped into
  -- the stable command cells. This is import metadata, not compiler
  -- authority or a promise that edited identifiers still resolve there.
  let reverseBlocks := blocks.toList.reverse
  let owner := fun (p : Nat) =>
    if p ≥ bytes.size then none
    else (reverseBlocks.find? (fun b => b.beginPos ≤ p)).map (·.id)
  let mut uses : Std.ExtTreeMap CellId (List CellId) := {}
  for (from_,to_) in refs do
    if let (some a,some b) := (owner from_,owner to_) then
      if a != b then
        let old := (uses[a]?).getD []
        if !old.contains b then uses := uses.insert a (old ++ [b])
  let mut observed : List CellId := []
  for i in [:blocks.size] do
    let b := blocks[i]!
    let isFinal := i+1 == blocks.size
    let stop := if isFinal then bytes.size else blocks[i+1]!.beginPos
    let piece := LeanImport.syntaxPiece bytes b.beginPos stop b.stx
    let (source,finish) ← anchoredPiece original anchors b.beginPos piece
    unless finish == stop do throw "Incorrect projected command range"
    let record := blockValue b source (if isFinal then some (leafValue "trivia" finalId []) else none)
    let record ← match uses[b.id]? with
      | some rs => match record.setStep (.key LeanData.references) (Value.listOf (rs.map .cell)) with
        | some linked => pure linked
        | none => throw "Cannot attach compiler reference metadata"
      | none => pure record
    let chunks ← collectChunks (← blockPieceValue record)
    observed := observed ++ chunks.map (·.anchor)
    cells := cells.insert b.id record
  unless observed == originalIds do throw "Editor source chunks reordered or omitted an anchor"
  for (id,value) in blockDefinitions do cells := cells.insert id value
  let entries := blocks.toList.map (fun b => .cell b.id)
  let mut orderBody := [Value.listOf (originalIds.map .cell)]
  if let some i := tailDeclaration m then
    let id := ids[i]!
    if let some record := cells[id]? then
      let piece ← blockPieceValue record
      let owned ← collectChunks piece
      if whitespaceTrivia piece && !owned.isEmpty then
        orderBody := orderBody ++ [tailRemovalPermit id entries (owned.map (·.anchor))]
  let orderSection := Value.ofKind Kinds.section_ [
    (Kinds.name,Value.text "Compiler source-anchor order"),(Kinds.sectionBody,Value.listOf orderBody)]
  if sourceLabel.isSome then
    cells := cells.insert LeanData.sourceFile (Builtin.named "Lean source file")
  let newRoot := Value.ofKind Kinds.notebook ([
    (versionKey,Value.text "Lean4.34/EditorSyntax1"),(fileKey,Value.text m.file),
    (moduleKey,encodeName m.moduleName),(headerKey,.cell headerId),
    (editableKey,Value.listOf (editableIds.map .cell)),(chunksKey,orderSection),
    (Kinds.entries,Value.listOf entries)] ++
      sourceLabel.toList.map (fun label => (LeanData.sourceFile,Value.text label)))
  return {root := some newRoot,cells}

def checkChunk (doc : Document) (editable : List CellId) (chunk : Chunk) : Except String (Option Spelling) := do
  let mode ← fieldOf (← defnOf doc chunk.anchor) modeKey
  match ← tagOf mode with
  | (name,[]) =>
    let m ← match name with
      | "scientific" => pure LiteralMode.scientific
      | "natural" => pure LiteralMode.natural
      | _ => throw "Malformed source edit guard"
    unless editable.contains chunk.anchor do throw "Unexpected editable anchor"
    let some s := String.fromUTF8? ⟨chunk.raw.toArray⟩ | throw "Non-UTF8 numeric token"
    unless m.accepts s do
      throw s!"Invalid {m.name} literal at source anchor {chunk.anchor.hex}"
    return some ⟨chunk.anchor,m,s⟩
  | ("identifier",[len,expectedSeal]) =>
    unless editable.contains chunk.anchor do throw "Unexpected editable identifier anchor"
    let some text := String.fromUTF8? ⟨chunk.raw.toArray⟩
      | throw s!"Invalid identifier at source anchor {chunk.anchor.hex}"
    let some (quoted,_) := simpleIdentifier text
      | throw s!"Invalid identifier at source anchor {chunk.anchor.hex}"
    unless quoted || ((← natOf len) == chunk.raw.length &&
        (← natOf expectedSeal) == (byteSeal chunk.raw).toNat) do
      throw s!"Edited identifier must use explicit «name» at source anchor {chunk.anchor.hex}"
    return some ⟨chunk.anchor,.identifier,text⟩
  | ("fixed",[len,expectedSeal]) =>
    unless !editable.contains chunk.anchor && (← natOf len) == chunk.raw.length &&
        (← natOf expectedSeal) == (byteSeal chunk.raw).toNat do
      throw s!"Unsupported edit at fixed source anchor {chunk.anchor.hex}"
    return none
  | _ => throw "Malformed source edit guard"

-- A transient reconstruction of the verified v1 compiler representation,
-- using only the actual source leaf spellings and stored complete AST.
-- No original file, no parser, no persistent duplicate bytes.
def toCompiler (editor : Document) : Except String Document := do
  let root ← rootOf editor
  unless LeanData.isAuthoritative editor do
    throw "Unsupported editor compiler schema"
  let header ← cellOf (← fieldOf root headerKey)
  let editable ← editableAnchors root
  unless editable.eraseDups == editable do throw "Duplicate editable anchor identity"
  let plan ← sourcePlan editor
  let _ :: commands := plan.originalEntries | throw "Missing original header block"
  let anchors := plan.anchors
  -- Validate even the now-unlisted definition against the original source
  -- order and all ordinary spelling/AST guards before considering removal.
  let mut chunks : List Chunk := []
  for id in plan.originalEntries do
    chunks := chunks ++ (← collectChunks (← blockPieceValue (← defnOf editor id)))
  unless chunks.map (·.anchor) == anchors do throw "Source anchors were reordered or omitted"
  let mut cells := editor.cells
  let mut spellings : Array Spelling := #[]
  for ch in chunks do
    if let some s ← checkChunk editor editable ch then
      spellings := spellings.push s
    cells := cells.insert ch.anchor (.blob ch.raw)
  let found := spellings.toList.map (·.id)
  unless found.length == editable.length && editable.all found.contains do
    throw "Missing authoritative token spelling"
  let version2 := LeanData.compilerGraphVersion? editor == some "Lean4.34/EditorSyntax2"
  let sourceIds := (plan.anchors ++ plan.originalEntries).foldl (fun (s : Std.HashSet CellId) c => s.insert c) {}
  let decodeAst := if version2 then storedBlockAst editor sourceIds else blockAst
  let originalHeader ← decodeAst (← defnOf editor header)
  cells := cells.insert header originalHeader
  let mut marked : List CellId := []
  for id in commands do
    let ast ← decodeAst (← defnOf editor id)
    let ("command",[pos,stx]) ← tagOf ast | throw "Malformed compiler command"
    let (stx,seen) ← restoreLiterals spellings.toList anchors stx
    marked := marked ++ seen
    cells := cells.insert id (tagged "command" [pos,stx])
  unless marked.eraseDups == marked && marked.length == editable.length && editable.all marked.contains do
    throw "Source-backed syntax atoms and spelling anchors differ"
  let file ← fieldOf root fileKey
  let moduleName ← fieldOf root moduleKey
  let make := fun (ids : List CellId) (cs : Std.ExtTreeMap CellId Value) =>
    {root := some (Value.ofKind Kinds.notebook [
      (versionKey,Value.text "Lean4.34/Syntax1"),(fileKey,file),
      (moduleKey,moduleName),(headerKey,.cell header),
      (chunksKey,Value.listOf (anchors.map .cell)),(Kinds.entries,Value.listOf (ids.map .cell))]),
      cells := cs : Document}
  let original := make commands cells
  match plan.removed with
  | none => return original
  | some (id,owned) =>
    -- Recheck the actual restored compiler Syntax, not a guessed keyword
    -- or the editable label. Collapse only the removed source range.
    let m ← decodeDocument original
    let some i := tailDeclaration m | throw "Removed command is not an eligible trailing value declaration"
    unless commands[i]? == some id do throw "Wrong trailing declaration removal"
    let some retired := m.commands[i]? | throw "Missing trailing declaration"
    let cut := retired.beginPos.byteIdx
    -- The prior command may refer to the first removed anchor as the end
    -- of its trailing trivia. The normalized, transient source retains
    -- all anchor identities at the collapsed boundary (empty chunks);
    -- the active command list no longer contains the removed definition.
    for anchor in owned do cells := cells.insert anchor (.blob [])
    let changed := make plan.activeEntries.tail cells
    let n ← decodeDocument changed
    unless n.decoded.source.toUTF8.data == (m.decoded.source.toUTF8.extract 0 cut).data do
      throw "Trailing declaration removal changed source outside its owned suffix"
    return changed

/-- Keep the transient authorized token-anchor guards alongside the actual
direct compiler module. The normalized V1 graph has no second token store. -/
def decodeEditorWithCompiler (doc : Document) : Except String (Document × DecodedModule) := do
  let normalized ← toCompiler doc
  let m ← decodeDocument normalized
  let mut names : Std.ExtTreeMap CellId Unit := {}
  let mut numerals : Std.ExtTreeMap CellId Unit := {}
  for id in ← editableAnchors (← rootOf doc) do
    let (mode,_) ← tagOf (← fieldOf (← defnOf doc id) modeKey)
    -- toCompiler already validated the plan. Its transient empty chunks
    -- are the removed suffix; every real identifier spelling is nonempty.
    if (normalized.definition? id).any (fun v => match v with
        | .blob bs => !bs.isEmpty | _ => false) then
      if mode == "identifier" then names := names.insert id ()
      else if mode == "natural" || mode == "scientific" then numerals := numerals.insert id ()
  return (normalized,{m with
    authoredIdentifiers := m.decoded.anchors.filter (fun (_,id) => names.contains id)
    authoredNumerals := m.decoded.anchors.filter (fun (_,id) => numerals.contains id)})

def decodeEditor (doc : Document) : Except String DecodedModule := do
  return (← decodeEditorWithCompiler doc).2

-- Path of the actual spelling field in the general GID graph, below
-- a declaration's source tree. No special input handler or shadow buffer.
partial def findSpelling (anchor : CellId) (path : Path) (v : Value) : Option Path := do
  if v.kind? == some LeanData.leaf then
    if v.field? anchorKey == some (.cell anchor) then some (path ++ [.key LeanData.spelling]) else none
  else
    let .list parts ← v.field? LeanData.children | none
    parts.toList.findSome? fun (p,v) => findSpelling anchor (path ++ [.key LeanData.children,.element p]) v

def spellingPathFor (doc : Document) (editable : CellId) : Except String (Path × Path) := do
  let root ← rootOf doc
  let some (.list entries) := root.field? Kinds.entries | throw "Missing notebook entries"
  for (p,v) in entries.toList do
    let id ← cellOf v
    let record ← defnOf doc id
    let some sec := record.field? LeanData.syntaxTree | continue
    let some (.list body) := sec.field? Kinds.sectionBody | continue
    let [(pos,piece)] := body.toList | continue
    let cmd : Path := [.key Kinds.entries,.element p,.follow]
    let piecePath := cmd ++ [.key LeanData.syntaxTree,.key Kinds.sectionBody,.element pos]
    if let some path := findSpelling editable piecePath piece then return (cmd,path)
  throw "Missing actual editable source leaf"

/-- The actual editable occurrence paths, keyed by durable anchors. -/
def editablePaths (doc : Document) : Except String (List (CellId × Path × Path)) := do
  let ids ← activeEditableAnchors doc
  ids.mapM fun id => do
    let (command,spelling) ← spellingPathFor doc id
    return (id,command,spelling)

end Progred.LeanAuthoritative
