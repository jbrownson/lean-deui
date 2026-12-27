import Progred.LeanCompile
import Progred.LeanImport

/-! Bounded editable module encoding. Existing LeanData.block source projection
renders the true source chunk leaves. Complete compiler Syntax is preserved
inside the same command cell, with source-backed numeric and identifier markers.
There is no stored second source string or independently editable atom value.
Original v1 byte-cell definitions move to leaf spellings, not copies. -/

open Lean Progred
open Progred.LeanSyntax Progred.LeanCompile
namespace Progred.LeanAuthoritative

def anchorKey := cell! "e169ed7868f4472284df0253a4c81a06"
def astKey := LeanData.compilerSyntaxField
def astSealKey := cell! "e169ed7868f4472284df0253a4c81a08"
def modeKey := cell! "e169ed7868f4472284df0253a4c81a09"
def editableKey := cell! "e169ed7868f4472284df0253a4c81a0a"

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
  | .leaf category bs => do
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

def scientific (s : String) : Bool :=
  match s.splitOn "e-" with
  | [a,b] =>
    !a.isEmpty && !b.isEmpty && a.length ≤ 9 && b.length ≤ 3 &&
      a.toList.all Char.isDigit && b.toList.all Char.isDigit &&
      (b.toNat?).any (· ≤ 300)
  | _ => false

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
  | .natural => Progred.LeanAuthoritative.natural s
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

def blockAst (v : Value) : Except String Value := do
  let p ← blockPieceValue v
  let sec ← fieldOf p astKey
  let [ast] ← listOf (← fieldOf sec Kinds.sectionBody) | throw "Malformed compiler syntax section"
  let expectedSeal ← natOf (← fieldOf p astSealKey)
  unless expectedSeal == (valueSeal ast).toNat do throw "Unsupported direct edit to sealed compiler syntax (use supported token field)"
  return ast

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

-- Import/convert is a one-time v1 compatibility migration. Compiler build
-- of the resulting document uses decodeEditor, not original source parse.
def toEditor (original : Document) : Except String Document := do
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
  let mut observed : List CellId := []
  for i in [:blocks.size] do
    let b := blocks[i]!
    let isFinal := i+1 == blocks.size
    let stop := if isFinal then bytes.size else blocks[i+1]!.beginPos
    let piece := LeanImport.syntaxPiece bytes b.beginPos stop b.stx
    let (source,finish) ← anchoredPiece original anchors b.beginPos piece
    unless finish == stop do throw "Incorrect projected command range"
    let record := blockValue b source (if isFinal then some (leafValue "trivia" finalId []) else none)
    let chunks ← collectChunks (← blockPieceValue record)
    observed := observed ++ chunks.map (·.anchor)
    cells := cells.insert b.id record
  unless observed == originalIds do throw "Editor source chunks reordered or omitted an anchor"
  for (id,value) in blockDefinitions do cells := cells.insert id value
  let newRoot := Value.ofKind Kinds.notebook [
    (versionKey,Value.text "Lean4.34/EditorSyntax1"),(fileKey,Value.text m.file),
    (moduleKey,encodeName m.moduleName),(headerKey,.cell headerId),
    (editableKey,Value.listOf (editableIds.map .cell)),(chunksKey,mkSection "Compiler source-anchor order" (Value.listOf (originalIds.map .cell))),
    (Kinds.entries,Value.listOf (blocks.toList.map (fun b => .cell b.id)))]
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
  unless (← textOf (← fieldOf root versionKey)) == "Lean4.34/EditorSyntax1" do
    throw "Unsupported editor compiler schema"
  let header ← cellOf (← fieldOf root headerKey)
  let editable ← editableAnchors root
  unless editable.eraseDups == editable do throw "Duplicate editable anchor identity"
  let entries ← rootEntries editor
  let h :: commands := entries | throw "Missing header block"
  unless h == header && entries.eraseDups == entries do throw "Header/command identity mismatch"
  let orderSec ← fieldOf root chunksKey
  let [order] ← listOf (← fieldOf orderSec Kinds.sectionBody) | throw "Missing source anchor order"
  let anchors ← (← listOf order).mapM cellOf
  unless anchors.eraseDups == anchors do throw "Duplicate anchor order"
  let mut chunks : List Chunk := []
  for id in entries do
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
  let originalHeader ← blockAst (← defnOf editor header)
  cells := cells.insert header originalHeader
  let mut marked : List CellId := []
  for id in commands do
    let ast ← blockAst (← defnOf editor id)
    let ("command",[pos,stx]) ← tagOf ast | throw "Malformed compiler command"
    let (stx,seen) ← restoreLiterals spellings.toList anchors stx
    marked := marked ++ seen
    cells := cells.insert id (tagged "command" [pos,stx])
  unless marked.eraseDups == marked && marked.length == editable.length && editable.all marked.contains do
    throw "Source-backed syntax atoms and spelling anchors differ"
  return {root := some (Value.ofKind Kinds.notebook [
    (versionKey,Value.text "Lean4.34/Syntax1"),(fileKey,← fieldOf root fileKey),
    (moduleKey,← fieldOf root moduleKey),(headerKey,.cell header),
    (chunksKey,Value.listOf (anchors.map .cell)),(Kinds.entries,Value.listOf (commands.map .cell))]),cells}

/-- Keep the transient identifier-anchor guard alongside the actual
direct compiler module. The normalized V1 graph has no second token store. -/
def decodeEditorWithCompiler (doc : Document) : Except String (Document × DecodedModule) := do
  let normalized ← toCompiler doc
  let m ← decodeDocument normalized
  let mut names : Std.ExtTreeMap CellId Unit := {}
  for id in ← editableAnchors (← rootOf doc) do
    let (mode,_) ← tagOf (← fieldOf (← defnOf doc id) modeKey)
    if mode == "identifier" then names := names.insert id ()
  return (normalized,{m with authoredIdentifiers := m.decoded.anchors.filter (fun (_,id) => names.contains id)})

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
  let ids ← editableAnchors (← rootOf doc)
  ids.mapM fun id => do
    let (command,spelling) ← spellingPathFor doc id
    return (id,command,spelling)

end Progred.LeanAuthoritative
