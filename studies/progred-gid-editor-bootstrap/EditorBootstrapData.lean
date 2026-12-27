import Spike.BootstrapCompiler
import Progred.LeanImport

/-! Bounded editable module encoding. Existing LeanData.block source projection
renders the true source chunk leaves. Complete compiler Syntax is preserved
inside the same command cell, with a source-backed scientific literal marker.
There is no stored second source string or independently editable atom value.
Original v1 byte-cell definitions move to leaf spellings, not copies. -/

open Lean Progred
open GidBootstrap
namespace EditorBootstrap

def anchorKey := cell! "e169ed7868f4472284df0253a4c81a06"
def astKey := cell! "e169ed7868f4472284df0253a4c81a07"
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

-- The one supported structural editing operation is a scientific literal.
-- Remove its independent decoded atom val. The actual source anchor
-- spelling supplies the atom when decoding this schema, after validation.
partial def markScientific (v : Value) : Except String (Value × List TokenEdit) := do
  match ← tagOf v with
  | ("atom",[info,val]) =>
    if (← textOf val) == "1e-12" then
      return (tagged "sourceScientific" [info],[← sourceInfoEdit info "1e-12" "1e-12"])
    else return (v,[])
  | ("node",[info,k,args]) =>
    let rs ← (← listOf args).mapM markScientific
    return (tagged "node" [info,k,Value.listOf (rs.map (·.1))],rs.flatMap (·.2))
  | _ => return (v,[])

def scientific (s : String) : Bool :=
  match s.splitOn "e-" with
  | [a,b] =>
    !a.isEmpty && !b.isEmpty && a.length ≤ 9 && b.length ≤ 3 &&
      a.toList.all Char.isDigit && b.toList.all Char.isDigit &&
      (b.toNat?).any (· ≤ 300)
  | _ => false

partial def restoreScientific (id : CellId) (raw : String) (anchors : List CellId)
    (v : Value) : Except String (Value × Nat) := do
  match ← tagOf v with
  | ("sourceScientific",[info]) =>
    let e ← sourceInfoEdit info raw raw
    unless e.start == id && (anchors.zip (anchors.drop 1)).any
        (fun (a,b) => a == e.start && b == e.stop) do
      throw "Source-backed literal no longer points to its single authorized source anchor"
    unless scientific raw do
      throw s!"Invalid scientific literal at source anchor {id.hex}: expected digits e- digits"
    return (tagged "atom" [info,Value.text raw],1)
  | ("node",[info,k,args]) =>
    let rs ← (← listOf args).mapM (restoreScientific id raw anchors)
    return (tagged "node" [info,k,Value.listOf (rs.map (·.1))],
      rs.foldl (fun n r => n+r.2) 0)
  | _ => return (v,0)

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

def sealAnchor (id : CellId) (raw : List UInt8) (editable : CellId) : Value :=
  Value.ofKind Kinds.valueWrapper [(Kinds.name, Value.text ("Source anchor " ++ id.hex)),
    (modeKey, if id == editable then tagged "scientific" else
      tagged "fixed" [natVal raw.length,natVal (byteSeal raw).toNat])]

def mkSection (title : String) (body : Value) : Value :=
  Value.ofKind Kinds.section_ [(Kinds.name,Value.text title),
    (Kinds.sectionBody,Value.listOf [body])]

def blockValue (b : BlockInput) (source : Value) (last : Option Value) : Value :=
  -- AST metadata is nested under the actual source disclosure, not copied
  -- into the rendered code. Generic Plain/Raw exposes the metadata.
  let wrapped := Value.ofKind LeanData.node [
    (LeanData.tag,Value.text "authoritative source"),
    (LeanData.children,Value.listOf ([source] ++ last.toList)),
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
  (modeKey,Builtin.named "source edit guard"),(editableKey,Builtin.named "editable scientific anchor")]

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
  let mut edits : List TokenEdit := []
  for (cmd,id) in m.commands.toList.zip ids do
    let ("command",[beginPos,stx]) ← tagOf (← defnOf original id) | throw "Malformed v1 command"
    let (stx,es) ← markScientific stx
    edits := edits ++ es
    blocks := blocks.push ⟨id,cmd.beginPos.byteIdx,cmd.stx,tagged "command" [beginPos,stx],
      heading m.decoded.source cmd.stx "End of input"⟩
  let [edit] := edits | throw "Expected one original scientific token"
  let anchors := m.decoded.anchors
  let originalIds := anchors.map (·.2)
  unless (originalIds.zip (originalIds.drop 1)).any (fun (a,b) => a == edit.start && b == edit.stop)
      && (← chunkBytes original edit.start) == "1e-12".toUTF8.data.toList do
    throw "Actual scientific atom did not occupy one exact source chunk"
  let finalId ← match originalIds.getLast? with
    | some id => pure id
    | none => throw "No source anchors"
  let mut cells := original.cells
  for (_,id) in anchors do
    cells := cells.insert id (sealAnchor id (← chunkBytes original id) edit.start)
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
    (editableKey,.cell edit.start),(chunksKey,mkSection "Compiler source-anchor order" (Value.listOf (originalIds.map .cell))),
    (Kinds.entries,Value.listOf (blocks.toList.map (fun b => .cell b.id)))]
  return {root := some newRoot,cells}

def checkChunk (doc : Document) (editable : CellId) (chunk : Chunk) : Except String Unit := do
  let mode ← fieldOf (← defnOf doc chunk.anchor) modeKey
  match ← tagOf mode with
  | ("scientific",[]) =>
    unless chunk.anchor == editable do throw "Unexpected second editable anchor"
    let some s := String.fromUTF8? ⟨chunk.raw.toArray⟩ | throw "Non-UTF8 scientific token"
    unless scientific s do
      throw s!"Invalid scientific literal at source anchor {chunk.anchor.hex}: expected digits e- digits"
  | ("fixed",[len,expectedSeal]) =>
    unless chunk.anchor != editable && (← natOf len) == chunk.raw.length &&
        (← natOf expectedSeal) == (byteSeal chunk.raw).toNat do
      throw s!"Unsupported edit at fixed source anchor {chunk.anchor.hex}"
  | _ => throw "Malformed source edit guard"

-- A transient reconstruction of the verified v1 compiler representation,
-- using only the actual source leaf spellings and stored complete AST.
-- No original file, no parser, no persistent duplicate bytes.
def toCompiler (editor : Document) : Except String Document := do
  let root ← rootOf editor
  unless (← textOf (← fieldOf root versionKey)) == "Lean4.34/EditorSyntax1" do
    throw "Unsupported editor compiler schema"
  let header ← cellOf (← fieldOf root headerKey)
  let editable ← cellOf (← fieldOf root editableKey)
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
  let mut raw : Option String := none
  for ch in chunks do
    checkChunk editor editable ch
    cells := cells.insert ch.anchor (.blob ch.raw)
    if ch.anchor == editable then
      raw := String.fromUTF8? ⟨ch.raw.toArray⟩
  let some actualSpelling := raw | throw "Missing authoritative scientific spelling"
  let originalHeader ← blockAst (← defnOf editor header)
  cells := cells.insert header originalHeader
  let mut marked := 0
  for id in commands do
    let ast ← blockAst (← defnOf editor id)
    let ("command",[pos,stx]) ← tagOf ast | throw "Malformed compiler command"
    let (stx,n) ← restoreScientific editable actualSpelling anchors stx
    marked := marked+n
    cells := cells.insert id (tagged "command" [pos,stx])
  unless marked == 1 do throw "Expected one source-backed scientific syntax atom"
  return {root := some (Value.ofKind Kinds.notebook [
    (versionKey,Value.text "Lean4.34/Syntax1"),(fileKey,← fieldOf root fileKey),
    (moduleKey,← fieldOf root moduleKey),(headerKey,.cell header),
    (chunksKey,Value.listOf (anchors.map .cell)),(Kinds.entries,Value.listOf (commands.map .cell))]),cells}

def decodeEditor (doc : Document) : Except String DecodedModule := do
  decodeDocument (← toCompiler doc)

-- Path of the actual spelling field in the general GID graph, below
-- a declaration's source tree. No special input handler or shadow buffer.
partial def findSpelling (anchor : CellId) (path : Path) (v : Value) : Option Path := do
  if v.kind? == some LeanData.leaf then
    if v.field? anchorKey == some (.cell anchor) then some (path ++ [.key LeanData.spelling]) else none
  else
    let .list parts ← v.field? LeanData.children | none
    parts.toList.findSome? fun (p,v) => findSpelling anchor (path ++ [.key LeanData.children,.element p]) v

def spellingPath (doc : Document) : Except String (Path × Path) := do
  let root ← rootOf doc
  let editable ← cellOf (← fieldOf root editableKey)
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
  throw "Missing actual editable scientific leaf"

end EditorBootstrap
