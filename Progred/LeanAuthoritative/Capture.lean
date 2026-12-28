import Progred.LeanAuthoritative
import Progred.LeanImport
import Progred.Builtin

/-! Capture and source projection are authoring concerns, not required for
decoding already-stored compiler Syntax. Keep the canonical decoder and
all its validation in LeanAuthoritative; the stage0/1 build tools do not
need the source-import parser or projection authoring code. -/

open Lean Progred
open Progred.LeanSyntax Progred.LeanCompile
namespace Progred.LeanSyntax

unsafe def makeDocument (file : String) (moduleName : Name) (source : String)
    (header : Syntax) (commands : Array Captured) : IO Document := do
  let offsets := (0 :: source.utf8ByteSize :: (syntaxPoints source header ++
    commands.toList.flatMap (fun c => c.beginPos.byteIdx :: syntaxPoints source c.stx))).eraseDups
  let offsets := offsets.mergeSort (fun a b => decide (a ≤ b))
  check (offsets.all (fun p => p ≤ source.utf8ByteSize)) "Syntax location outside input"
  let ids ← offsets.mapM fun _ => CellId.new
  let anchors : Anchors := offsets.zip ids
  let index := AnchorIndex.of anchors
  let mut cells : Std.ExtTreeMap CellId Value := {}
  let ps := anchors.toArray
  for i in [:ps.size] do
    let (start,id) := ps[i]!
    let stop := if i+1 < ps.size then ps[i+1]!.1 else source.utf8ByteSize
    cells := cells.insert id (.blob (source.toUTF8.extract start stop).data.toList)
  let headerId ← CellId.new
  cells := cells.insert headerId (← getOK (encodeSyntaxWith source index.encodePos header))
  let mut commandIds : Array Value := #[]
  for c in commands do
    let id ← CellId.new
    let value ← getOK do
      return tagged "command" [← index.encodePos c.beginPos,← encodeSyntaxWith source index.encodePos c.stx]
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

end Progred.LeanSyntax

namespace Progred.LeanCompile

def writeGid (file : System.FilePath) (doc : Document) : IO Unit :=
  IO.FS.writeFile file (GidText.write doc Builtin.library)

end Progred.LeanCompile

namespace Progred.LeanAuthoritative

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
  let mut remaining ← PieceCursor.initial m.decoded.source anchors
  let mut observed : List CellId := []
  for i in [:blocks.size] do
    let b := blocks[i]!
    let isFinal := i+1 == blocks.size
    let stop := if isFinal then bytes.size else blocks[i+1]!.beginPos
    let piece := LeanImport.syntaxPiece bytes b.beginPos stop b.stx
    let (source,finish,next) ← PieceCursor.piece original remaining b.beginPos piece
    remaining := next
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
  unless remaining.isEmpty do throw "Unconsumed capture anchor pairs"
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

end Progred.LeanAuthoritative
