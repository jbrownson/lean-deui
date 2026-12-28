import Progred.LeanImport
import Progred.LeanAuthoritative
import Progred.LeanInsertionSpec

/-! Bounded native typed insertion. A new ordinary Nat declaration is
constructed directly as Lean Syntax and exact token-owned source chunks.
This is not a parser, textual input splice, or generic editor input handler.
The existing authoritative decoder remains the compile authority. -/

open Lean Progred
open Progred.LeanSyntax Progred.LeanCompile Progred.LeanAuthoritative Lean.Elab
namespace Progred.LeanInsertion

structure TailInsertion where
  document : Document
  command : CellId
  position : Progred.Position
  freshAnchors : List CellId
  previousEnd : CellId

private def simpleName (text : String) : Except String Name := do
  let some (false,n) := simpleIdentifier text
    | throw "Expected a simple ASCII semantic name (without identifier quotes)"
  return n

private def quoted (s : String) : String := "«" ++ s ++ "»"

private structure Token where
  spelling : String
  name : Option Name := none
  after : String := " "

private def tokens (spec : TailNatDeclaration) : Except String (List Token) := do
  let n ← simpleName spec.name
  let prefix_ : List Token := [
    ⟨"def",none," "⟩,⟨quoted spec.name,some n," "⟩,⟨":",none," "⟩,
    ⟨"Nat",some `Nat," "⟩,⟨":=",none," "⟩]
  let body ← match spec.body with
  | .numeral v =>
    let text := toString v
    if natural text then pure [⟨text,none,"\n"⟩] else throw "Number exceeds the supported natural literal bound"
  | .successor ref => (simpleName ref).map fun target =>
      [⟨"Nat.succ",some `Nat.succ," "⟩,⟨quoted ref,some target,"\n"⟩]
  return prefix_ ++ body

/-- Every ordinary parser token has its exact UTF-8 source substring and
original SourceInfo, from the same typed token that writes the bytes. -/
private def materialize (source : String) (start : Nat) (ts : List Token) : Array Syntax := Id.run do
  let mut at_ := start
  let mut out := #[]
  for t in ts do
    let p : String.Pos.Raw := ⟨at_⟩
    let q : String.Pos.Raw := ⟨at_ + t.spelling.utf8ByteSize⟩
    let r : String.Pos.Raw := ⟨q.byteIdx + t.after.utf8ByteSize⟩
    let raw : Substring.Raw := ⟨source,p,q⟩
    let info := SourceInfo.original ⟨source,p,p⟩ p ⟨source,q,r⟩ q
    let stx := match t.name with
      | none => Syntax.atom info t.spelling
      | some name => Syntax.ident info raw name []
    out := out.push stx
    at_ := r.byteIdx
  return out

private def node (kind : Name) (xs : Array Syntax) : Syntax := .node .none kind xs
private def empty : Syntax := node nullKind #[]

/-- Canonical ordinary declaration shape, matching the actual Lean 4.34
parser kinds. No parser/quotation elaboration or macro hygiene guess is
used. The fresh declaration's explicit Nat type is part of the template. -/
private def definitionSyntax (spec : TailNatDeclaration) (source : String)
    (start : Nat) (ts : List Token) : Except String Syntax := do
  let defTk :: nameTk :: colonTk :: typeTk :: assignTk :: body := (materialize source start ts).toList
    | throw "Incomplete typed definition token sequence"
  let term ← match spec.body, body with
    | .numeral _, [num] => pure (node Lean.numLitKind #[num])
    | .successor _, [succ,ref] => pure (node `Lean.Parser.Term.app #[succ,node nullKind #[ref]])
    | _,_ => throw "Wrong typed definition body token sequence"
  let modifiers := node `Lean.Parser.Command.declModifiers (Array.replicate 7 empty)
  let declId := node `Lean.Parser.Command.declId #[nameTk,empty]
  let typeSpec := node `Lean.Parser.Term.typeSpec #[colonTk,typeTk]
  let sig := node `Lean.Parser.Command.optDeclSig #[empty,node nullKind #[typeSpec]]
  let termination := node `Lean.Parser.Termination.suffix #[empty,empty]
  let value := node `Lean.Parser.Command.declValSimple #[assignTk,term,termination,empty]
  return node `Lean.Parser.Command.declaration
    #[modifiers,node `Lean.Parser.Command.definition #[defTk,declId,sig,value,empty]]

private def endSyntax (source : String) : Syntax :=
  let pos : String.Pos.Raw := ⟨source.utf8ByteSize⟩
  let e : Substring.Raw := ⟨source,pos,pos⟩
  node ``Parser.Command.eoi #[.atom (.original e pos e pos) ""]

/-- This first insertion is deliberately for simple modules: implicit Init
only, at least one preceding ordinary plain definition/theorem, no scope,
notation, macro, attribute, initializer or custom command. Unknown source
contexts are not inferred. -/
private def plainDecl (stx : Syntax) : Bool :=
  if stx.isOfKind `Lean.Parser.Command.declaration then
    match stx.getArgs.toList with
    | [mods,body] =>
      mods.isOfKind `Lean.Parser.Command.declModifiers &&
      mods.getArgs.size == 7 &&
      mods.getArgs.all (fun i => i.isOfKind nullKind && i.getArgs.isEmpty) &&
      (body.isOfKind `Lean.Parser.Command.definition || body.isOfKind `Lean.Parser.Command.theorem)
    | _ => false
  else false

private def declarationName (stx : Syntax) : Option Name := do
  guard (plainDecl stx)
  let body ← stx.getArgs[1]?
  let declId ← body.getArgs[1]?
  guard (declId.isOfKind `Lean.Parser.Command.declId)
  let .ident (.original ..) _ name pre ← declId.getArgs[0]? | none
  guard pre.isEmpty
  return name

private def insertionContext (m : DecodedModule) : IO Unit := do
  check (!m.decoded.source.toList.contains '\r') "Insertion pilot requires LF source line endings"
  let header : HeaderSyntax := ⟨m.header⟩
  match header with
  | `(Parser.Module.header| $[module%$modTk]? $[prelude%$preTk]? $imports*) =>
    check (modTk.isNone && preTk.isNone && imports.isEmpty)
      "Insertion pilot requires the default Init header (no explicit imports, module or prelude)"
  | _ => throw (IO.userError "Malformed ordinary module header")
  let prior := m.commands.toList.dropLast
  check (!prior.isEmpty && prior.all (fun c => plainDecl c.stx))
    "Insertion pilot requires preceding plain ordinary declarations, without scope/notation/custom commands or modifiers"
  let some last := prior.getLast? | throw (IO.userError "No preceding ordinary declaration")
  let some range := last.stx.getRange? | throw (IO.userError "Missing original trailing source range")
  let some eoi := m.commands.back? | throw (IO.userError "Missing end-of-input command")
  check (eoi.stx.isOfKind ``Parser.Command.eoi &&
    eoi.beginPos.byteIdx == m.decoded.source.utf8ByteSize && m.decoded.source.endsWith "\n" &&
    range.stop.byteIdx ≤ m.decoded.source.utf8ByteSize)
    "Insertion requires an ordinary EOF after a newline"
  let some trivia := String.fromUTF8? (m.decoded.source.toUTF8.extract range.stop.byteIdx m.decoded.source.utf8ByteSize)
    | throw (IO.userError "Invalid trailing source bytes")
  check (trivia.toList.all Char.isWhitespace) "Insertion refuses trailing comment or ambiguous trivia"

private def requireClean (c : Compilation) (label : String) : IO Unit := do
  if c.messages.hasErrors || c.messages.toList.any (fun m => m.severity matches .warning) then
    for m in c.messages.toList do IO.eprintln (← m.toString)
    throw (IO.userError s!"{label}: insertion requires a clean checked module (no errors or warnings)")

private def setValue (v : Value) (path : TreePath) (new : Value) : Except String Value :=
  match v.set path new with
  | some result => .ok result
  | none => .error "Missing actual graph container for insertion"

private def appendList (v : Value) (extra : List Value) : Except String Value := do
  let .list initial := v | throw "Expected ordered GID anchor/token list"
  let mut items := initial
  let mut previous := items.toList.getLast?.map Prod.fst
  for new in extra do
    let pos := Progred.Position.between previous none
    unless (items.get? pos).isNone do throw "Could not allocate list position"
    items := items.set pos trivial new
    previous := some pos
  return .list items

/-- Add a single command entry before EOF, retaining every old list
position. Extend the existing folded metadata in place; only the new
tail gets the ordinary removal permit. -/
private def extendRoot (root : Value) (id eoi oldEnd : CellId)
    (fresh edited : List CellId) : Except String (Value × Progred.Position) := do
  let .list entries ← fieldOf root Kinds.entries | throw "Missing actual notebook entries"
  let some (lastPos,last) := entries.toList.getLast? | throw "Missing end entry"
  unless last == .cell eoi do throw "Wrong terminal entry identity"
  let pos := Progred.Position.between (entries.toList.dropLast.getLast?.map Prod.fst) (some lastPos)
  unless (entries.get? pos).isNone do throw "Fresh entry position collision"
  let entries := entries.set pos trivial (.cell id)
  let entryValues := entries.toList.map Prod.snd
  let newEntries : Value := .list entries
  let orderSec ← fieldOf root chunksKey
  let .list body ← fieldOf orderSec Kinds.sectionBody | throw "Missing source order disclosure"
  let pairs := body.toList
  let some (orderPos,order) := pairs.head? | throw "Missing anchor order"
  unless pairs.length == 1 || pairs.length == 2 do throw "Malformed source order"
  let updatedOrder ← appendList order (fresh.map .cell)
  let permit := tailRemovalPermit id entryValues (oldEnd :: fresh.dropLast)
  let permitPos := (pairs[1]?.map Prod.fst).getD (Progred.Position.between (some orderPos) none)
  let body := (body.set orderPos trivial updatedOrder).set permitPos trivial permit
  let newSec ← setValue orderSec [.key Kinds.sectionBody] (.list body)
  let editable ← appendList (← fieldOf root editableKey) (edited.map .cell)
  let root ← setValue root [.key Kinds.entries] newEntries
  let root ← setValue root [.key chunksKey] newSec
  return (← setValue root [.key editableKey] editable,pos)

/-- Explicit trusted operation on an existing authoritative GID.
Fresh source tokens, anchors and command cell are one graph transaction.
Existing declarations and list positions are untouched. The previous EOF
anchor stays at its old position as an empty boundary chunk, so surviving
SourceInfo remains exact; EOF's existing command identity moves to the
new end anchor. The direct compiler checks both before and after. -/
unsafe def appendNatDeclaration (doc : Document) (spec : TailNatDeclaration) : IO TailInsertion := do
  let name ← getOK (simpleName spec.name)
  let ts ← getOK (tokens spec)
  let plan ← getOK (sourcePlan doc)
  check plan.removed.isNone "Insertion is not yet supported after a retained removal tombstone"
  let m ← getOK (decodeEditor doc)
  insertionContext m
  let original ← compileDecoded m
  requireClean original "Original authoritative GID"
  check (original.env.find? name).isNone s!"Declaration name already exists: {name}"
  if let .successor ref := spec.body then
    let target ← getOK (simpleName ref)
    check (m.commands.toList.dropLast.any (fun c => declarationName c.stx == some target))
      "Successor reference must be a preceding simple declaration in this module"
    let some declaration := original.env.find? target
      | throw (IO.userError s!"Missing preceding reference: {target}")
    check (declaration.type == mkConst ``Nat) "Successor reference must have actual Nat type"

  let start := m.decoded.source.utf8ByteSize
  let text := String.intercalate "" (ts.map fun t => t.spelling ++ t.after)
  let source := m.decoded.source ++ text
  let finish := source.utf8ByteSize
  let stx ← getOK (definitionSyntax spec source start ts)
  let eof := endSyntax source
  let offsets := (start :: finish :: (syntaxPoints source stx ++ syntaxPoints source eof)).eraseDups
    |>.mergeSort (fun a b => decide (a ≤ b))
  check (offsets.head? == some start && offsets.getLast? == some finish &&
    offsets.all (fun p => start ≤ p && p ≤ finish)) "Inserted syntax escapes its new source suffix"
  let fresh ← offsets.mapM fun _ => CellId.new
  let id ← CellId.new
  let ids := id :: fresh
  check (ids.eraseDups == ids && ids.all (fun c =>
    !doc.cells.contains c && !(Builtin.library.any (fun (k,_) => k == c)))) "Fresh command/anchor identity collision"
  let anchors : Anchors := offsets.zip fresh
  let some oldEnd := plan.anchors.getLast? | throw (IO.userError "Missing previous EOF anchor")
  let some last := fresh.getLast? | throw (IO.userError "Missing new EOF anchor")
  let some eoi := plan.activeEntries.getLast? | throw (IO.userError "Missing end entry")
  let oldEoi ← getOK (defnOf doc eoi)
  let oldChunks ← getOK (collectChunks (← getOK (blockPieceValue oldEoi)))
  check (oldChunks.map (·.anchor) == [oldEnd] && oldChunks.all (fun ch => ch.raw.isEmpty))
    "Insertion requires the original empty EOF source leaf"

  let sourceBytes := source.toUTF8
  let mut rawCells : Std.ExtTreeMap CellId Value := {}
  for ((a,c),(b,_)) in anchors.zip (anchors.drop 1) do
    let bytes := sourceBytes.extract a b
    rawCells := rawCells.insert c (.blob bytes.data.toList)
  rawCells := rawCells.insert last (.blob [])
  let raw : Document := {cells := rawCells}
  let (ast,edits) ← getOK (markLiterals raw fresh (← getOK (encodeSyntax source anchors stx)) true)
  let edited := edits.map (fun e => e.token.start)
  check (edited.eraseDups == edited && !edited.isEmpty) "Fresh editable source markers differ"
  let mut cells := doc.cells
  for c in fresh do
    cells := cells.insert c (sealAnchor c (← getOK (chunkBytes raw c)) edits)

  let (piece,stop) ← getOK (anchoredPiece raw anchors start (LeanImport.syntaxPiece sourceBytes start finish stx))
  check (stop == finish) "Inserted source projection range differs"
  let category ← getOK (textOf (← getOK (fieldOf piece LeanData.tag)))
  let children ← getOK (listOf (← getOK (fieldOf piece LeanData.children)))
  let piece := nodeValue category (leafValue "trivia" oldEnd [] :: children)
  let beginAnchor ← getOK (encodePos anchors ⟨start⟩)
  let block : BlockInput := ⟨id,start,stx,tagged "command" [beginAnchor,ast],"def " ++ quoted spec.name⟩
  let record := blockValue block piece none
  let owned ← getOK (collectChunks (← getOK (blockPieceValue record)))
  check (owned.map (·.anchor) == oldEnd :: fresh.dropLast) "Wrong inserted command source ownership"
  cells := cells.insert id record

  let endAst ← getOK (encodeSyntax source anchors eof)
  let endAnchor ← getOK (encodePos anchors ⟨finish⟩)
  let endBlock : BlockInput := ⟨eoi,finish,eof,tagged "command" [endAnchor,endAst],"End of input"⟩
  let replacement := blockValue endBlock (nodeValue (toString `Lean.Parser.Command.eoi) []) (some (leafValue "trivia" last []))
  let newEoi ← getOK (setValue oldEoi [.key LeanData.syntaxTree] (← getOK (fieldOf replacement LeanData.syntaxTree)))
  cells := cells.insert eoi newEoi

  let (root,pos) ← getOK (extendRoot (← getOK (rootOf doc)) id eoi oldEnd fresh edited)
  let result : Document := {root := some root,cells}
  let changed ← getOK (decodeEditor result)
  check (changed.decoded.source == source && changed.commands.size == m.commands.size+1 &&
    changed.decoded.anchors.map (·.2) == plan.anchors ++ fresh &&
    tailDeclaration changed == some (changed.commands.size-2))
    "Inserted authoritative Syntax or source order differs"
  let checked ← compileDecoded changed
  requireClean checked "Inserted authoritative GID"
  let some newDeclaration := checked.env.find? name | throw (IO.userError "Inserted declaration not found")
  check (newDeclaration.type == mkConst ``Nat) "Inserted declaration did not elaborate at Nat"
  return ⟨result,id,pos,fresh,oldEnd⟩

end Progred.LeanInsertion
