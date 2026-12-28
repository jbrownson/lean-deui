import Lean.Elab.Frontend
import Lean.Elab.Import
import Lean.Server.References
import Progred.LeanData
import Progred.Builtin
import Progred.GidText

/-! Read real Lean parser syntax into independent declaration cells, with
all exact token and trivia spelling. A parser-only import uses the module's
imported syntax; explicitly trusted elaboration additionally handles
syntax introduced by earlier commands. Any unrecoverable region is kept
verbatim. No source code is copied into its rendered view. -/

namespace Progred.LeanImport

open Lean Progred LeanData

private def slice (source : ByteArray) (start stop : Nat) : List UInt8 :=
  (source.extract start stop).data.toList

private def posRange (stx : Syntax) : Option (Nat × Nat) :=
  stx.getRange?.map fun p => (p.start.byteIdx, p.stop.byteIdx)

private def category : Syntax → String
  | .ident .. => "identifier"
  | .atom .. => "token"
  | .node _ k _ => k.toString
  | .missing => "missing"

/-- Partition each parser node's spelling by its nonoverlapping direct
children. Bytes between children are trivia, never discarded. Parser
wrappers with a single equally ranged child remain visible in Raw GID.
Overlapping or recovered ranges are checked against the original slice. -/
partial def syntaxPiece (source : ByteArray) (start stop : Nat) (stx : Syntax) : Piece := Id.run do
  let original := slice source start stop
  match stx with
  | .node _ kind args =>
    if args.isEmpty then return .leaf kind.toString original
    let mut cursor := start
    let mut parts := #[]
    for child in args do
      if let some (a,b) := posRange child then
        if a ≥ cursor && b ≥ a && b ≤ stop && a < b then
          if cursor < a then parts := parts.push (.leaf "trivia" (slice source cursor a))
          parts := parts.push (syntaxPiece source a b child)
          cursor := b
    if cursor < stop then parts := parts.push (.leaf "trivia" (slice source cursor stop))
    return checked original (.node kind.toString parts.toList)
  | _ => return .leaf (category stx) original

/-- Parser-only mode never elaborates the source's commands. For files
with new local syntax, trusted mode uses Lean's actual frontend instead. -/
private def parseRest (ictx : Parser.InputContext) (env : Environment)
    (state : Parser.ModuleParserState) (messages : MessageLog) :
    Array Syntax × MessageLog := Id.run do
  let mut ps := state
  let mut msgs := messages
  let mut out := #[]
  repeat
    let (cmd,next,log) := Parser.parseCommand ictx {env, options := {}} ps msgs
    if Parser.isTerminalCommand cmd then return (out,log)
    out := out.push cmd
    if next.pos == ps.pos then return (out,log)
    ps := next
    msgs := log
  return (out,msgs)

structure SourceBlock where
  heading : String
  piece : Piece
  start : Nat
  stop : Nat

structure ImportResult where
  blocks : List SourceBlock
  /-- Resolved same-module usage byte position → definition byte position,
  obtained from Lean's elaboration info trees (not spelling matches). -/
  refs : List (Nat × Nat) := []
  diagnostics : List String
  recoveredRegions : Nat
  hasErrors : Bool

/-- A declaration heading comes from the actual command's direct parser
declaration identifier, not from its first source line. In particular,
doc comments and attributes may precede the keyword, and an anonymous
or unfamiliar command falls back rather than guessing a name. -/
def declarationHeading? (source : ByteArray) (stx : Syntax) : Option String := do
  guard (stx.isOfKind ``Parser.Command.declaration)
  let declaration ← stx.getArgs.find? (fun child =>
    child.getArgs.any (·.isOfKind ``Parser.Command.declId))
  let keywords := ["def","theorem","lemma","abbrev","structure","inductive","class","instance","axiom","opaque"]
  let keyword ← declaration.getArgs.findSome? fun
    | .atom _ token => if keywords.contains token then some token else none
    | _ => none
  let declarationId ← declaration.getArgs.find? (·.isOfKind ``Parser.Command.declId)
  let identifier ← declarationId.getArgs.find? fun
    | .ident .. => true
    | _ => false
  let (a,b) ← posRange identifier
  guard (a < b && b ≤ source.size)
  let name ← String.fromUTF8? ⟨(slice source a b).toArray⟩
  guard (!name.isEmpty)
  return keyword ++ " " ++ name

private def summary (source : ByteArray) (a b : Nat) (stx : Syntax) : String :=
  let text := (String.fromUTF8? ⟨(slice source a b).toArray⟩).getD (category stx)
  let first := (text.trimAscii.toString.splitOn "\n").head?.getD (category stx)
  let words := (first.splitOn " ").filter (!·.isEmpty)
  let declarations := ["def","theorem","lemma","abbrev","structure","inductive","class","instance","axiom","opaque","namespace","section"]
  if stx.isOfKind ``Parser.Module.header then "Module imports"
  else if let some heading := declarationHeading? source stx then heading
  else if first.startsWith "/-!" then "Module documentation"
  else if first.startsWith "/--" then "Documentation"
  else if let some i := words.findIdx? (declarations.contains ·) then
    let word := words[i]?.getD ""
    let name := words[i+1]?.getD ""
    if name.isEmpty then word else word ++ " " ++ name
  else if first.isEmpty then category stx else first.take 72 |>.toString

/-- Build the exact reading representation from *actual* parsed Syntax.
The caller may provide an incomplete prefix; undecoded remainder is retained
as source, never re-elaborated. A parser or import failure therefore cannot
lose bytes or fabricate a checked compiler graph. -/
def fromSyntax (source : ByteArray) (header : Syntax) (commands : Array Syntax)
    (refs : List (Nat × Nat)) (diagnostics : List String) (hasErrors : Bool) : ImportResult := Id.run do
  let mut cursor := 0
  let mut blocks := #[]
  let mut recovered := 0
  for stx in #[header] ++ commands do
    if let some (a,b) := posRange stx then
      if a ≥ cursor && b ≥ a && b ≤ source.size && a < b then
        let gap := if cursor < a then [.leaf "trivia" (slice source cursor a)] else []
        let piece := checked (slice source cursor b)
          (.node (category stx) (gap ++ [syntaxPiece source a b stx]))
        if let .leaf "unparsed" _ _ := piece then recovered := recovered+1
        blocks := blocks.push ⟨summary source a b stx, piece, cursor, b⟩
        cursor := b
  if cursor < source.size then
    if hasErrors then
      blocks := blocks.push ⟨"Unparsed remainder", .leaf "unparsed" (slice source cursor source.size), cursor, source.size⟩
      recovered := recovered+1
    else
      blocks := blocks.push ⟨"Trailing source", .leaf "trivia" (slice source cursor source.size), cursor, source.size⟩
  -- Validate the exported source boundary separately from the local check.
  if blocks.toList.flatMap (fun p => p.piece.bytes) != source.data.toList then
    blocks := #[⟨"Unparsed source", .leaf "unparsed" source.data.toList,0,source.size⟩]
    recovered := recovered+1
  return ⟨blocks.toList,refs,diagnostics,recovered,hasErrors⟩

/-- Produce exact declaration blocks from the actual Lean parser, using
the file's real imported environment. Full elaboration is opt-in because
trusted Lean source can run IO with `#eval` or custom elaborators. -/
unsafe def importSource (path : System.FilePath) (source : ByteArray) (elaborate : Bool) :
    IO ImportResult := do
  let some text := String.fromUTF8? source | throw (IO.userError "Source is not valid UTF-8")
  let ictx := Parser.mkInputContext text path.toString
  let (header,state,msgs) ← Parser.parseHeader ictx
  let (env,msgs) ← Elab.processHeader header {} msgs ictx
  let (commands, messages, refs) ← if elaborate then do
    let result ← Elab.IO.processCommands ictx state (Elab.Command.mkState env msgs {})
    let moduleRefs := Server.findModuleRefs ictx.fileMap result.commandState.infoState.trees.toArray false
    let mut refs := #[]
    for (_, info) in moduleRefs.toList do
      if let some definition := info.definition then
        if let some dest := definition.stx.getPos? then
          for use in info.usages do
            if let some source := use.stx.getPos? then
              refs := refs.push (source.byteIdx,dest.byteIdx)
    pure (result.commands, result.commandState.messages, refs.toList)
    else
      let (cmds,logs) := parseRest ictx env state msgs
      pure (cmds,logs,[])
  let diagnostics ← messages.toList.mapM (·.toString)
  return fromSyntax source header.raw commands refs diagnostics messages.hasErrors

/-- Each declaration is a durable random-identity cell. Its path position
and identifier are independent of its heading or Lean spelling. -/
def asDocument (sourceFileName : String) (result : ImportResult) : IO Document := do
  let mut cells : Std.ExtTreeMap CellId Value := {}
  let blockDef := Value.ofKind Kinds.def_ [
    (Kinds.name, Value.text "Lean declaration"),
    (Kinds.fields, Value.listOf [Value.cell Kinds.name,Value.cell LeanData.references,Value.cell LeanData.syntaxTree]),
    (Kinds.projection, .cell LeanData.sourceProjection)]
  for (id,v) in [(LeanData.block,blockDef),
    (LeanData.node,Builtin.kind "Syntax node" [LeanData.tag,LeanData.children]),
    (LeanData.leaf,Builtin.kind "Source leaf" [LeanData.tag,LeanData.spelling]),
    (LeanData.tag,Builtin.named "syntax kind"),
    (LeanData.children,Builtin.named "children"),
    (LeanData.spelling,Builtin.named "exact spelling"),
    (LeanData.syntaxTree,Builtin.named "syntax"),
    (LeanData.references,Builtin.named "uses"),
    (LeanData.sourceFile,Builtin.named "Lean source file")] do
    cells := cells.insert id v
  let ids ← result.blocks.mapM fun _ => CellId.new
  let declarations := result.blocks.zip ids
  let mut entries := #[]
  let targetFor := fun pos =>
    (declarations.find? fun (block,_) => block.start ≤ pos && pos < block.stop).map (·.2)
  for (one,id) in declarations do
    let uses := (result.refs.filterMap fun (source,dest) =>
      if one.start ≤ source && source < one.stop then
        (targetFor dest).filter (· != id) else none).eraseDups
    cells := cells.insert id (blockValue one.heading one.piece uses)
    entries := entries.push (Value.cell id)
  return {root := some (Value.ofKind Kinds.notebook [(Kinds.entries,Value.listOf entries.toList),
    (LeanData.sourceFile,Value.text sourceFileName)]), cells}

end Progred.LeanImport
