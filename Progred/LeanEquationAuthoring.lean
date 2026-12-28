import Progred.LeanAuthoritative
import Progred.LeanEquationEdit

/-! The trusted part of an equation move. The graph owns the actual move;
    the pinned Lean parser re-reads just the edited command in the original
    preceding direct command environment. One compiler pass elaborates all
    commands; unchanged command Syntax remains stored, not re-imported. -/
open Lean Progred
open Progred.LeanSyntax Progred.LeanCompile Progred.LeanAuthoritative
namespace Progred.LeanEquationAuthoring

private def setAt (v : Value) (path : TreePath) (value : Value) : Except String Value :=
  match v.set path value with
  | some result => .ok result
  | none => .error "Could not retain the actual graph occurrence"

private def orderAt (root : Value) (path : TreePath) (ids : List CellId) : Except String Value := do
  let some (.list old) := root.at? path | throw "Missing existing source order list"
  unless old.size == ids.length do throw "Source anchor count changed"
  let entries := old.toList.zip ids
  let changed := entries.foldl (fun xs ((p,_),c) => xs.set p trivial (.cell c)) old
  setAt root path (.list changed)

private def editorOrderPath (root : Value) : Except String TreePath := do
  let sec ← fieldOf root chunksKey
  let .list body ← fieldOf sec Kinds.sectionBody | throw "Missing source order metadata"
  let some (pos,_) := body.toList.head? | throw "Missing source order slot"
  return [.key chunksKey,.key Kinds.sectionBody,.element pos]

private def nodeChild? (s : Syntax) (kinds : List Name) : Option (Nat × Syntax) := do
  let xs := s.getArgs.toList.zipIdx.filter (fun (x,_) => kinds.contains x.getKind)
  let [(x,i)] := xs | none
  return (i,x)

/-- Traverse the same real top-level parser wrappers as the graph's
    readable equation projection. Return the actual null list's indices. -/
private def altsPath? (s : Syntax) : Option (List Nat × Array Syntax) := do
  let (i,body) ← nodeChild? s [`Lean.Parser.Command.definition,`Lean.Parser.Command.theorem,
    `Lean.Parser.Command.abbrev,`Lean.Parser.Command.opaque]
  let (j,body) ← nodeChild? body [`Lean.Parser.Command.declValEqns]
  let (k,body) ← nodeChild? body [`Lean.Parser.Term.matchAltsWhereDecls]
  let (l,body) ← nodeChild? body [`Lean.Parser.Term.matchAlts]
  let (q,body) ← nodeChild? body [nullKind]
  let a := body.getArgs
  guard (a.size ≥ 2 && a.all (·.isOfKind `Lean.Parser.Term.matchAlt))
  return ([i,j,k,l,q],a)

private def swapArray (xs : Array α) (i : Nat) : Option (Array α) := do
  let a ← xs[i]?
  let b ← xs[i+1]?
  return (xs.set! i b).set! (i+1) a

private def syntaxWithChildren (s : Syntax) (xs : Array Syntax) : Option Syntax :=
  match s with | .node info k _ => some (.node info k xs) | _ => none

private def swapSyntax (s : Syntax) (indexes : List Nat) (i : Nat) : Option Syntax := do
  match indexes with
  | [] => syntaxWithChildren s (← swapArray s.getArgs i)
  | a :: rest =>
    let child ← s.getArgs[a]?
    let changed ← swapSyntax child rest i
    syntaxWithChildren s (s.getArgs.set! a changed)

/-- Compare actual parser constructors, exact token spellings, semantic
    identifier names and preresolution, not their intentionally moved source
    positions. Only the checked permutation of the complete old command is
    accepted; fresh parsing may not introduce an unrelated syntax change. -/
private partial def sameShape : Syntax → Syntax → Bool
  | .missing,.missing => true
  | .node _ k a,.node _ l b => k == l && a.isEqv b sameShape
  | .atom _ a,.atom _ b => a == b
  | .ident _ ra a pa,.ident _ rb b pb => ra.toString == rb.toString && a == b && pa == pb
  | _,_ => false

private def graphAlts (record : Value) (choice : LeanEquationEdit.Choice) : Except String (List Value) := do
  let some (.list xs) := record.at? choice.listPath | throw "Source equation list is missing"
  return xs.toList.filterMap fun (_,v) =>
    if (v.field? LeanData.tag).bind Value.text? == some "Lean.Parser.Term.matchAlt" then some v else none

/-- Match every actual graph alternative against the same canonical parser
    range and its ordered source anchors. No names, row labels or source
    searching choose a command or alternative. -/
private def checkClauseRanges (record : Value) (choice : LeanEquationEdit.Choice)
    (stx : Syntax) (dec : Decoding) : Except String Unit := do
  let some (_,alts) := altsPath? stx | throw "Selected compiler command has no ordinary equation list"
  let values ← graphAlts record choice
  unless values.length == alts.size do throw "Graph and compiler equation counts differ"
  let starts := dec.anchors.foldl (fun (s : Std.HashMap CellId Nat) (p,c) => s.insert c p) {}
  for (v,a) in values.zip alts.toList do
    let chunks ← collectChunks v
    let some range := a.getRange? (canonicalOnly := true) | throw "Equation lacks canonical source range"
    let mut pos := range.start.byteIdx
    for ch in chunks do
      unless starts[ch.anchor]? == some pos &&
        (dec.source.toUTF8.extract pos (pos+ch.raw.length)).data.toList == ch.raw do
        throw "Equation source anchors differ from actual compiler range"
      pos := pos + ch.raw.length
    unless !chunks.isEmpty && pos == range.stop.byteIdx do throw "Equation range is not exactly its graph-owned bytes"

private def activeChunks (doc : Document) (ids : List CellId) : Except String (List Chunk) := do
  return (← ids.mapM (fun id => do collectChunks (← blockPieceValue (← defnOf doc id)))).flatten

private def decodeMoved (raw : Document) (old : DecodedModule) (index : Nat) : Except String DecodedModule := do
  let d ← decodeSource raw
  let root ← rootOf raw
  let header ← decodeSyntax d (← defnOf raw (← cellOf (← fieldOf root headerKey)))
  let ids ← commandCells raw
  unless ids.length == old.commands.size do throw "Unrelated command count changed"
  let commands ← ids.zipIdx.mapM fun (c,i) => do
    let ("command",[p,stx]) ← tagOf (← defnOf raw c) | throw "Malformed existing command"
    let beginPos ← decodePos d p
    let some oldCommand := old.commands[i]? | throw "Missing original command"
    unless oldCommand.beginPos == beginPos do throw "Structural edit moved an unrelated command boundary"
    -- Selected Syntax is a placeholder until the actual parser runs in
    -- its direct command context. The core never elaborates the placeholder.
    let term ← if i == index then pure oldCommand.stx else decodeSyntax d stx
    return ({beginPos,stx := term} : Captured)
  let move := fun (xs : List (Nat × CellId)) =>
    let set := xs.foldl (fun (s : Std.HashSet CellId) (_,c) => s.insert c) {}
    d.anchors.filter (fun (_,c) => set.contains c)
  return { old with
    decoded := d, header, commands := commands.toArray
    authoredIdentifiers := move old.authoredIdentifiers, authoredNumerals := move old.authoredNumerals }

private def requireChecked (c : Compilation) : IO Unit := do
  if c.messages.hasErrors then
    let errors ← (c.messages.reportedPlusUnreported.toList.filter (·.severity == .error)).mapM fun msg => msg.data.toString
    throw (IO.userError ((errors.headD "Edited equations failed direct Lean elaboration").take 2000).toString)

/-- Checked result is the actual old graph with two unchanged clause values
    moved; source-anchor order and the selected existing compiler metadata
    occurrence alone are reconciled. All IDs stay present, no fresh cells. -/
unsafe def swapChecked (doc : Document) (request : LeanEquationEdit.Request) : IO Document := do
  let plan ← getOK (sourcePlan doc)
  check plan.removed.isNone "Restore any retained trailing deletion before moving equations"
  let some index := plan.activeEntries.tail.findIdx? (· == request.owner) |
    throw (IO.userError "Selected equation is no longer an active command")
  let oldRecord ← getOK (defnOf doc request.owner)
  let some choice := LeanEquationEdit.findChoice oldRecord request.left request.right |
    throw (IO.userError "Choose two adjacent ordinary equations with unambiguous whitespace trivia")
  let (normalized,old) ← getOK (decodeEditorWithCompiler doc)
  validateNumericTokens old
  let some selected := old.commands[index]? | throw (IO.userError "Selected compiler command missing")
  getOK (checkClauseRanges oldRecord choice selected.stx old.decoded)
  let some (path,_) := altsPath? selected.stx | throw (IO.userError "Missing actual equation parser path")
  let some expected := swapSyntax selected.stx path choice.index | throw (IO.userError "Invalid compiler equation permutation")
  let some moved := LeanEquationEdit.swapValues oldRecord choice | throw (IO.userError "Cannot move actual equation values")
  let root ← getOK (rootOf doc)
  let provisional : Document := {root := doc.root,cells := doc.cells.insert request.owner moved}
  let chunks ← getOK (activeChunks provisional plan.activeEntries)
  let order := chunks.map (·.anchor)
  let oldIds := plan.anchors.foldl (fun (s : Std.HashSet CellId) id => s.insert id) {}
  let movedIds := order.foldl (fun (s : Std.HashSet CellId) id => s.insert id) {}
  check (order.length == plan.anchors.length && movedIds.size == order.length &&
    order.all oldIds.contains && order != plan.anchors) "Equation move changed the source anchor identity set"
  for chunk in chunks do
    check ((← getOK (chunkBytes normalized chunk.anchor)) == chunk.raw) "Equation move changed existing source bytes"
  let rawRoot ← getOK (orderAt (← getOK (rootOf normalized)) [.key chunksKey] order)
  let raw : Document := {normalized with root := some rawRoot}
  let m ← getOK (decodeMoved raw old index)
  check (m.decoded.source.toUTF8.data.toList == chunks.flatMap (·.raw) &&
    m.decoded.source.utf8ByteSize == old.decoded.source.utf8ByteSize) "Moved source bytes differ from the moved graph"
  -- Exactly one selected command is parsed. Everything else is ordinary
  -- decoded compiler Syntax, elaborated once using the actual context.
  let (compiled,actual) ← compileEditedCommand m index (fun parsed => do
    check (sameShape expected parsed) "Reparsing changed more than the selected equation order"
    getOK (checkClauseRanges moved choice parsed m.decoded))
  requireChecked compiled
  let some newCommand := actual[index]? | throw (IO.userError "Edited command missing after direct elaboration")
  check (sameShape expected newCommand.stx) "Reparsing changed more than the selected equation order"
  getOK (checkClauseRanges moved choice newCommand.stx m.decoded)
  let newStx ← getOK (encodeSyntax m.decoded.source m.decoded.anchors newCommand.stx)
  let (marked,edits) ← getOK (markLiterals raw order newStx true)
  let oldSelectedChunks ← getOK (collectChunks (← getOK (blockPieceValue oldRecord)))
  let editable ← getOK (editableAnchors root)
  let selectedEditable := editable.filter (fun c => oldSelectedChunks.any (·.anchor == c))
  let newEditable := edits.map (·.token.start)
  check (newEditable.eraseDups == newEditable && newEditable.length == selectedEditable.length &&
    newEditable.all selectedEditable.contains) "Equation move changed authorized editable token identities"
  for e in edits do
    let some chunk := chunks.find? (·.anchor == e.token.start) | throw (IO.userError "Moved editable anchor missing")
    let some before ← getOK (checkChunk doc editable chunk) | throw (IO.userError "Moved token lost its previous guard")
    check (before.mode == e.mode) "Equation move changed token authoring mode"
  let pos ← getOK (encodePos m.decoded.anchors newCommand.beginPos)
  let ast := tagged "command" [pos,marked]
  let (slot,stored) ← getOK (astSlot oldRecord)
  let mut cells := doc.cells
  let updated ← match stored with
    | .cell id => do
      -- Only the selected already-existing AST cell changes. The reference
      -- and its original graph path stay unchanged.
      check ((doc.definition? id).isSome && !plan.originalEntries.contains id && !plan.anchors.contains id)
        "Selected compiler metadata identity overlaps source"
      cells := cells.insert id ast
      pure moved
    | _ => getOK (setAt moved slot ast)
  let updated ← getOK (setAt updated (slot.take 3 ++ [.key astSealKey]) (natVal (valueSeal ast).toNat))
  cells := cells.insert request.owner updated
  let root ← getOK (orderAt root (← getOK (editorOrderPath root)) order)
  let result : Document := {root := some root,cells}
  let decoded ← getOK (decodeEditor result)
  assertCommands m.header actual decoded
  check (decoded.decoded.source == m.decoded.source && decoded.decoded.anchors.map (·.2) == order)
    "Checked graph roundtrip changed exact source bytes or source anchor identities"
  return result

end Progred.LeanEquationAuthoring
