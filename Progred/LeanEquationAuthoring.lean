import Progred.LeanAuthoritative
import Progred.LeanEquationEdit
import Progred.LeanImport
import Progred.Builtin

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
  guard (a.size ≥ 1 && a.all (·.isOfKind `Lean.Parser.Term.matchAlt))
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

private def graphAlts (record : Value) (listPath : TreePath) : Except String (List Value) := do
  let some (.list xs) := record.at? listPath | throw "Source equation list is missing"
  return xs.toList.filterMap fun (_,v) =>
    if (v.field? LeanData.tag).bind Value.text? == some "Lean.Parser.Term.matchAlt" then some v else none

/-- Match every actual graph alternative against the same canonical parser
    range and its ordered source anchors. No names, row labels or source
    searching choose a command or alternative. -/
private def checkClauseRanges (record : Value) (listPath : TreePath)
    (stx : Syntax) (dec : Decoding) : Except String Unit := do
  let some (_,alts) := altsPath? stx | throw "Selected compiler command has no ordinary equation list"
  let values ← graphAlts record listPath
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

private def decodeRepositioned (raw : Document) (old : DecodedModule) (index : Nat)
    (shift : Nat → Nat) : Except String DecodedModule := do
  let d ← decodeSource raw
  let root ← rootOf raw
  let header ← decodeSyntax d (← defnOf raw (← cellOf (← fieldOf root headerKey)))
  let ids ← commandCells raw
  unless ids.length == old.commands.size do throw "Unrelated command count changed"
  let commands ← ids.zipIdx.mapM fun (c,i) => do
    let ("command",[p,stx]) ← tagOf (← defnOf raw c) | throw "Malformed existing command"
    let beginPos ← decodePos d p
    let some oldCommand := old.commands[i]? | throw "Missing original command"
    unless shift oldCommand.beginPos.byteIdx == beginPos.byteIdx do throw "Structural edit moved an unrelated command boundary"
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
  getOK (checkClauseRanges oldRecord choice.listPath selected.stx old.decoded)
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
  let m ← getOK (decodeRepositioned raw old index id)
  check (m.decoded.source.toUTF8.data.toList == chunks.flatMap (·.raw) &&
    m.decoded.source.utf8ByteSize == old.decoded.source.utf8ByteSize) "Moved source bytes differ from the moved graph"
  -- Exactly one selected command is parsed. Everything else is ordinary
  -- decoded compiler Syntax, elaborated once using the actual context.
  let (compiled,actual) ← compileEditedCommand m index (fun parsed => do
    check (sameShape expected parsed) "Reparsing changed more than the selected equation order"
    getOK (checkClauseRanges moved choice.listPath parsed m.decoded))
  requireChecked compiled
  let some newCommand := actual[index]? | throw (IO.userError "Edited command missing after direct elaboration")
  check (sameShape expected newCommand.stx) "Reparsing changed more than the selected equation order"
  getOK (checkClauseRanges moved choice.listPath newCommand.stx m.decoded)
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

/-- An ordered source/anchor list gains fresh positioned cells before a
    selected existing anchor, never recreating the old list positions. -/
def insertOrderRefs (root : Value) (path : TreePath) (target : CellId) (fresh : List CellId) : Except String Value := do
  let some (.list xs) := root.at? path | throw "Missing actual ordered source list"
  let some (pos,_) := xs.toList.find? (fun (_,v) => v == .cell target) | throw "Selected source anchor is absent"
  let some changed := LeanEquationEdit.insertBefore xs pos (fresh.map .cell) | throw "Could not allocate adjacent source slots"
  setAt root path (.list changed)

private def appendEditable (root : Value) (fresh : List CellId) : Except String Value := do
  let .list xs ← fieldOf root editableKey | throw "Missing source editable occurrence list"
  let mut changed := xs
  let mut prev := xs.toList.getLast?.map Prod.fst
  for id in fresh do
    let pos := Position.between prev none
    unless (changed.get? pos).isNone do throw "New editable slot collided"
    changed := changed.set pos trivial (.cell id)
    prev := some pos
  setAt root [.key editableKey] (.list changed)

private def occupied (doc : Document) : Std.HashSet CellId :=
  let add := fun (s : Std.HashSet CellId) (v : Value) => (GidText.mentions v).foldl (fun a c => a.insert c) s
  doc.cells.toList.foldl (fun s (c,v) => add (s.insert c) v) ((doc.root.map (add {})).getD {})

private def freshId (used : IO.Ref (Std.HashSet CellId)) : IO CellId := do
  let id ← CellId.new
  check (!(← used.get).contains id && !(Builtin.library.any (fun (c,_) => c == id))) "Fresh source anchor collided"
  used.modify (·.insert id)
  return id

private def removeSyntaxAt (s : Syntax) (indexes : List Nat) (i : Nat) : Option Syntax := do
  match indexes with
  | [] =>
    guard (i < s.getArgs.size)
    syntaxWithChildren s ((s.getArgs.toList.take i ++ s.getArgs.toList.drop (i+1)).toArray)
  | a :: rest =>
    let child ← s.getArgs[a]?
    let changed ← removeSyntaxAt child rest i
    syntaxWithChildren s (s.getArgs.set! a changed)

private def rangeAt (s : Syntax) (start stop : Nat) : Bool :=
  (s.getRange? (canonicalOnly := true)).any (fun r => r.start.byteIdx == start && r.stop.byteIdx == stop)

def shifted (boundary length p : Nat) : Nat := if p < boundary then p else p+length

/-- Exactly one newly parsed real alternative is allowed. Removing it from
    the parsed command must recover the ENTIRE original Syntax shape. All
    surviving alternatives must retain their original exact source spans,
    shifted only past the newly inserted bytes. This runs before elaborating
    the selected command, not as an after-the-fact textual comparison. -/
private def insertedAlt (old parsed : Syntax) (site : LeanEquationEdit.InsertionSite)
    (at_ draftEnd added : Nat) : Except String Syntax := do
  let some (oldPath,oldAlts) := altsPath? old | throw "Old command lacks genuine immediate equations"
  let some (newPath,newAlts) := altsPath? parsed | throw "New draft is not a genuine ordinary equation"
  unless oldPath == newPath && newAlts.size == oldAlts.size+1 do
    throw "Draft must add exactly one equation in the existing declaration"
  let some alt := newAlts[site.index]? | throw "New equation did not occur at the chosen slot"
  unless rangeAt alt at_ draftEnd do throw "Draft must be exactly one complete equation, without extra syntax or trailing trivia"
  let some without := removeSyntaxAt parsed newPath site.index | throw "Cannot isolate the new actual equation"
  unless sameShape old without do throw "New equation changed other parser constructors or token spellings"
  let surviving := newAlts.toList.take site.index ++ newAlts.toList.drop (site.index+1)
  for (a,b) in oldAlts.toList.zip surviving do
    let some range := a.getRange? (canonicalOnly := true) | throw "Existing equation has no exact source range"
    let shiftStop := fun p => if p ≤ at_ then p else p+added
    unless rangeAt b (shifted at_ added range.start.byteIdx) (shiftStop range.stop.byteIdx) do
      throw "A surviving equation changed its exact source span"
  return alt

private def noCommentTrivia (piece : LeanData.Piece) : Bool :=
  piece.runs.all fun (tag,text) => tag != "trivia" || text.toList.all Char.isWhitespace

/-- Native checked insertion: preserve every existing cell, source chunk
    and clause/list position. Only new parser source boundaries receive new
    stable IDs; old selected compiler metadata is updated in place. -/
unsafe def insertChecked (doc : Document) (request : LeanEquationEdit.InsertRequest) : IO Document := do
  check (LeanEquationEdit.validDraft request.text) "Enter one bounded equation beginning with |, on one line"
  let plan ← getOK (sourcePlan doc)
  check plan.removed.isNone "Restore any retained trailing deletion before inserting equations"
  let some index := plan.activeEntries.tail.findIdx? (· == request.owner) | throw (IO.userError "Selected command no longer active")
  let oldRecord ← getOK (defnOf doc request.owner)
  let some site := LeanEquationEdit.findInsertionSite oldRecord request.target |
    throw (IO.userError "Choose a genuine equation with unambiguous preceding whitespace")
  let (normalized,old) ← getOK (decodeEditorWithCompiler doc)
  validateNumericTokens old
  let some selected := old.commands[index]? | throw (IO.userError "Selected compiler command missing")
  getOK (checkClauseRanges oldRecord site.listPath selected.stx old.decoded)
  let some (_,alts) := altsPath? selected.stx | throw (IO.userError "Missing actual old compiler equation list")
  let some target := alts[site.index]? | throw (IO.userError "Selected old equation no longer exists")
  let some targetRange := target.getRange? (canonicalOnly := true) | throw (IO.userError "Missing canonical target range")
  let at_ := targetRange.start.byteIdx
  check (old.decoded.anchors.any (fun (p,c) => p == at_ && c == request.target)) "Selected equation anchor differs from real parser boundary"
  let inserted := request.text ++ site.separator
  let added := inserted.utf8ByteSize
  let draftEnd := at_+request.text.utf8ByteSize
  let sourceEnd := at_+added
  let used ← IO.mkRef (occupied doc)
  let startId ← freshId used
  -- The temporary single new chunk provides all shifted old offsets. Only
  -- after the parser identifies the actual new boundaries do we allocate
  -- the rest of the new graph's stable source IDs.
  let rawRoot ← getOK (insertOrderRefs (← getOK (rootOf normalized)) [.key chunksKey] request.target [startId])
  let temp : Document := {root := some rawRoot,cells := normalized.cells.insert startId (.blob inserted.toUTF8.data.toList)}
  let m ← getOK (decodeRepositioned temp old index (shifted at_ added))
  let oldBytes := old.decoded.source.toUTF8
  let expected := (oldBytes.extract 0 at_) ++ inserted.toUTF8 ++ (oldBytes.extract at_ oldBytes.size)
  check (m.decoded.source.toUTF8 == expected) "Temporary source insertion differs from the exact chosen boundary"
  let (compiled,actual) ← compileEditedCommand m index fun parsed => do
    let alt ← getOK (insertedAlt selected.stx parsed site at_ draftEnd added)
    let piece := LeanImport.syntaxPiece expected at_ draftEnd alt
    check (noCommentTrivia piece) "Comments in new equations require explicit ownership support"
  requireChecked compiled
  let some newCommand := actual[index]? | throw (IO.userError "Inserted compiler command missing")
  let alt ← getOK (insertedAlt selected.stx newCommand.stx site at_ draftEnd added)
  -- Every required parser/source boundary in old material must already
  -- exist. Only positions in the new clause or new whitespace are fresh.
  let newPoints := (at_ :: draftEnd :: syntaxPoints m.decoded.source newCommand.stx).eraseDups
    |>.mergeSort (fun a b => a ≤ b)
  let freshPoints := newPoints.filter (fun p => at_ ≤ p && p < sourceEnd)
  check (freshPoints.head? == some at_ && freshPoints.contains draftEnd &&
    newPoints.all (fun p => (at_ ≤ p && p < sourceEnd) || m.decoded.anchors.any (·.1 == p)))
    "New parser boundary would split or recreate old source material"
  let tail ← freshPoints.tail.mapM (fun _ => freshId used)
  let fresh := startId :: tail
  let boundaries := freshPoints.zip fresh
  let mut rawCells := normalized.cells
  for ((p,id),q) in boundaries.zip (freshPoints.tail ++ [sourceEnd]) do
    check (p < q && q ≤ sourceEnd) "New anchor range is not a real inserted byte span"
    rawCells := rawCells.insert id (.blob (expected.extract p q).data.toList)
  let rawRoot ← getOK (insertOrderRefs (← getOK (rootOf normalized)) [.key chunksKey] request.target fresh)
  let raw : Document := {root := some rawRoot,cells := rawCells}
  let decodedSource ← getOK (decodeSource raw)
  check (decodedSource.source == m.decoded.source) "Fresh boundary graph changed parsed candidate bytes"
  let allIds := decodedSource.anchors.map Prod.snd
  let oldIds := allIds.filter (!fresh.contains ·)
  check (oldIds == plan.anchors) "Insertion reordered or replaced a surviving source anchor"
  let clause := LeanImport.syntaxPiece expected at_ draftEnd alt
  let (clauseValue,endClause) ← getOK (anchoredPiece raw decodedSource.anchors at_ clause)
  let sep : LeanData.Piece := .leaf "trivia" site.separator.toUTF8.data.toList none
  let (gapValue,endGap) ← getOK (anchoredPiece raw decodedSource.anchors endClause sep)
  check (endClause == draftEnd && endGap == sourceEnd && noCommentTrivia clause) "Inserted graph source ownership differs"
  let some moved := LeanEquationEdit.insertValues oldRecord site clauseValue gapValue |
    throw (IO.userError "Cannot allocate new genuine equation list positions")
  getOK (checkClauseRanges moved site.listPath newCommand.stx decodedSource)
  let oldRoot ← getOK (rootOf doc)
  let newStx ← getOK (encodeSyntax decodedSource.source decodedSource.anchors newCommand.stx)
  let (marked,edits) ← getOK (markLiterals raw allIds newStx true)
  let oldSelected ← getOK (collectChunks (← getOK (blockPieceValue oldRecord)))
  let editable ← getOK (editableAnchors oldRoot)
  let selectedEditable := editable.filter (fun c => oldSelected.any (·.anchor == c))
  let newEditable := edits.map (·.token.start)
  let survivingEditable := newEditable.filter (!fresh.contains ·)
  let addedEditable := newEditable.filter fresh.contains
  check (newEditable.eraseDups == newEditable && survivingEditable.length == selectedEditable.length &&
    survivingEditable.all selectedEditable.contains) "Insertion changed surviving editable token identities"
  for e in edits do
    if !fresh.contains e.token.start then
      let some chunk := oldSelected.find? (·.anchor == e.token.start) | throw (IO.userError "Existing editable source anchor missing")
      let some was ← getOK (checkChunk doc editable chunk) | throw (IO.userError "Existing token guard missing")
      check (was.mode == e.mode) "Insertion changed a surviving token's authoring mode"
  let pos ← getOK (encodePos decodedSource.anchors newCommand.beginPos)
  let ast := tagged "command" [pos,marked]
  let (slot,stored) ← getOK (astSlot oldRecord)
  let mut cells := doc.cells
  for id in fresh do
    cells := cells.insert id (sealAnchor id (← getOK (chunkBytes raw id)) edits)
  let updated ← match stored with
    | .cell id => do
      check ((doc.definition? id).isSome && !plan.originalEntries.contains id && !plan.anchors.contains id)
        "Selected compiler metadata identity overlaps source"
      cells := cells.insert id ast
      pure moved
    | _ => getOK (setAt moved slot ast)
  let updated ← getOK (setAt updated (slot.take 3 ++ [.key astSealKey]) (natVal (valueSeal ast).toNat))
  cells := cells.insert request.owner updated
  let root ← getOK (insertOrderRefs oldRoot (← getOK (editorOrderPath oldRoot)) request.target fresh)
  let root ← getOK (appendEditable root addedEditable)
  let result : Document := {root := some root,cells}
  let decoded ← getOK (decodeEditor result)
  assertCommands m.header actual decoded
  validateNumericTokens decoded
  check (decoded.decoded.source == decodedSource.source && decoded.decoded.anchors.map (·.2) == allIds &&
    result.cells.size == doc.cells.size+fresh.length) "Checked final graph differs from exact inserted source boundaries"
  return result


/-- A selected source occurrence may be replaced by new material. The
    root keeps all unaffected list positions and their cell references. -/
def spliceOrderRefs (root : Value) (path : TreePath) (removed fresh : List CellId) : Except String Value := do
  let some (.list xs) := root.at? path | throw "Missing source order list"
  let entries := xs.toList.filter (fun (_,v) => (cellOf v).toOption.any removed.contains)
  unless entries.map (fun (_,v) => (cellOf v).toOption) == removed.map some do throw "Selected term anchors are not ordered"
  let some result := LeanEquationEdit.spliceSlots xs (entries.map Prod.fst) (fresh.map .cell) |
    throw "Term anchors do not form one exact source span"
  setAt root path (.list result)

def removeEditable (root : Value) (removed : List CellId) : Except String Value := do
  let .list xs ← fieldOf root editableKey | throw "Missing editable source order"
  let positions := xs.toList.filterMap (fun (p,v) => if (cellOf v).toOption.any removed.contains then some p else none)
  setAt root [.key editableKey] (.list (positions.foldl (fun xs p => xs.erase (fun _ _ _ _ => trivial) p) xs))

private def parserCategory (s : Syntax) : String :=
  match s with
  | .node _ k _ => k.toString | .ident .. => "identifier" | .atom .. => "token" | .missing => "missing"

private def syntaxAt? (s : Syntax) (path : List Nat) : Option Syntax :=
  match path with | [] => some s | n::ns => s.getArgs[n]?.bind (syntaxAt? · ns)

private partial def termSlotPaths (s : Syntax) (path : List Nat) : List (List Nat × Syntax) :=
  if (parserCategory s).startsWith "Lean.Parser.Tactic." ||
    ((parserCategory s).toLower.splitOn "quot").length > 1 ||
    ((parserCategory s).toLower.splitOn "macro").length > 1 then []
  else
    let a := s.getArgs
    let here := if s.isOfKind `Lean.Parser.Command.declValSimple || s.isOfKind `Lean.Parser.Term.letIdDecl then
      match a.toList.zipIdx.find? (fun (x,_) => x.isAtom && x.getAtomVal == ":=") with
      | some (_,i) => (a[i+1]?.map fun term => (path ++ [i+1],term)).toList
      | none => []
      else []
    here ++ (a.toList.zipIdx.flatMap fun (x,i) => termSlotPaths x (path++[i]))

-- The compiler query is independent of the graph candidate. Follow only
-- genuine ordinary definition RHS descendants; do not descend ambiguous
-- quotation/macro/tactic/interpolated syntax looking for a string token.
private partial def literalSlotPaths (s : Syntax) (path : List Nat)
    (inBody : Bool) : List (List Nat × Syntax) :=
  if LeanEquationEdit.blockedStringContainer (parserCategory s) then []
  else if s.isOfKind strLitKind then
    if inBody then [(path,s)] else []
  else
    let a := s.getArgs
    let rhs := if s.isOfKind `Lean.Parser.Command.declValSimple then
      (a.toList.zipIdx.find? (fun (x,_) => x.isAtom && x.getAtomVal == ":=")).map (fun (_,i) => i+1)
      else none
    a.toList.zipIdx.flatMap fun (x,i) => literalSlotPaths x (path++[i]) (inBody || rhs == some i)

-- Both the actual compiler constructor and its complete raw atom must
-- designate one ordinary quoted literal. Lean's decoder checks escapes.
private def ordinaryStringSyntax (s : Syntax) (text : String) : Bool :=
  s.isOfKind strLitKind && LeanEquationEdit.ordinaryStringDraft text &&
    s.isStrLit?.isSome && match s.getArgs.toList with
      | [.atom _ raw] => raw == text
      | _ => false

private partial def hasMissing (s : Syntax) : Bool :=
  s.isMissing || s.getArgs.any hasMissing

/-- Absent new subtree, the whole parsed command must be byte-spelling and
    parser-constructor equivalent. Every unchanged sibling retains exactly
    its canonical source span, translated only by the replaced byte count.
    No arbitrary token search, no reparse of unrelated stored commands. -/
private def sameRange (old new : Syntax) (shift : Nat → Nat) : Bool :=
  match old.getRange? (canonicalOnly := true), new.getRange? (canonicalOnly := true) with
  | none,none => true
  | some a,some b => b.start.byteIdx == shift a.start.byteIdx && b.stop.byteIdx == shift a.stop.byteIdx
  | _,_ => false

private partial def unchangedSyntax (old new : Syntax) (shift : Nat → Nat) : Bool :=
  sameRange old new shift && match old,new with
    | .node _ k a,.node _ l b =>
      k == l && a.isEqv b (fun x y => unchangedSyntax x y shift)
    | _,_ => sameShape old new

private partial def sameContext (old parsed : Syntax) (path : List Nat)
    (shift : Nat → Nat) : Bool :=
  match path with
  | [] => true
  | i::rest => match old,parsed with
    | .node _ k a,.node _ l b =>
      sameRange old parsed shift && k == l && a.size == b.size && i < a.size &&
      (a.toList.zip b.toList).zipIdx.all (fun ((x,y),j) =>
        if i == j then sameContext x y rest shift
        else unchangedSyntax x y shift)
    | _,_ => false

private def verifyReplacementSyntax (old parsed : Syntax) (path : List Nat)
    (start stop finish : Nat) : Except String Syntax := do
  let some replacement := syntaxAt? parsed path | throw "Replacement changed the parser occurrence path"
  unless rangeAt replacement start finish && !hasMissing replacement do
    throw "Draft must fill exactly the chosen complete term, without surrounding or extra syntax"
  -- A sibling start at the right boundary shifts; sibling stop at the
  -- left boundary does not. No sibling can overlap the selected subtree.
  let shift := fun x => if x ≥ stop then x-stop+finish else x
  unless sameContext old parsed path shift do
    throw "Replacement changed parser syntax or source spans outside the chosen term"
  return replacement

/-- A genuine selected ordinary RHS splice. Selected term-owned anchors
    are removed from active source and their cells; all surviving graph
    values and positioned slots remain. Only parsed new source boundaries
    receive new IDs. Failure to decode any outside compiler span is a hard
    rejection rather than re-anchoring unrelated commands. -/
unsafe def replaceChecked (doc : Document) (request : LeanEquationEdit.InsertRequest) : IO Document := do
  check (request.kind == .term && LeanEquationEdit.validTermDraft request.text) "Enter one bounded complete term"
  let plan ← getOK (sourcePlan doc)
  check plan.removed.isNone "Restore trailing deletion before replacing a term"
  let some index := plan.activeEntries.tail.findIdx? (· == request.owner) |
    throw (IO.userError "Selected command is no longer active")
  let oldRecord ← getOK (defnOf doc request.owner)
  let some site := LeanEquationEdit.findTermSite oldRecord request.target |
    throw (IO.userError "Choose a complete ordinary definition or let value")
  check (request.text != site.text) "Replacement is identical to the existing term"
  check (!site.literal || LeanEquationEdit.ordinaryStringDraft request.text)
    "String literal replacement requires one ordinary quoted literal"
  let some oldValue := oldRecord.at? site.path | throw (IO.userError "Selected graph occurrence missing")
  let oldChunks ← getOK (collectChunks oldValue)
  let removed := oldChunks.map (·.anchor)
  let (normalized,old) ← getOK (decodeEditorWithCompiler doc)
  validateNumericTokens old
  let some selected := old.commands[index]? | throw (IO.userError "Missing selected compiler command")
  let some (at_,_) := old.decoded.anchors.find? (·.2 == request.target) |
    throw (IO.userError "Selected source anchor missing")
  let stop := at_+site.text.utf8ByteSize
  let candidates := if site.literal then literalSlotPaths selected.stx [] false else termSlotPaths selected.stx []
  let [(path,oldTerm)] := candidates.filter (fun (_,s) =>
    parserCategory s == site.category && rangeAt s at_ stop) |
    throw (IO.userError "Graph selection does not designate one genuine compiler term")
  check (!site.literal || ordinaryStringSyntax oldTerm site.text)
    "Graph selection is not one genuine ordinary compiler string literal"
  let oldBytes := old.decoded.source.toUTF8
  check (oldBytes.extract at_ stop == site.text.toUTF8 && oldChunks.flatMap (·.raw) == site.text.toUTF8.data.toList)
    "Selected value does not own exact compiler source bytes"
  let previous := old.decoded.anchors.filter (fun (p,_) => at_ ≤ p && p < stop) |>.map Prod.snd
  check (previous == removed && !removed.isEmpty && old.decoded.anchors.any (·.1 == stop)) "Term source boundaries are not exactly graph-owned"
  -- A trailing deletion guard owns this term's old anchors. Until guarded
  -- deletion reconciliation is generalized, refuse targeting that command.
  let root ← getOK (rootOf doc)
  let sec ← getOK (fieldOf root chunksKey)
  let _ :: guards ← getOK (listOf (← getOK (fieldOf sec Kinds.sectionBody))) |
    throw (IO.userError "Missing original source order")
  check (!(guards.any fun v => (GidText.mentions v).any removed.contains))
    "Selected value belongs to a guarded trailing deletion; use an unguarded declaration"
  let finish := at_+request.text.utf8ByteSize
  let expected := (oldBytes.extract 0 at_) ++ request.text.toUTF8 ++ (oldBytes.extract stop oldBytes.size)
  let used ← IO.mkRef (occupied doc)
  let startId ← freshId used
  let rawRoot ← getOK (spliceOrderRefs (← getOK (rootOf normalized)) [.key chunksKey] removed [startId])
  let rawCells := removed.foldl (fun cells id => cells.erase id) normalized.cells
  let temp : Document := {root := some rawRoot,cells := rawCells.insert startId (.blob request.text.toUTF8.data.toList)}
  let shift := fun p => if p ≥ stop then p-stop+finish else p
  let m ← getOK (decodeRepositioned temp old index shift)
  check (m.decoded.source.toUTF8 == expected) "Temporary source does not match exact chosen replacement"
  let (compiled,actual) ← compileEditedCommand m index fun parsed => do
    let replacement ← getOK (verifyReplacementSyntax selected.stx parsed path at_ stop finish)
    check (!site.literal || ordinaryStringSyntax replacement request.text)
      "Replacement is not one ordinary compiler string literal"
    check (noCommentTrivia (LeanImport.syntaxPiece expected at_ finish replacement))
      "Comments in replacement terms require explicit ownership support"
  requireChecked compiled
  let some newCommand := actual[index]? | throw (IO.userError "Edited compiler command missing")
  let replacement ← getOK (verifyReplacementSyntax selected.stx newCommand.stx path at_ stop finish)
  check (!site.literal || ordinaryStringSyntax replacement request.text)
    "Elaborated replacement is not one ordinary compiler string literal"
  let points := (at_ :: syntaxPoints m.decoded.source newCommand.stx).eraseDups.mergeSort (fun a b => a ≤ b)
  let freshPoints := points.filter (fun p => at_ ≤ p && p < finish)
  check (freshPoints.head? == some at_ &&
    points.all (fun p => (at_ ≤ p && p < finish) || m.decoded.anchors.any (·.1 == p)))
    "New parser boundaries would split or recreate untouched source"
  let fresh := startId :: (← freshPoints.tail.mapM (fun _ => freshId used))
  let mut rawCells := rawCells
  for ((p,id),q) in (freshPoints.zip fresh).zip (freshPoints.tail ++ [finish]) do
    check (p < q && q ≤ finish) "Invalid new source chunk boundaries"
    rawCells := rawCells.insert id (.blob (expected.extract p q).data.toList)
  let rawRoot ← getOK (spliceOrderRefs (← getOK (rootOf normalized)) [.key chunksKey] removed fresh)
  let raw : Document := {root := some rawRoot,cells := rawCells}
  let decodedSource ← getOK (decodeSource raw)
  let allIds := decodedSource.anchors.map Prod.snd
  check (decodedSource.source.toUTF8 == expected && allIds.filter (!fresh.contains ·) == plan.anchors.filter (!removed.contains ·))
    "Replacement changed surviving source order"
  let piece := LeanImport.syntaxPiece expected at_ finish replacement
  let (newValue,end_) ← getOK (anchoredPiece raw decodedSource.anchors at_ piece)
  check (end_ == finish && noCommentTrivia piece) "New graph term differs from parsed source range"
  let some updated := LeanEquationEdit.replaceTerm oldRecord site newValue |
    throw (IO.userError "Cannot replace selected graph value")
  let newStx ← getOK (encodeSyntax decodedSource.source decodedSource.anchors newCommand.stx)
  let (marked,edits) ← getOK (markLiterals raw allIds newStx true)
  let editable ← getOK (editableAnchors root)
  let oldSelected ← getOK (collectChunks (← getOK (blockPieceValue oldRecord)))
  let surviving := editable.filter (fun c => !removed.contains c && oldSelected.any (·.anchor == c))
  let newEditable := edits.map (·.token.start)
  check (newEditable.eraseDups == newEditable && (newEditable.filter (!fresh.contains ·)).length == surviving.length &&
    (newEditable.filter (!fresh.contains ·)).all surviving.contains) "Replacement changed surviving editable token identities"
  for e in edits do
    if !fresh.contains e.token.start then
      let some chunk := oldSelected.find? (·.anchor == e.token.start) | throw (IO.userError "Existing editable source anchor missing")
      let some was ← getOK (checkChunk doc editable chunk) | throw (IO.userError "Existing edit guard missing")
      check (was.mode == e.mode) "Replacement changed surviving authoring mode"
  let pos ← getOK (encodePos decodedSource.anchors newCommand.beginPos)
  let ast := tagged "command" [pos,marked]
  let (slot,stored) ← getOK (astSlot oldRecord)
  let mut cells := removed.foldl (fun cells id => cells.erase id) doc.cells
  for id in fresh do
    cells := cells.insert id (sealAnchor id (← getOK (chunkBytes raw id)) edits)
  let updated ← match stored with
    | .cell id => do
      check ((doc.definition? id).isSome && !plan.originalEntries.contains id && !plan.anchors.contains id)
        "Compiler metadata overlaps source identities"
      cells := cells.insert id ast
      pure updated
    | _ => getOK (setAt updated slot ast)
  let updated ← getOK (setAt updated (slot.take 3 ++ [.key astSealKey]) (natVal (valueSeal ast).toNat))
  cells := cells.insert request.owner updated
  let root ← getOK (spliceOrderRefs root (← getOK (editorOrderPath root)) removed fresh)
  let root ← getOK (removeEditable root removed)
  let root ← getOK (appendEditable root (newEditable.filter fresh.contains))
  let result : Document := {root := some root,cells}
  let retired := removed.foldl (fun (set : Std.HashSet CellId) id => set.insert id) {}
  check (!(GidText.mentions root).any retired.contains &&
    !cells.toList.any (fun (_,v) => (GidText.mentions v).any retired.contains))
    "A surviving graph reference still targets a retiring term anchor"
  let decoded ← getOK (decodeEditor result)
  assertCommands m.header actual decoded
  validateNumericTokens decoded
  check (decoded.decoded.source.toUTF8 == expected && decoded.decoded.anchors.map (·.2) == allIds &&
    result.cells.size+removed.length == doc.cells.size+fresh.length) "Checked graph differs from exact term replacement"
  return result

end Progred.LeanEquationAuthoring
