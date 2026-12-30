import Progred.AddressedText

/-! Lean source as a graph, not a stored copy of its presentation. The
parser's nested syntax nodes and exact token/trivia bytes are separate
from the monospaced, highlighted projection. -/

namespace Progred.LeanData
open Progred

def block := cell! "f68f304fa2eb29f0f45b71deaf3e03db"
def node := cell! "32a215a13e1e1354ec38a515f18a4779"
def leaf := cell! "2e0fcef196ed9ff9e6c9e7f4b640bdb4"
def tag := cell! "44dae9cd2a1bd3a6950f55898be65a2a"
def spelling := cell! "7812521e7f753c569b4a1199de875694"
def children := cell! "b3fcee2c9679add7eba14d843ffdce22"
def syntaxTree := cell! "b896114965d532680061139fee75ad2c"
def sourceProjection := cell! "9df178c7f6dd2cf9d07300f1e83b7bf1"
def sourceProjectionRecord := cell! "1f2d763cc5a67082c74395bd92332202"
def sourceFile := cell! "f2ddcee6719301e8a215fa629cb55a41"
/-- Historical import failure on a readable, non-authoritative snapshot.
It is a graph metadata field, never a current compiler result. -/
def sourceImportProblem := cell! "e169ed7868f4472284df0253a4c81a0b"

def references := cell! "dada2ca752cf6a5f12eb594deab5afdf"

-- Shared source anchor schema; these identities already belong to
-- authoritative documents. No compiler code is needed to inspect them.
def anchorKey := cell! "e169ed7868f4472284df0253a4c81a06"
def modeKey := cell! "e169ed7868f4472284df0253a4c81a09"
def editableKey := cell! "e169ed7868f4472284df0253a4c81a0a"

/-- Only non-dependent provenance data lives in Piece. Revalidate each
    position before turning it into a proof-carrying TreeStep; this keeps
    the original bytes theorem's axiom-free nested recursor. -/
abbrev LeafOrigin := List (Sum CellId (List UInt8)) × CellId

private def leafOrigin (path : TreePath) (anchor : CellId) : LeafOrigin :=
  (path.map fun s => match s with
    | .key k => .inl k
    | .element p => .inr p.val, anchor)

private def LeafOrigin.address? (o : LeafOrigin) : Option TextAddress := do
  let steps ← o.1.mapM fun step =>
    match step with
    | .inl k => some (.key k : TreeStep)
    | .inr bytes =>
      if h : bytes.getLast?.getD 0 ≠ 0 then some (.element ⟨bytes,h⟩) else none
  return ⟨steps,some o.2⟩

inductive Piece where
  | leaf (tag : String) (spelling : List UInt8) (origin : Option LeafOrigin := none)
  | node (tag : String) (parts : List Piece)
  deriving Inhabited

mutual
def Piece.bytes : Piece → List UInt8
  | .leaf _ bytes _ => bytes
  | .node _ parts => piecesBytes parts
def piecesBytes : List Piece → List UInt8
  | [] => []
  | p :: rest => p.bytes ++ piecesBytes rest
end

/-- The lossless boundary rejects a candidate whose leaves do not spell
the original source. Parser recovery can reduce structure, not lose bytes. -/
def checked (original : List UInt8) (candidate : Piece) : Piece :=
  if candidate.bytes = original then candidate else .leaf "unparsed" original none

/-- Every file region imported through the checked boundary renders the
original bytes exactly, even if source ranges overlap or parsing fails. -/
theorem checked_bytes (original : List UInt8) (candidate : Piece) :
    (checked original candidate).bytes = original := by
  unfold checked
  split
  · assumption
  · rfl

mutual
def Piece.encode : Piece → Value
  | .leaf category bytes _ =>
    let text := (String.fromUTF8? ⟨bytes.toArray⟩).map Value.text |>.getD (.blob bytes)
    Value.ofKind leaf [(tag,Value.text category),(spelling,text)]
  | .node category parts =>
    Value.ofKind node [(tag,Value.text category),(children,Value.listOf (encodeParts parts))]
def encodeParts : List Piece → List Value
  | [] => []
  | p :: rest => p.encode :: encodeParts rest
end

/-- The syntax tree is editable as ordinary records and text. The reader
interprets only this schema; no source is duplicated into the projection. -/
partial def Piece.decode (v : Value) (path : TreePath := []) : Option Piece := do
  let category ← (v.field? tag).bind Value.text?
  if v.kind? == some LeanData.leaf then
    let text ← v.field? spelling
    match text with
    | .blob b => return .leaf category b
    | other =>
      let content ← other.text?
      let origin : Option LeafOrigin := do
        let .cell anchor ← v.field? anchorKey | none
        return leafOrigin (path ++ [.key spelling]) anchor
      return .leaf category content.toUTF8.data.toList origin
  else if v.kind? == some LeanData.node then
    let some (.list parts) := v.field? children | none
    let pieces ← parts.toList.mapM fun (pos, p) => Piece.decode p (path ++ [.key children,.element pos])
    return .node category pieces
  else none

mutual
def Piece.runs : Piece → List (String × String)
  | .leaf category bytes _ => [(category, String.fromUTF8? ⟨bytes.toArray⟩ |>.getD "�")]
  | .node _ parts => piecesRuns parts
def piecesRuns : List Piece → List (String × String)
  | [] => []
  | p :: rest => p.runs ++ piecesRuns rest
end

/-- A render run keeps its actual leaf address through syntax partitions.
    Neither encoding nor source export writes these derived addresses. -/
structure SourceRun where
  tag : String
  spelling : String
  origin : Option TextAddress := none

mutual
def Piece.addressedRuns : Piece → List SourceRun
  | .leaf tag bytes origin =>
    match String.fromUTF8? ⟨bytes.toArray⟩ with
    | some text => [⟨tag,text,origin.bind LeafOrigin.address?⟩]
    | none => [⟨tag,"�",none⟩]
  | .node _ parts => addressedPiecesRuns parts
def addressedPiecesRuns : List Piece → List SourceRun
  | [] => []
  | p :: rest => p.addressedRuns ++ addressedPiecesRuns rest
end

/-- Only a parser-recognized documentation node receives prose typography.
The original exact leaves, including delimiters and all trivia, remain
available to the compiler, export and Syntax. If a graph-edited node no
longer has the expected delimiters, the projection keeps its spelling. -/
private def docProse (runs : List SourceRun) : Option SourceRun := do
  let text := (String.intercalate "" (runs.map (·.spelling))).trimAscii.toString
  guard ((text.startsWith "/--" || text.startsWith "/-!") && text.endsWith "-/")
  return ⟨"comment", ((text.drop 3).toString.dropEnd 2).toString.trimAscii.toString, none⟩

mutual
/-- A doc comment's complete parser region is commentary, including its
body tokens. This does not alter the leaf data or source-address identity. -/
def Piece.readingRuns (p : Piece) (inDoc : Bool := false) : List SourceRun :=
  match p with
  | .leaf .. => p.addressedRuns.map fun run =>
    if inDoc then { run with tag := "comment" } else run
  | .node tag parts =>
    let doc := ["Lean.Parser.Command.docComment", "Lean.Parser.Command.plainDocComment",
        "Lean.Parser.Command.moduleDoc"].contains tag
    let runs := readingPiecesRuns parts (inDoc || doc)
    if doc && !inDoc then (docProse runs).map (· :: []) |>.getD runs else runs
def readingPiecesRuns (parts : List Piece) (inDoc : Bool := false) : List SourceRun :=
  match parts with
  | [] => []
  | p :: rest => p.readingRuns inDoc ++ readingPiecesRuns rest inDoc
end

/-- A parser tag belongs to the syntax snapshot, not a fresh elaboration. -/
def Piece.category : Piece → String
  | .leaf category _ _ | .node category _ => category

private def exactToken (word : String) : Piece → Bool
  | .leaf tag bytes _ => tag == "token" && bytes == word.toUTF8.data.toList
  | _ => false

/-- Keep every sibling around the first matching parser node. -/
private def cutFirst (pred : Piece → Bool) :
    List Piece → Option (List Piece × Piece × List Piece)
  | [] => none
  | p :: rest =>
    if pred p then some ([], p, rest)
    else (cutFirst pred rest).map fun (before, focus, after) => (p :: before, focus, after)

/-- Peel only declaration wrappers, then split at a theorem's direct
declaration-value node. Never search text for `:=`: it can occur inside
a binder, type, documentation, or nested term. The exact keyword and
assignment token must still agree with the imported tags after editing. -/
private def theoremCandidate : Nat → Piece → Option (List Piece × List Piece)
  | 0, _ => none
  | n + 1, .node category parts => do
    if category == "Lean.Parser.Command.theorem" then
      let (before, body, after) ← cutFirst (fun p =>
        p.category == "Lean.Parser.Command.declValSimple") parts
      guard (before.any (fun p => p.category == "Lean.Parser.Command.declSig"))
      guard (before.any (fun p => exactToken "theorem" p || exactToken "lemma" p))
      let .node _ bodyParts := body | none
      guard (bodyParts.head?.any (exactToken ":="))
      return (before, body :: after)
    else if category == "Lean.Parser.Command.declaration" then
      let (before, wrapped, after) ← cutFirst (fun p =>
        p.category == "Lean.Parser.Command.declaration" ||
        p.category == "Lean.Parser.Command.theorem") parts
      let (statement, proof) ← theoremCandidate n wrapped
      return (before ++ statement, proof ++ after)
    else none
  | _, _ => none

/-- Read a theorem's statement and proof as distinct presentation regions.
Conservatively fall back to the original projection for unrecognized,
recovered or edited syntax. Every success retains the complete byte
spelling, including modifiers and comments. This is not a proof check. -/
def theoremParts? (p : Piece) : Option (List Piece × List Piece) :=
  (theoremCandidate 4 p).bind fun parts =>
    if piecesBytes parts.1 ++ piecesBytes parts.2 = p.bytes then some parts else none

theorem theoremParts_bytes (p : Piece) (parts : List Piece × List Piece)
    (h : theoremParts? p = some parts) :
    piecesBytes parts.1 ++ piecesBytes parts.2 = p.bytes := by
  unfold theoremParts? at h
  cases hc : theoremCandidate 4 p with
  | none => simp [hc] at h
  | some candidate =>
    simp only [hc, Option.bind_some] at h
    split at h
    · rename_i hb
      have he : candidate = parts := Option.some.inj h
      rw [← he]
      exact hb
    · contradiction

/-- Split a simple definition only at the direct declaration-value node.
A binder default, contract, equation, structure body or unfamiliar form
must never be guessed from its text. Preserve the original parser pieces. -/
private def definitionCandidate : Nat → Piece → Option (List Piece × List Piece)
  | 0, _ => none
  | n + 1, .node category parts => do
    if ["Lean.Parser.Command.definition", "Lean.Parser.Command.abbrev",
        "Lean.Parser.Command.opaque"].contains category then
      let (before, body, after) ← cutFirst (fun p =>
        p.category == "Lean.Parser.Command.declValSimple") parts
      guard (before.any (fun p => p.category == "Lean.Parser.Command.declId"))
      guard (before.any (fun p => exactToken "def" p || exactToken "abbrev" p || exactToken "opaque" p))
      let .node bodyTag (assignment :: bodyParts) := body | none
      guard (exactToken ":=" assignment)
      -- The assignment belongs at the end of the signature in the
      -- reading layout; preserve its actual piece and the body's order.
      return (before ++ [assignment], .node bodyTag bodyParts :: after)
    else if category == "Lean.Parser.Command.declaration" then
      let (before, wrapped, after) ← cutFirst (fun p =>
        ["Lean.Parser.Command.declaration", "Lean.Parser.Command.definition",
         "Lean.Parser.Command.abbrev", "Lean.Parser.Command.opaque"].contains p.category) parts
      let (signature, body) ← definitionCandidate n wrapped
      return (before ++ signature, body ++ after)
    else none
  | _, _ => none

def definitionParts? (p : Piece) : Option (List Piece × List Piece) :=
  (definitionCandidate 4 p).bind fun parts =>
    if piecesBytes parts.1 ++ piecesBytes parts.2 = p.bytes then some parts else none

/-- A recognized definition always retains all original source bytes,
even when its presentation separates signature from body. -/
theorem definitionParts_bytes (p : Piece) (parts : List Piece × List Piece)
    (h : definitionParts? p = some parts) :
    piecesBytes parts.1 ++ piecesBytes parts.2 = p.bytes := by
  unfold definitionParts? at h
  cases hc : definitionCandidate 4 p with
  | none => simp [hc] at h
  | some candidate =>
    simp only [hc, Option.bind_some] at h
    split at h
    · rename_i hb
      have he : candidate = parts := Option.some.inj h
      rw [← he]
      exact hb
    · contradiction

/-- A syntax-driven division of a theorem statement. The order is the
parser order: declaration prefix, binder region, conclusion. These are
regions of source, not classified mathematical assumptions. -/
structure TheoremSignature where
  opening : List Piece
  binders : List Piece
  conclusion : List Piece

private def signatureCandidate (statement : List Piece) : Option TheoremSignature := do
  let (opening, signature, suffix) ← cutFirst
    (fun p => ["Lean.Parser.Command.declSig","Lean.Parser.Command.optDeclSig"].contains p.category) statement
  let .node _ children := signature | none
  let (binders, result, trailing) ← cutFirst
    (fun p => p.category == "Lean.Parser.Term.typeSpec" ||
      (match p with | .node "null" [child] => child.category == "Lean.Parser.Term.typeSpec" | _ => false)) children
  return ⟨opening, binders, result :: trailing ++ suffix⟩

def theoremSignature? (statement : List Piece) : Option TheoremSignature :=
  (signatureCandidate statement).bind fun sig =>
    if piecesBytes sig.opening ++ piecesBytes sig.binders ++ piecesBytes sig.conclusion =
        piecesBytes statement then some sig else none

theorem theoremSignature_bytes (statement : List Piece) (sig : TheoremSignature)
    (h : theoremSignature? statement = some sig) :
    piecesBytes sig.opening ++ piecesBytes sig.binders ++ piecesBytes sig.conclusion =
      piecesBytes statement := by
  unfold theoremSignature? at h
  cases hc : signatureCandidate statement with
  | none => simp [hc] at h
  | some candidate =>
    simp only [hc, Option.bind_some] at h
    split at h
    · rename_i hb
      have he : candidate = sig := Option.some.inj h
      rw [← he]
      exact hb
    · contradiction

private def whiteTrivia : Piece → Bool
  | .leaf category bytes _ => category == "trivia" &&
      (String.fromUTF8? ⟨bytes.toArray⟩).any (fun text => text.toList.all Char.isWhitespace)
  | _ => false

/-- Stacking binders is safe only for a genuine ordered parser binder
group with whitespace-only separators. Comments and unfamiliar layouts
stay in the exact original statement. No binder is suppressed or renamed. -/
def signatureBinderNodes? (parts : List Piece) : Option (List Piece) := do
  let [.node "null" children] := parts.filter (fun p => !whiteTrivia p) | none
  let nodes := children.filter (fun p => !whiteTrivia p)
  guard (!nodes.isEmpty && (nodes.all fun p =>
    ["Lean.Parser.Term.explicitBinder", "Lean.Parser.Term.implicitBinder",
      "Lean.Parser.Term.strictImplicitBinder", "Lean.Parser.Term.instBinder",
      "Lean.Parser.Term.instanceBinder"].contains p.category))
  return nodes

/-- Only the colon/term boundary is reflowed. Do not silently discard
comments or recovered syntax around it. The term's own spelling is intact. -/
def signatureConclusionTerm? (parts : List Piece) : Option Piece := do
  let [outer] := parts.filter (fun p => !whiteTrivia p) | none
  let inner := match outer with | .node "null" [child] => child | _ => outer
  let .node "Lean.Parser.Term.typeSpec" children := inner | none
  let [colon, term] := children.filter (fun p => !whiteTrivia p) | none
  guard (exactToken ":" colon)
  return term

/-- Equation theorems often put the scrutinees in a dependent-arrow
return type rather than the declaration's binder list. Reflow this actual
parser boundary, keeping its domain (including the arrow) and conclusion
as original pieces. Unknown arrow spellings or comments at the boundary
remain ordinary source. -/
private def dependentArrowCandidate (p : Piece) : Option (List Piece × List Piece) := do
  let .node "Lean.Parser.Term.depArrow" parts := p | none
  let (before, arrow, after) ← cutFirst (fun p => exactToken "→" p || exactToken "->" p) parts
  let [binder] := before.filter (!whiteTrivia ·) | none
  let [_] := after.filter (!whiteTrivia ·) | none
  guard (["Lean.Parser.Term.explicitBinder","Lean.Parser.Term.implicitBinder",
    "Lean.Parser.Term.strictImplicitBinder","Lean.Parser.Term.instBinder"].contains binder.category)
  return (before ++ [arrow],after)

def dependentArrowParts? (p : Piece) : Option (List Piece × List Piece) :=
  (dependentArrowCandidate p).bind fun pair =>
    if piecesBytes pair.1 ++ piecesBytes pair.2 = p.bytes then some pair else none

theorem dependentArrowParts_bytes (p : Piece) (pair : List Piece × List Piece)
    (h : dependentArrowParts? p = some pair) :
    piecesBytes pair.1 ++ piecesBytes pair.2 = p.bytes := by
  unfold dependentArrowParts? at h
  cases hc : dependentArrowCandidate p with
  | none => simp [hc] at h
  | some candidate =>
    simp only [hc, Option.bind_some] at h
    split at h
    · rename_i hb
      have he : candidate = pair := Option.some.inj h
      rw [← he]
      exact hb
    · contradiction

def signatureWithoutBinders (sig : TheoremSignature) : Bool :=
  sig.binders.all whiteTrivia

/-- A genuine parser equation, with the direct separator kept as its own
piece. A nested lambda, match, or tactic arrow never splits the clause. -/
structure EquationClause where
  pattern : List Piece
  arrow : Piece
  rhs : List Piece

def EquationClause.bytes (c : EquationClause) : List UInt8 :=
  piecesBytes c.pattern ++ c.arrow.bytes ++ piecesBytes c.rhs

inductive EquationItem where
  | trivia (p : Piece)
  | clause (c : EquationClause)

def EquationItem.bytes : EquationItem → List UInt8
  | .trivia p => p.bytes
  | .clause c => c.bytes

def equationItemsBytes : List EquationItem → List UInt8
  | [] => []
  | x :: rest => x.bytes ++ equationItemsBytes rest

structure EquationDeclaration where
  signature : List Piece
  equations : List EquationItem
  trailing : List Piece
  proof : Bool

def EquationDeclaration.bytes (d : EquationDeclaration) : List UInt8 :=
  piecesBytes d.signature ++ equationItemsBytes d.equations ++ piecesBytes d.trailing

private def triviaPiece (p : Piece) : Bool :=
  p.category == "trivia"

private def equationClause? (p : Piece) : Option EquationClause := do
  let .node "Lean.Parser.Term.matchAlt" parts := p | none
  let (pattern, arrow, rhs) ← cutFirst (exactToken "=>") parts
  guard ((pattern.find? (!whiteTrivia ·)).any (exactToken "|"))
  guard (pattern.any (fun p => !whiteTrivia p && !exactToken "|" p) &&
    rhs.any (!whiteTrivia ·))
  return ⟨pattern,arrow,rhs⟩

/-- Peel only the actual bundled equation wrappers in their declared order.
Do not guess a clause by looking for bars or arrows in an arbitrary text
or nested term. Every trivia sibling is kept; unknown where/contract forms
fall back to the literal source view. -/
private def equationNodes : List String → Piece → Option (List Piece)
  | [], .node "null" parts => some parts
  | tag :: tags, .node category parts => do
    guard (category == tag)
    let wanted := tags.headD "null"
    let (before, child, after) ← cutFirst (fun p => p.category == wanted) parts
    guard (before.all triviaPiece && after.all triviaPiece)
    let inside ← equationNodes tags child
    return before ++ inside ++ after
  | _, _ => none

private def equationItems (body : Piece) : Option (List EquationItem) := do
  let parts ← equationNodes ["Lean.Parser.Command.declValEqns",
    "Lean.Parser.Term.matchAltsWhereDecls","Lean.Parser.Term.matchAlts"] body
  let items ← parts.mapM fun p =>
    if triviaPiece p then some (.trivia p)
    else (equationClause? p).map EquationItem.clause
  guard (items.any (fun i => match i with | .clause _ => true | _ => false))
  return items

private def equationCandidate : Nat → Piece → Option EquationDeclaration
  | 0, _ => none
  | n + 1, .node category parts => do
    if ["Lean.Parser.Command.definition", "Lean.Parser.Command.abbrev",
        "Lean.Parser.Command.opaque", "Lean.Parser.Command.theorem"].contains category then
      let (before, body, after) ← cutFirst
        (fun p => p.category == "Lean.Parser.Command.declValEqns") parts
      let proof := category == "Lean.Parser.Command.theorem"
      guard (before.any (fun p => p.category == "Lean.Parser.Command.declId"))
      guard (before.any (fun p => ["Lean.Parser.Command.declSig",
        "Lean.Parser.Command.optDeclSig"].contains p.category))
      guard (before.any (fun p =>
        if proof then exactToken "theorem" p || exactToken "lemma" p
        else exactToken "def" p || exactToken "abbrev" p || exactToken "opaque" p))
      let cases ← equationItems body
      return ⟨before,cases,after,proof⟩
    else if category == "Lean.Parser.Command.declaration" then
      let (before, child, after) ← cutFirst (fun p =>
        ["Lean.Parser.Command.declaration", "Lean.Parser.Command.definition",
         "Lean.Parser.Command.abbrev", "Lean.Parser.Command.opaque",
         "Lean.Parser.Command.theorem"].contains p.category) parts
      let found ← equationCandidate n child
      return ⟨before ++ found.signature,found.equations,found.trailing ++ after,found.proof⟩
    else none
  | _, _ => none

/-- Case-oriented mathematical reading projection. Exact source/positions
are not rewritten. The original parser node's bytes, including inter-case
comments, modifiers, delimiters and all trailing syntax, are the guard. -/
def equationDeclaration? (p : Piece) : Option EquationDeclaration :=
  (equationCandidate 4 p).bind fun found =>
    if found.bytes = p.bytes then some found else none

theorem equationDeclaration_bytes (p : Piece) (d : EquationDeclaration)
    (h : equationDeclaration? p = some d) : d.bytes = p.bytes := by
  unfold equationDeclaration? at h
  cases hc : equationCandidate 4 p with
  | none => simp [hc] at h
  | some candidate =>
    simp only [hc, Option.bind_some] at h
    split at h
    · rename_i hb
      have he : candidate = d := Option.some.inj h
      rw [← he]
      exact hb
    · contradiction

def blockPiece? (v : Value) : Option Piece := do
  let syntaxSection ← v.field? syntaxTree
  let some (.list parts) := syntaxSection.field? Kinds.sectionBody | none
  let [(pos,p)] := parts.toList | none
  Piece.decode p [.key syntaxTree,.key Kinds.sectionBody,.element pos]

def blockValue (name : String) (piece : Piece) (refs : List CellId := []) : Value :=
  Value.ofKind block ([
    (Kinds.name,Value.text name),
    (syntaxTree,Value.ofKind Kinds.section_ [(Kinds.name, Value.text "Syntax tree / editable source"),
      (Kinds.sectionBody,Value.listOf [piece.encode])])] ++
    (if refs.isEmpty then [] else [(references, Value.listOf (refs.map .cell))]))

/-- Read top-level declaration cells by their stable list positions and
cell identities. A missing or unrecognized declaration is an export
error rather than silently dropped source. -/
def documentPieces (doc : Document) : Except String (List (CellId × Piece)) := do
  let some root := doc.root | throw "Missing document root"
  let some (.list entries) := root.field? Kinds.entries | throw "Missing Lean source entries"
  entries.toList.mapM fun (_,v) => do
    let .cell id := v | throw "A Lean source entry is not a declaration cell"
    let some decl := doc.definition? id | throw "Missing declaration cell"
    let some piece := blockPiece? decl | throw "Malformed declaration syntax"
    return (id,piece)

/-- Export uses the actual graph in declaration order, not a copy of the
original file. Reordering a declaration reorders its source; changing
a token changes spelling at that location. -/
def exportBytes (doc : Document) : Except String (List UInt8) := do
  let ps ← documentPieces doc
  return ps.flatMap (·.2.bytes)

/-- Imported source opens as readable code. Its actual syntax trees
remain ordinary collapsible sections; the initial fold is display state,
never part of the source or the saved declaration data. -/
def compilerFileField := cell! "e169ed7868f4472284df0253a4c81a02"
def compilerGraphVersionField := cell! "e169ed7868f4472284df0253a4c81a01"
def compilerModuleField := cell! "e169ed7868f4472284df0253a4c81a03"
def compilerHeaderField := cell! "e169ed7868f4472284df0253a4c81a05"
def compilerSourceOrderField := cell! "e169ed7868f4472284df0253a4c81a04"
def compilerSyntaxField := cell! "e169ed7868f4472284df0253a4c81a07"

/-- The schema's actual root ownership edges, not filenames or
projection choices. The editor may have unrelated ordinary fields too. -/
def compilerRootFields : List CellId :=
  [Kinds.isa, Kinds.entries, compilerGraphVersionField, compilerFileField,
   compilerModuleField, compilerHeaderField, compilerSourceOrderField,
   editableKey, sourceFile]

/-- Unknown/malformed compiler schema markers remain protected rather than
silently falling back to ordinary structure-authoring operations. -/
def compilerGraphMarked (doc : Document) : Bool :=
  (doc.root.bind (·.field? compilerGraphVersionField)).isSome

def compilerGraphVersion? (doc : Document) : Option String :=
  (doc.root.bind (·.field? compilerGraphVersionField)).bind Value.text?

def isAuthoritative (doc : Document) : Bool :=
  compilerGraphVersion? doc == some "Lean4.34/EditorSyntax1" ||
    compilerGraphVersion? doc == some "Lean4.34/EditorSyntax2"

def sourcePath? (doc : Document) : Option String :=
  let root := doc.root
  ((root.bind (·.field? sourceFile)).bind Value.text?).orElse fun _ =>
    (root.bind (·.field? compilerFileField)).bind Value.text?

def importProblem? (doc : Document) : Option String :=
  (doc.root.bind (·.field? sourceImportProblem)).bind Value.text?

/-- File actions know the stored graph kind, not just its extension.
Even an older authoritative document without the source label must not
be saved over ordinary Lean source. Unknown compiler schemas also remain
GID documents rather than silently becoming text. -/
def savePathProblem? (doc : Document) (path : String) : Option String :=
  if doc.root.any (fun r => (r.field? compilerGraphVersionField).isSome) then
    if path.endsWith ".lean.gid" then none
    else some "Save the authoritative Lean graph as .lean.gid, not ordinary .lean source"
  else if (sourcePath? doc).isSome && !path.endsWith ".gid" then
    some "Save the Lean graph to a .gid file, not ordinary source"
  else none

/-- A complete active owner walk, not an authorization inferred from a
    label or from source text. This is a UI guard, not a replacement for
    the compiler's source-plan/seal/grammar checks.
    Retired definitions are absent from active entries. A duplicate or
    malformed occurrence is rejected instead of choosing the first. -/
private partial def activeAnchorPaths (anchor : CellId) (path : Path) (v : Value) :
    Option (List Path) := do
  if v.kind? == some leaf then
    let .cell id ← v.field? anchorKey | none
    let _ ← v.field? spelling
    return if id == anchor then [path ++ [.key spelling]] else []
  else if v.kind? == some node then
    let .list parts ← v.field? children | none
    let paths ← parts.toList.mapM fun (pos,piece) =>
      activeAnchorPaths anchor (path ++ [.key children,.element pos]) piece
    return paths.flatten
  else none

private def editableIds? (root : Value) : Option (List CellId) := do
  match ← root.field? editableKey with
  | .cell c => some [c]
  | .list xs => xs.toList.mapM fun (_,v) => match v with
    | .cell c => some c
    | _ => none
  | _ => none

private def editableMode (doc : Document) (anchor : CellId) : Bool :=
  let mode : Option Unit := do
    let definition ← doc.definition? anchor
    let .list xs ← definition.field? modeKey | none
    match xs.toList.map Prod.snd with
    | [v] => guard (v.text?.any fun s => s == "natural" || s == "scientific")
    | [v,n,sealValue] =>
      guard (v.text? == some "identifier" && (n.text?.bind String.toNat?).isSome &&
        (sealValue.text?.bind String.toNat?).isSome)
    | _ => none
  mode.isSome

def activeEditableSpelling? (doc : Document) (anchor : CellId) : Option Path := do
  guard (isAuthoritative doc)
  let root ← doc.root
  let ids ← editableIds? root
  guard (ids.contains anchor && ids.eraseDups == ids && editableMode doc anchor)
  let .list entries ← root.field? Kinds.entries | none
  let active ← entries.toList.mapM fun (pos,v) => do
    let .cell id := v | none
    let record ← doc.definition? id
    guard (record.kind? == some block)
    let sec ← record.field? syntaxTree
    let .list body ← sec.field? Kinds.sectionBody | none
    let [(first,piece)] := body.toList | none
    let paths ← activeAnchorPaths anchor
      [.key Kinds.entries,.element pos,.follow,.key syntaxTree,.key Kinds.sectionBody,.element first] piece
    return (id,paths)
  let ids := active.map Prod.fst
  guard (ids.eraseDups == ids)
  let [path] := active.flatMap Prod.snd | none
  return path

/-- An owner-scoped read target in an already checked immutable snapshot.
The worker verified the whole source plan. Revalidate its active command
and exact unique local anchor at presentation without rescanning every
command whenever the checked report is drawn. This is not edit authority:
ordinary source text links still use the complete active-anchor guard. -/
def editableSpellingInCommand? (doc : Document) (owner anchor : CellId) : Option Path := do
  guard (isAuthoritative doc)
  let root ← doc.root
  let ids ← editableIds? root
  guard (ids.contains anchor && ids.eraseDups == ids && editableMode doc anchor)
  let .list entries ← root.field? Kinds.entries | none
  let [(pos,_)] := entries.toList.filter (fun (_,v) => v == .cell owner) | none
  let record ← doc.definition? owner
  guard (record.kind? == some block)
  let sec ← record.field? syntaxTree
  let .list body ← sec.field? Kinds.sectionBody | none
  let [(first,piece)] := body.toList | none
  let [path] ← activeAnchorPaths anchor
    [.key Kinds.entries,.element pos,.follow,.key syntaxTree,.key Kinds.sectionBody,.element first] piece | none
  return path

/-- Only a current writable field at one uniquely active source anchor
    is linkable in an authoritative block. The generic case does not
    acquire special source-authoring privileges. -/
def textLinkAllowed (doc : Document) (lib : Library) (link : TextLink) : Bool :=
  link.matches doc lib &&
    match link.address.anchor with
    | some anchor => activeEditableSpelling? doc anchor == some link.path
    | none => !isAuthoritative doc && (doc.at? link.owner).any (fun v => v.kind? != some block)

/-- The full compiler syntax and source-order metadata are present in the
authoritative graph, but start folded in the normal source view. Their
initial folds are not saved metadata. Older imported snapshot documents
retain exactly their original initial folds. This lightweight definition
does not import the native GID compiler or promise browser compilation. -/
def compilerFolds (doc : Document) : List (Path × Bool) :=
  if !isAuthoritative doc then []
  else
    let order : List (Path × Bool) := [([.key compilerSourceOrderField],true)]
    match doc.root.bind (·.field? Kinds.entries) with
    | some (.list entries) =>
      order ++ entries.toList.filterMap fun (pos,v) => do
        let .cell id := v | none
        let record ← doc.definition? id
        let sourceSection ← record.field? syntaxTree
        let .list body ← sourceSection.field? Kinds.sectionBody | none
        let [(first,piece)] := body.toList | none
        guard ((piece.field? compilerSyntaxField).isSome)
        return ([.key Kinds.entries,.element pos,.follow,.key syntaxTree,
          .key Kinds.sectionBody,.element first,.key compilerSyntaxField],true)
    | _ => order

def initialFolds (doc : Document) : List (Path × Bool) :=
  let sourceFolds : List (Path × Bool) :=
    match doc.root.bind (·.field? Kinds.entries) with
    | some (.list entries) => entries.toList.filterMap fun (p,v) => do
      let .cell id := v | none
      let decl ← doc.definition? id
      if decl.kind? != some block then none
      else some ([.key Kinds.entries,.element p,.follow,.key syntaxTree],true)
    | _ => []
  sourceFolds ++ compilerFolds doc

end Progred.LeanData
