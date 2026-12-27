import Progred.Kinds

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

def references := cell! "dada2ca752cf6a5f12eb594deab5afdf"

inductive Piece where
  | leaf (tag : String) (spelling : List UInt8)
  | node (tag : String) (parts : List Piece)
  deriving Inhabited

mutual
def Piece.bytes : Piece → List UInt8
  | .leaf _ bytes => bytes
  | .node _ parts => piecesBytes parts
def piecesBytes : List Piece → List UInt8
  | [] => []
  | p :: rest => p.bytes ++ piecesBytes rest
end

/-- The lossless boundary rejects a candidate whose leaves do not spell
the original source. Parser recovery can reduce structure, not lose bytes. -/
def checked (original : List UInt8) (candidate : Piece) : Piece :=
  if candidate.bytes = original then candidate else .leaf "unparsed" original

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
  | .leaf category bytes =>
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
partial def Piece.decode (v : Value) : Option Piece := do
  let category ← (v.field? tag).bind Value.text?
  if v.kind? == some LeanData.leaf then
    let text ← v.field? spelling
    match text with
    | .blob b => return .leaf category b
    | other => return .leaf category (← other.text?).toUTF8.data.toList
  else if v.kind? == some LeanData.node then
    let some (.list parts) := v.field? children | none
    let pieces ← parts.toList.mapM fun (_, p) => Piece.decode p
    return .node category pieces
  else none

mutual
def Piece.runs : Piece → List (String × String)
  | .leaf category bytes => [(category, String.fromUTF8? ⟨bytes.toArray⟩ |>.getD "�")]
  | .node _ parts => piecesRuns parts
def piecesRuns : List Piece → List (String × String)
  | [] => []
  | p :: rest => p.runs ++ piecesRuns rest
end

/-- A parser tag belongs to the syntax snapshot, not a fresh elaboration. -/
def Piece.category : Piece → String
  | .leaf category _ | .node category _ => category

private def exactToken (word : String) : Piece → Bool
  | .leaf tag bytes => tag == "token" && bytes == word.toUTF8.data.toList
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

/-- A syntax-driven division of a theorem statement. The order is the
parser order: declaration prefix, binder region, conclusion. These are
regions of source, not classified mathematical assumptions. -/
structure TheoremSignature where
  opening : List Piece
  binders : List Piece
  conclusion : List Piece

private def signatureCandidate (statement : List Piece) : Option TheoremSignature := do
  let (opening, signature, suffix) ← cutFirst
    (fun p => p.category == "Lean.Parser.Command.declSig") statement
  let .node _ children := signature | none
  let (binders, result, trailing) ← cutFirst
    (fun p => p.category == "Lean.Parser.Term.typeSpec") children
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
  | .leaf category bytes => category == "trivia" &&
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
  let [.node "Lean.Parser.Term.typeSpec" children] := parts.filter (fun p => !whiteTrivia p) | none
  let [colon, term] := children.filter (fun p => !whiteTrivia p) | none
  guard (exactToken ":" colon)
  return term

def blockPiece? (v : Value) : Option Piece := do
  let syntaxSection ← v.field? syntaxTree
  let some (.list parts) := syntaxSection.field? Kinds.sectionBody | none
  let [(_,p)] := parts.toList | none
  Piece.decode p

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
def compilerGraphVersionField := cell! "e169ed7868f4472284df0253a4c81a01"
def compilerSourceOrderField := cell! "e169ed7868f4472284df0253a4c81a04"
def compilerSyntaxField := cell! "e169ed7868f4472284df0253a4c81a07"

def compilerGraphVersion? (doc : Document) : Option String :=
  (doc.root.bind (·.field? compilerGraphVersionField)).bind Value.text?

def isAuthoritative (doc : Document) : Bool :=
  compilerGraphVersion? doc == some "Lean4.34/EditorSyntax1"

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
