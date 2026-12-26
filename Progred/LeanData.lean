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
def initialFolds (doc : Document) : List (Path × Bool) :=
  match doc.root.bind (·.field? Kinds.entries) with
  | some (.list entries) => entries.toList.filterMap fun (p,v) => do
    let .cell id := v | none
    let decl ← doc.definition? id
    if decl.kind? != some block then none
    else some ([.key Kinds.entries,.element p,.follow,.key syntaxTree],true)
  | _ => []

end Progred.LeanData
