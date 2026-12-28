import Progred.LeanData

/-! The compiler-free intent and actual graph operation behind a focused
    equation reorder. Only two genuine immediate parser alternatives move;
    no text-line move, copied source, or synthetic parser node. -/
namespace Progred.LeanEquationEdit
open Progred

structure Request where
  owner : CellId
  left : CellId
  right : CellId
  revision : Nat
  deriving DecidableEq, Inhabited

structure Choice where
  listPath : TreePath
  leftPos : Position
  rightPos : Position
  left : CellId
  right : CellId
  leftText : String
  rightText : String
  index : Nat

private def category? (v : Value) : Option String :=
  if v.kind? == some LeanData.node || v.kind? == some LeanData.leaf then
    (v.field? LeanData.tag).bind Value.text? else none

private def childList? (v : Value) : Option Elements := do
  let .list xs ← v.field? LeanData.children | none
  some xs

private def onlyChild? (v : Value) (path : TreePath) (names : List String) : Option (Value × TreePath) := do
  let xs ← childList? v
  let [(p,x)] := xs.toList.filter (fun (_,x) => (category? x).any names.contains) | none
  return (x,path ++ [.key LeanData.children,.element p])

private def rootPiece? (record : Value) : Option (Value × TreePath) := do
  let sec ← record.field? LeanData.syntaxTree
  let .list body ← sec.field? Kinds.sectionBody | none
  let [(p,v)] := body.toList | none
  return (v,[.key LeanData.syntaxTree,.key Kinds.sectionBody,.element p])

private def white (p : LeanData.Piece) : Bool :=
  (String.fromUTF8? ⟨p.bytes.toArray⟩).any (fun s => s.toList.all Char.isWhitespace)

private def plainGap (item : LeanData.EquationItem) : Bool :=
  match item with | .trivia p => white p | .clause _ => true

private partial def firstAnchor? (v : Value) : Option CellId := do
  if v.kind? == some LeanData.leaf then
    let .cell c ← v.field? LeanData.anchorKey | none
    return c
  else
    let xs ← childList? v
    xs.toList.findSome? (fun (_,x) => firstAnchor? x)

private def brief (v : Value) : Option String := do
  let p ← LeanData.Piece.decode v []
  let s ← String.fromUTF8? ⟨p.bytes.toArray⟩
  return ((s.trimAscii.toString.splitOn "\n").headD "").take 92 |>.toString

/-- Find only the existing top-level equation-list occurrence. A nested
    match belongs to the RHS of its own alternative; do not descend into
    it. Comments between alternatives are outside the safe whitespace-only
    ownership subset and explicitly unavailable here. -/
private def choices? (record : Value) : Option (List Choice) := do
  let piece ← LeanData.blockPiece? record
  let eq ← LeanData.equationDeclaration? piece
  guard (eq.equations.all plainGap)
  let (root,path) ← rootPiece? record
  let (body,path) ← if category? root == some "Lean.Parser.Command.declaration" then
      onlyChild? root path ["Lean.Parser.Command.definition","Lean.Parser.Command.theorem",
        "Lean.Parser.Command.abbrev","Lean.Parser.Command.opaque"]
    else some (root,path)
  let (body,path) ← onlyChild? body path ["Lean.Parser.Command.declValEqns"]
  let (body,path) ← onlyChild? body path ["Lean.Parser.Term.matchAltsWhereDecls"]
  let (body,path) ← onlyChild? body path ["Lean.Parser.Term.matchAlts"]
  let (body,path) ← onlyChild? body path ["null"]
  let xs ← childList? body
  let alts := xs.toList.filter (fun (_,v) => category? v == some "Lean.Parser.Term.matchAlt")
  guard (alts.length ≥ 2 && alts.length ≤ 32)
  let listPath : TreePath := path ++ [.key LeanData.children]
  (alts.zip alts.tail).zipIdx.mapM fun (((a,v),(b,w)),i) => do
    return ⟨listPath,a,b,← firstAnchor? v,← firstAnchor? w,← brief v,← brief w,i⟩

def choices (record : Value) : List Choice := (choices? record).getD []

def findChoice (record : Value) (left right : CellId) : Option Choice :=
  (choices record).find? (fun c => c.left == left && c.right == right)

/-- Exactly the two old graph values exchange their existing list slots.
    The complete old values (including nested positions, source anchors and
    bytes) travel together; every other value is kept in place. -/
def swapValues (record : Value) (choice : Choice) : Option Value := do
  guard (choice.leftPos != choice.rightPos)
  let .list old ← record.at? choice.listPath | none
  let a ← old.get? choice.leftPos
  let b ← old.get? choice.rightPos
  let swapped := (old.set choice.leftPos trivial b).set choice.rightPos trivial a
  record.set choice.listPath (.list swapped)

def swapped? (record : Value) (left right : CellId) : Option Value := do
  let choice ← findChoice record left right
  swapValues record choice

end Progred.LeanEquationEdit
