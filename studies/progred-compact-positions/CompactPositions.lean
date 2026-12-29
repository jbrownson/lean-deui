import Progred.GidText.Selective

/-! Optional existing-grammar transport experiment. An omitted position is
not an absent identity: the existing reader restores the exact canonical
spread. Noncanonical lists always retain every written position. -/
namespace Progred.GidText.CompactPositions
open Progred

def canonical (items : List (Position × Syn)) : Bool :=
  decide (items.map Prod.fst = Position.spread items.length)

theorem canonical_exact (items : List (Position × Syn)) :
    canonical items = true → items.map Prod.fst = Position.spread items.length := by
  simp [canonical]

-- The existing reader's 'positioned' already reconstructs exactly
-- this sequence; the experiment additionally performs a whole-document
-- checked inverse below. The universal File.read_pieces extension is
-- a separate promotion gate (the current proof assumes explicit positions).

mutual
def synPieces : Syn → List Piece
  | .ref r => [.tok r.tok]
  | .blob b => [.tok (.blob b)]
  | .text s => [.tok (.text s)]
  | .list items =>
    .tok .lbracket :: itemPieces (canonical items) items ++ closing items.isEmpty 0 .rbracket
  | .record fields =>
    .tok .lbrace :: fieldPieces fields ++ closing fields.isEmpty 0 .rbrace

def itemPieces (implicitPositions : Bool) : List (Position × Syn) → List Piece
  | [] => []
  | (p,v)::rest =>
    [.line 0] ++ (if implicitPositions then [] else [.tok (.blob p.val), .tok .colon, .space]) ++
      synPieces v ++ [.tok .comma] ++ itemPieces implicitPositions rest

def fieldPieces : List (Ref × Syn) → List Piece
  | [] => []
  | (r,v)::rest =>
    [.line 0,.tok r.tok,.tok .colon,.space] ++ synPieces v ++ [.tok .comma] ++ fieldPieces rest
end

private def zeroIndent : Piece → Piece
  | .line _ => .line 0
  | p => p

def filePieces (f : File) : List Piece :=
  [.tok .lbrace,.line 0,.tok (.text "binders"),.tok .colon,.space,.tok .lbrace] ++
    (bindersPieces f.binders).map zeroIndent ++
    [.line 0,.tok .rbrace,.tok .comma,.line 0,.tok (.text "cells"),.tok .colon,.space,.tok .lbrace] ++
    fieldPieces f.cells ++ [.line 0,.tok .rbrace,.tok .comma] ++
    (match f.root with
      | none => []
      | some r => [.line 0,.tok (.text "root"),.tok .colon,.space] ++ synPieces r ++ [.tok .comma]) ++
    [.line 0,.tok .rbrace,.line 0]

-- Count exact positions which must remain explicit.
mutual
def noncanonicalPositions : Syn → Nat
  | .list items => (if canonical items then 0 else items.length) + itemCount items
  | .record fields => fieldCount fields
  | _ => 0
def itemCount : List (Position × Syn) → Nat
  | [] => 0
  | (_,v)::rest => noncanonicalPositions v + itemCount rest
def fieldCount : List (Ref × Syn) → Nat
  | [] => 0
  | (_,v)::rest => noncanonicalPositions v + fieldCount rest
end

def retainedPositions (d : Document) : Nat :=
  let f := File.ofIds d
  fieldCount f.cells + (f.root.map noncanonicalPositions).getD 0

/-- Raw experiment only, not the production Save path. -/
def writeCandidate (d : Document) : String :=
  String.ofList (spell (filePieces (File.withNames d d.cells.toList (aliases d 12))))

/-- Strict graph equality boundary. The original reader is the authority,
and no new storage schema is introduced. Reject rather than silently
repair, normalize, discard or generate identities. This check is inclusive
of unreferenced/retired cells and all existing list positions. -/
def writeChecked (d : Document) : Except String String := do
  let s := writeCandidate d
  let restored ← load [] s
  unless equal restored.root d.root && restored.cells.toList == d.cells.toList do
    throw "Implicit-position candidate changed the graph"
  return s

end Progred.GidText.CompactPositions
