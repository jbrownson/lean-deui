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

/-- The user's new equation is text only until the actual Lean parser has
    accepted precisely one new clause in its real scope. -/
inductive DraftKind where
  | equation | term
  deriving DecidableEq, Inhabited

structure InsertRequest where
  owner : CellId
  target : CellId
  text : String
  revision : Nat
  kind : DraftKind := .equation
  deriving DecidableEq, Inhabited

inductive Operation where
  | swap (request : Request)
  | insert (request : InsertRequest)
  deriving DecidableEq, Inhabited

def Operation.owner : Operation → CellId
  | .swap r => r.owner
  | .insert r => r.owner

def Operation.revision : Operation → Nat
  | .swap r => r.revision
  | .insert r => r.revision

/-- An initial one-line source-entry affordance. This checks only size and
    that the user's whole draft starts at a clause bar; actual syntax and
    scope are exclusively the trusted Lean parser's job. -/
def validDraft (s : String) : Bool :=
  s.startsWith "|" && s.utf8ByteSize ≤ 512 && s.length > 1 &&
    !(s.toList.any (fun c => c == '\n' || c == '\r' || c == '\x00'))

def validTermDraft (s : String) : Bool :=
  s.utf8ByteSize ≤ 512 && !s.isEmpty && s.trimAscii.toString == s &&
    !(s.toList.any (fun c => c == '\n' || c == '\r' || c == '\x00'))

-- This is only a conservative single-ordinary-quoted-token shape check.
-- Lean's actual parser/decoder validates escapes and the literal constructor.
private def quotedTail : List Char → Bool
  | ['"'] => true
  | '"' :: _ => false
  | '\\' :: _ :: rest => quotedTail rest
  | '\\' :: _ => false
  | _ :: rest => quotedTail rest
  | [] => false

def ordinaryStringDraft (s : String) : Bool :=
  validTermDraft s && match s.toList with
    | '"' :: rest => quotedTail rest
    | _ => false

def validFor (kind : DraftKind) (s : String) : Bool :=
  match kind with | .equation => validDraft s | .term => validTermDraft s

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
private def equationList? (record : Value) : Option (LeanData.EquationDeclaration × TreePath × Elements) := do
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
  return (eq,path ++ [.key LeanData.children],xs)

private def choices? (record : Value) : Option (List Choice) := do
  let (_,listPath,xs) ← equationList? record
  let alts := xs.toList.filter (fun (_,v) => category? v == some "Lean.Parser.Term.matchAlt")
  guard (alts.length ≥ 2 && alts.length ≤ 32)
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

structure InsertionSite where
  listPath : TreePath
  targetPos : Position
  target : CellId
  separator : String
  targetText : String
  index : Nat

private def suffixSpace (bytes : List UInt8) : Option String := do
  let gap := ((bytes.reverse.takeWhile (fun b => b == 32 || b == 9 || b == 10)).reverse)
  guard (!gap.isEmpty && gap.length ≤ 64)
  String.fromUTF8? ⟨gap.toArray⟩

/-- A new case is inserted before a real existing case. Clone the actual
    preceding whitespace as the new separator; old whitespace and every
    original node/list position remain unchanged. For a leading clause,
    ambiguous trailing comment trivia on its signature is not inferred. -/
def insertionSites (record : Value) : List InsertionSite := ((do
  let (eq,listPath,xs) ← equationList? record
  let alts := xs.toList.filter (fun (_,v) => category? v == some "Lean.Parser.Term.matchAlt")
  guard (!alts.isEmpty && alts.length < 32)
  let mut beforeBytes := LeanData.piecesBytes eq.signature
  let mut gaps : Array (Option String) := #[]
  let firstClean := (eq.signature.reverse.takeWhile (fun p => p.category == "trivia")).all white
  for item in eq.equations do
    match item with
    | .trivia p => beforeBytes := beforeBytes ++ p.bytes
    | .clause c =>
      gaps := gaps.push (if gaps.isEmpty && !firstClean then none else suffixSpace beforeBytes)
      beforeBytes := beforeBytes ++ c.bytes
  guard (gaps.size == alts.length)
  return alts.zipIdx.filterMap fun ((p,v),i) => do
    let some separator ← gaps[i]? | none
    return ⟨listPath,p,← firstAnchor? v,separator,← brief v,i⟩) : Option (List InsertionSite)).getD []

def findInsertionSite (record : Value) (target : CellId) : Option InsertionSite :=
  (insertionSites record).find? (·.target == target)

/-- Allocate positions between the preceding slot and the existing target.
    No old key is removed, reassigned or regenerated. Works for new source
    clause/separator values and the metadata's new source anchors. -/
def insertBefore (old : Elements) (target : Position) (new : List Value) : Option Elements := do
  guard ((old.get? target).isSome)
  let preceding := (old.toList.takeWhile (fun (p,_) => p != target)).getLast?.map Prod.fst
  let mut prev := preceding
  let mut items := old
  for v in new do
    let pos := Position.between prev (some target)
    guard ((items.get? pos).isNone && compare pos target == .lt &&
      (prev.all (fun p => compare p pos == .lt)))
    items := items.set pos trivial v
    prev := some pos
  return items

def insertValues (record : Value) (site : InsertionSite) (clause gap : Value) : Option Value := do
  let .list old ← record.at? site.listPath | none
  let added ← insertBefore old site.targetPos [clause,gap]
  record.set site.listPath (.list added)

/-- The actual existing graph occurrence to be replaced. Select ordinary
    value RHS slots, not a line of text or a guessed assignment. -/
structure TermSite where
  path : TreePath
  target : CellId
  category : String
  text : String
  context : String
  literal : Bool := false

private def assignment? (v : Value) : Bool :=
  (category? v == some "token") && (LeanData.Piece.decode v []).any
    (fun p => p.bytes == ":=".toUTF8.data.toList)

private def safeRegion (p : LeanData.Piece) : Bool :=
  p.runs.all fun (tag,text) => tag != "trivia" || text.toList.all Char.isWhitespace

private def ordinaryDefinition (c : String) : Bool :=
  ["Lean.Parser.Command.definition","Lean.Parser.Command.abbrev","Lean.Parser.Command.opaque"].contains c

private def blockedContainer (c : String) : Bool :=
  c.startsWith "Lean.Parser.Tactic." || (c.toLower.splitOn "quot").length > 1 || (c.toLower.splitOn "macro").length > 1

-- Never offer nested literals in quotation, macro, tactic or interpolation
-- containers. Keep existing whole-RHS and let-value behavior unchanged.
def blockedStringContainer (c : String) : Bool :=
  blockedContainer c || (c.toLower.splitOn "interpolat").length > 1

private def rhsSite (v : Value) (path : TreePath) (context : String) : Option TermSite := do
  let xs ← childList? v
  let terms := xs.toList.filter (fun (_,v) => category? v != some "trivia")
  let (_,assign) :: (pos,term) :: _ := terms.dropWhile (fun (_,v) => !assignment? v) | none
  guard (assignment? assign)
  let p ← LeanData.Piece.decode term []
  let text ← String.fromUTF8? ⟨p.bytes.toArray⟩
  guard (validTermDraft text && safeRegion p && !blockedContainer p.category)
  return ⟨path ++ [.key LeanData.children,.element pos],← firstAnchor? term,p.category,text,context,false⟩

private partial def termSitesUnder (v : Value) (path : TreePath) (inBody : Bool) : List TermSite := Id.run do
  let some cat := category? v | return []
  if blockedContainer cat then return []
  let here := if cat == "Lean.Parser.Command.declValSimple" then rhsSite v path "Definition value"
    else if inBody && cat == "Lean.Parser.Term.letIdDecl" then rhsSite v path "Let binding value" else none
  let body := inBody || cat == "Lean.Parser.Command.declValSimple"
  let some xs := childList? v | return here.toList
  return here.toList ++ xs.toList.flatMap (fun (pos,x) =>
    termSitesUnder x (path ++ [.key LeanData.children,.element pos]) body)

-- Lean's actual strLitKind is the parser token node named "str".
-- A graph node is only a candidate; the trusted worker independently
-- checks the stored compiler node and exact source range.
private partial def literalSitesUnder (v : Value) (path : TreePath) : List TermSite := Id.run do
  let some cat := category? v | return []
  if blockedStringContainer cat then return []
  if cat == "str" then
    let site : Option TermSite := do
      let piece ← LeanData.Piece.decode v []
      let text ← String.fromUTF8? ⟨piece.bytes.toArray⟩
      guard (safeRegion piece && ordinaryStringDraft text)
      return ⟨path,← firstAnchor? v,cat,text,"String literal",true⟩
    return site.toList
  let some xs := childList? v | return []
  return xs.toList.flatMap (fun (pos,x) =>
    literalSitesUnder x (path ++ [.key LeanData.children,.element pos]))

def termSites (record : Value) : List TermSite := ((do
  let (root,path) ← rootPiece? record
  let (defn,path) ← if category? root == some "Lean.Parser.Command.declaration" then
    onlyChild? root path ["Lean.Parser.Command.definition","Lean.Parser.Command.abbrev","Lean.Parser.Command.opaque"]
    else some (root,path)
  guard ((category? defn).any ordinaryDefinition)
  let (body,path) ← onlyChild? defn path ["Lean.Parser.Command.declValSimple"]
  let sites := termSitesUnder body path false
  let counts := sites.foldl (fun (m : Std.HashMap CellId Nat) site => m.insert site.target (m.getD site.target 0+1)) {}
  let original := sites.filter (fun site => counts.getD site.target 0 == 1)
  -- For this first narrow extension, only descend an already eligible
  -- ordinary definition RHS. Do not change any existing target identity
  -- (including a whole RHS/let value that is itself a literal).
  let extras := ((do
    let rhs ← rhsSite body path "Definition value"
    let value ← record.at? rhs.path
    return literalSitesUnder value rhs.path
    : Option (List TermSite))).getD []
  let extras := extras.filter (fun site => !(sites.any (·.target == site.target)))
  let addedCounts := extras.foldl (fun (m : Std.HashMap CellId Nat) site =>
    m.insert site.target (m.getD site.target 0+1)) {}
  return original ++ extras.filter (fun site => addedCounts.getD site.target 0 == 1)
    : Option (List TermSite))).getD []

def findTermSite (record : Value) (target : CellId) : Option TermSite :=
  (termSites record).find? (·.target == target)

def targetExists (record : Value) (target : CellId) (kind : DraftKind) : Bool :=
  match kind with
  | .equation => (findInsertionSite record target).isSome
  | .term => (findTermSite record target).isSome

/-- Replace one contiguous run of existing positioned values, without
    moving or allocating any surviving position. Fresh positions are
    inserted before its first item, then the old run alone is erased. -/
def spliceSlots (old : Elements) (removed : List Position) (added : List Value) : Option Elements := do
  let first :: _ := removed | none
  let tail := old.toList.dropWhile (fun (p,_) => p != first)
  guard ((tail.take removed.length).map Prod.fst == removed)
  let result ← insertBefore old first added
  return removed.foldl (fun xs p => xs.erase (fun _ _ _ _ => trivial) p) result

/-- Replace exactly the selected source value, retaining the target slot
    and every other graph position. New syntax owns its own children. -/
def replaceTerm (record : Value) (site : TermSite) (new : Value) : Option Value :=
  record.set site.path new

end Progred.LeanEquationEdit
