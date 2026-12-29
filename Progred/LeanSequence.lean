import Progred.LeanData

/-! Lossless semantic reading regions over actual captured Lean parser
pieces. These partition existing graph-owned values; no new parser,
source tree, or language is introduced. Unknown/ambiguous forms keep the
ordinary source projection. -/
namespace Progred.LeanSequence
open LeanData

def white (p : Piece) : Bool :=
  p.category == "trivia" && (String.fromUTF8? ⟨p.bytes.toArray⟩).any
    (fun s => s.toList.all Char.isWhitespace)

private def token (p : Piece) (s : String) : Bool :=
  p.category == "token" && p.bytes == s.toUTF8.data.toList

private def visible (ps : List Piece) : List Piece := ps.filter (!white ·)

private def splitFirst (ps : List Piece) (pred : Piece → Bool) :
    Option (List Piece × Piece × List Piece) := do
  let before := ps.takeWhile (!pred ·)
  let p :: after := ps.drop before.length | none
  return (before,p,after)

/-- Inline headings, responsive bindings and actual nested regions. Flow
means same-level continuation (for example a pattern-let's success path),
not a new semantic effect or a nested indentation invented from text. -/
inductive Role where | inline_ | binding | nested | flow
  deriving DecidableEq, Inhabited

structure Region where
  role : Role
  parts : List Piece

def bytes (rs : List Region) : List UInt8 :=
  rs.flatMap (fun r => piecesBytes r.parts)

/-- Byte spelling, parser leaf tag and full original graph provenance.
    A semantic plan may rearrange *layout*, never these ordered leaves. -/
abbrev OriginLeaf := String × List UInt8 × Option LeanData.LeafOrigin

mutual
def pieceLeaves : Piece → List OriginLeaf
  | .leaf tag raw origin => [(tag,raw,origin)]
  | .node _ ps => piecesLeaves ps
def piecesLeaves : List Piece → List OriginLeaf
  | [] => []
  | p::ps => pieceLeaves p ++ piecesLeaves ps
end

def regionLeaves (rs : List Region) : List OriginLeaf :=
  rs.flatMap (fun r => piecesLeaves r.parts)

set_option synthInstance.maxSize 512 in
def checked (original : List Piece) (rs : List Region) : Option (List Region) :=
  if bytes rs = piecesBytes original ∧ regionLeaves rs = piecesLeaves original then some rs else none

theorem checked_exact (original : List Piece) (rs result : List Region)
    (h : checked original rs = some result) :
    bytes result = piecesBytes original ∧ regionLeaves result = piecesLeaves original := by
  unfold checked at h
  split at h
  · injection h with he
    cases he
    assumption
  · contradiction

theorem checked_option_exact (original : List Piece) (candidate : Option (List Region))
    (rs : List Region) (h : candidate.bind (checked original) = some rs) :
    bytes rs = piecesBytes original ∧ regionLeaves rs = piecesLeaves original := by
  cases candidate with
  | none => simp at h
  | some plan => exact checked_exact original plan rs h

private def regions (p : Piece) (r : List Region) : Option (List Region) :=
  checked [p] r

/-- The actual top-level definition signature can be read as an opening,
ordered binders and unchanged suffix (return type and := if present).
Comments at a reflow boundary are deliberately not inferred. -/
private def telescopeCandidate (signature : List Piece) : Option (List Region) := do
  let (opening,sig,suffix) ← splitFirst signature (fun p =>
    ["Lean.Parser.Command.declSig","Lean.Parser.Command.optDeclSig"].contains p.category)
  let .node _ parts := sig | none
  -- The actual null binder list must be the first non-trivia child.
  let (leading,binder,trailing) ← splitFirst parts (!white ·)
  let bindings ← LeanData.signatureBinderNodes? [binder]
  let binderParts := match binder with | .node _ ps => ps | _ => []
  guard (!bindings.isEmpty && leading.all white)
  -- Retain all original whitespace, type and assignment tokens.
  return [⟨.inline_,opening++leading⟩,
      ⟨.flow,binderParts⟩,⟨.inline_,trailing++suffix⟩]

def telescope? (signature : List Piece) : Option (List Region) :=
  (telescopeCandidate signature).bind (checked signature)

theorem telescope_exact (signature : List Piece) (rs : List Region)
    (h : telescope? signature = some rs) :
    bytes rs = piecesBytes signature ∧ regionLeaves rs = piecesLeaves signature :=
  checked_option_exact signature _ rs h

/-- A simple function body has one exact parser term under declValSimple.
Outer command suffixes, trailing comments or recovered nodes use raw
reading, rather than losing trivia or guessing a term boundary. -/
private def bodyCandidate (body : List Piece) : Option (List Region) := do
  let (lead,wrapper,trail) ← splitFirst body (·.category == "Lean.Parser.Command.declValSimple")
  let .node _ parts := wrapper | none
  let (before,term,after) ← splitFirst parts (!white ·)
  guard (after.all white && before.all white && lead.all white &&
    trail.all (fun c => c.category == "trivia"))
  return [⟨.inline_,lead++before⟩,⟨.flow,[term]⟩,⟨.inline_,after++trail⟩]

def body? (body : List Piece) : Option (List Region) :=
  (bodyCandidate body).bind (checked body)

theorem body_exact (body : List Piece) (rs : List Region)
    (h : body? body = some rs) :
    bytes rs = piecesBytes body ∧ regionLeaves rs = piecesLeaves body :=
  checked_option_exact body _ rs h

private def bindWrappers : List String :=
  ["Lean.Parser.Term.letDecl","Lean.Parser.Term.letIdDecl",
    "Lean.Parser.Term.doLet","Lean.Parser.Term.doLetArrow",
    "Lean.Parser.Term.doIdDecl","Lean.Parser.Term.doPatDecl"]

private def flattenBinding : Nat → List Piece → List Piece
  | 0, ps => ps
  | n+1, ps => ps.flatMap fun p =>
    match p with
    | .node tag children =>
      if bindWrappers.contains tag then flattenBinding n children else [p]
    | _ => [p]

/-- A binding may be stacked precisely at its genuine direct := or ←
separator, never by searching a nested expression or its text. -/
private def bindingCandidate (ps : List Piece) : Option (List Region) := do
  let flat := flattenBinding 5 ps
  let (left,op,right) ← splitFirst flat (fun p => token p ":=" || token p "←")
  let rhs := visible right
  guard (!left.isEmpty && !rhs.isEmpty && (rhs.length == 1 ||
    (rhs.length == 2 && rhs.getLast?.any (fun p => token p ";" || token p "in"))))
  return [⟨.inline_,left++[op]⟩,⟨.flow,right⟩]

def binding? (ps : List Piece) : Option (List Region) :=
  (bindingCandidate ps).bind (checked ps)

theorem binding_exact (ps : List Piece) (rs : List Region)
    (h : binding? ps = some rs) :
    bytes rs = piecesBytes ps ∧ regionLeaves rs = piecesLeaves ps :=
  checked_option_exact ps _ rs h

/-- The binder precedes exactly one actual let body, including the
optional genuine semicolon/in separator. Whitespace-only boundaries or
explicit separator tokens permit reflow; ambiguous comments stay raw. -/
def letPlan? (p : Piece) : Option (List Region) := do
  let .node "Lean.Parser.Term.let" ps := p | none
  let (lead,decl,after) ← splitFirst ps (·.category == "Lean.Parser.Term.letDecl")
  let [intro] := visible lead | none
  guard (token intro "let")
  let (gap,body,tail) ← splitFirst after (fun x => !white x && !token x ";" && !token x "in")
  guard (tail.all white && body.category != "trivia")
  let head := lead++[decl]++gap
  regions p [⟨.binding,head⟩,⟨.flow,[body]⟩,⟨.inline_,tail⟩]

/-- Actual do syntax has a direct indentation sequence. Bracket/unknown
forms still use the original syntax rendering. -/
def doPlan? (p : Piece) : Option (List Region) := do
  let .node "Lean.Parser.Term.do" ps := p | none
  let (head,body,tail) ← splitFirst ps (·.category == "Lean.Parser.Term.doSeqIndent")
  let [intro] := visible head | none
  guard (token intro "do" && tail.all white)
  regions p [⟨.inline_,head⟩,⟨.nested,[body]⟩,⟨.inline_,tail⟩]

/-- An ordinary application whose final genuine argument is an indented
do term, e.g. Id.run do. Preserve its actual function/argument prefix;
there is no string match on names like Id.run or inferred application. -/
def applicationDo? (p : Piece) : Option (List Region) := do
  let .node "Lean.Parser.Term.app" ps := p | none
  let (head,args,tail) ← splitFirst ps (·.category == "null")
  let .node "null" children := args | none
  let (prior,term,rest) ← splitFirst children (·.category == "Lean.Parser.Term.do")
  guard (!(visible head).isEmpty && rest.all white && tail.all white)
  let [intro,inner,finish] ← doPlan? term | none
  regions p [⟨.inline_,head++prior++intro.parts⟩,inner,
    ⟨.inline_,finish.parts++rest++tail⟩]

/-- Both the ordinary do term and its final-argument application share the
same actual heading/body structure in declaration and nested layouts. -/
def headedDo? (p : Piece) : Option (List Region) := doPlan? p <|> applicationDo? p

/-- A doExpr is the parser's ordinary expression statement wrapper.
Only a genuine single child can inherit its semantic reading. -/
def expressionItem? (p : Piece) : Option (List Region) := do
  let .node "Lean.Parser.Term.doExpr" ps := p | none
  let (before,child,after) ← splitFirst ps (!white ·)
  guard (after.all white && child.category != "trivia")
  regions p [⟨.inline_,before⟩,⟨.flow,[child]⟩,⟨.inline_,after⟩]

/-- The actual parser's sequence list: item nodes and exact gaps, including
comments. White gaps may disappear visually, but are still in the plan. -/
def items? (p : Piece) : Option (List Region) := do
  let .node "Lean.Parser.Term.doSeqIndent" ps := p | none
  let (before,wrapper,after) ← splitFirst ps (!white ·)
  let .node "null" children := wrapper | none
  guard (after.all white && children.any (·.category == "Lean.Parser.Term.doSeqItem") &&
    children.all (fun c => ["trivia","Lean.Parser.Term.doSeqItem"].contains c.category))
  regions p ([⟨.inline_,before⟩] ++ children.map (fun c =>
    ⟨if c.category == "trivia" then .inline_ else .flow,[c]⟩) ++ [⟨.inline_,after⟩])

def item? (p : Piece) : Option (List Region) := do
  let .node "Lean.Parser.Term.doSeqItem" ps := p | none
  let (before,child,after) ← splitFirst ps (!white ·)
  guard (after.all white && child.category != "trivia")
  regions p [⟨.inline_,before⟩,⟨.flow,[child]⟩,⟨.inline_,after⟩]

private def seq (p : Piece) : Bool := p.category == "Lean.Parser.Term.doSeqIndent"

private def elseParts (p : Piece) : List Piece :=
  match p with
  | .node "null" ps =>
    match visible ps with
    | [otherwise,body] => if token otherwise "else" && seq body then ps else [p]
    | _ => [p]
  | _ => [p]

/-- Genuine branch children of known do controls, with their actual
keyword headings. The optional parser else wrapper is only unwrapped if
it contains precisely the else token and one sequence. -/
def control? (p : Piece) : Option (List Region) := do
  let .node tag ps := p | none
  guard (["Lean.Parser.Term.doIf","Lean.Parser.Term.doFor",
    "Lean.Parser.Term.doUnless","Lean.Parser.Term.doWhile"].contains tag)
  let flat := ps.flatMap elseParts
  guard (flat.any seq)
  let mut rs : List Region := []
  let mut pending : List Piece := []
  for c in flat do
    if seq c then
      rs := rs ++ [⟨.inline_,pending⟩,⟨.nested,[c]⟩]
      pending := []
    else pending := pending ++ [c]
  regions p (rs++[⟨.inline_,pending⟩])

/-- A pattern-let failure has its own branch and a real same-level
continuation. The parser encodes that continuation in a null wrapper,
not a sibling after the whole let node. Neither branch is guessed. -/
def letElse? (p : Piece) : Option (List Region) := do
  let .node "Lean.Parser.Term.doLetElse" ps := p | none
  let (head,failure,after) ← splitFirst ps seq
  guard ((visible head).getLast?.any (fun c => token c "|"))
  let (gap,continuation,tail) ← splitFirst after (!white ·)
  let .node "null" success := continuation | none
  let [body] := visible success | none
  guard (seq body && tail.all white)
  regions p [⟨.inline_,head⟩,⟨.nested,[failure]⟩,⟨.inline_,gap⟩,
    ⟨.flow,success⟩,⟨.inline_,tail⟩]

/-- Monadic pattern binds use the same failure/continuation structure,
but place the optional failure region under doPatDecl's actual null child.
Only that recognized wrapper is expanded. -/
def arrowElse? (p : Piece) : Option (List Region) := do
  let .node "Lean.Parser.Term.doLetArrow" ps := p | none
  let (lead,decl,tail) ← splitFirst ps (·.category == "Lean.Parser.Term.doPatDecl")
  let .node _ children := decl | none
  let (binding,optional,suffix) ← splitFirst children (·.category == "null")
  let .node "null" parts := optional | none
  guard (tail.all white && suffix.all white)
  let (head,failure,after) ← splitFirst parts seq
  guard ((visible head).getLast?.any (fun c => token c "|"))
  let (gap,continuation,rest) ← splitFirst after (!white ·)
  let .node "null" success := continuation | none
  let [body] := visible success | none
  guard (seq body && rest.all white)
  regions p [⟨.inline_,lead++binding++head⟩,⟨.nested,[failure]⟩,⟨.inline_,gap⟩,
    ⟨.flow,success⟩,⟨.inline_,rest++suffix++tail⟩]

/-- One semantic plan, selected solely by recognized parser structure.
    The final byte guard gives callers a uniform kernel-checked law. -/
private def planCandidate (p : Piece) : Option (List Region) :=
  letPlan? p <|> headedDo? p <|> items? p <|> item? p <|> expressionItem? p <|> control? p <|> letElse? p <|> arrowElse? p

def plan? (p : Piece) : Option (List Region) :=
  (planCandidate p).bind (checked [p])

/-- Every successful semantic plan retains every exact source byte,
    as well as each original leaf's actual graph path and stable anchor. -/
theorem plan_exact (p : Piece) (rs : List Region)
    (h : plan? p = some rs) : bytes rs = p.bytes ∧ regionLeaves rs = pieceLeaves p := by
  unfold plan? at h
  cases hp : planCandidate p with
  | none => simp [hp] at h
  | some candidate =>
    have exactness := checked_exact [p] candidate rs (by simpa [hp] using h)
    simpa [piecesBytes,piecesLeaves] using exactness

/-! Proof reading uses original parser regions, not a second tactic parser.
    An unknown tactic is an ordinary raw child. The syntax-only plan says
    nothing about execution, subgoal count or proof validity. -/

private def proofQuiet (p : Piece) : Bool :=
  white p || (match p with | .node "null" [] => true | _ => false)

private def proofVisible (ps : List Piece) : List Piece :=
  ps.filter (!proofQuiet ·)

private def proofClean (ps : List Piece) : Bool :=
  (readingPiecesRuns ps).all fun r =>
    r.tag != "comment" && (r.tag != "trivia" || r.spelling.toList.all Char.isWhitespace)

private def tacticSequence (p : Piece) : Bool :=
  p.category == "Lean.Parser.Tactic.tacticSeq"

private def tacticIndented (p : Piece) : Bool :=
  p.category == "Lean.Parser.Tactic.tacticSeq1Indented"

/-- Retain every direct parser item. In particular the actual <;> node
    is a single child, not two independently executed tactics. Delimited,
    recovered, comment-separated and other unsupported sequences are raw. -/
private def tacticItemsCandidate (p : Piece) : Option (List Region) := do
  let .node tag ps := p | none
  let (before,child,after) ← splitFirst ps (!proofQuiet ·)
  guard (after.all proofQuiet)
  if tag == "Lean.Parser.Tactic.tacticSeq" then
    guard (tacticIndented child)
    return [⟨.inline_,before⟩,⟨.flow,[child]⟩,⟨.inline_,after⟩]
  else if tag == "Lean.Parser.Tactic.tacticSeq1Indented" then
    let .node "null" items := child | none
    let actual := proofVisible items
    guard (!actual.isEmpty && actual.all (fun item =>
      match item with
      | .node k _ => k != "null" && !item.bytes.isEmpty
      | _ => false))
    return [⟨.inline_,before⟩] ++ items.map (fun item =>
      ⟨if proofQuiet item then .inline_ else .flow,[item]⟩) ++ [⟨.inline_,after⟩]
  else none

/-- Both levels must be actual supported indented wrappers. Unsupported
    bracketed/comment-separated/recovered sequences retain raw reading. -/
private def supportedTacticSequence (p : Piece) : Bool :=
  match tacticItemsCandidate p with
  | some [_,{ parts := [inner], .. },_] =>
    tacticIndented inner && (tacticItemsCandidate inner).isSome
  | _ => false

/-- The actual captured by token and one genuine tactic sequence. -/
private def proofByCandidate (p : Piece) : Option (List Region) := do
  let .node "Lean.Parser.Term.byTactic" ps := p | none
  let (head,seq,tail) ← splitFirst ps tacticSequence
  let [intro] := proofVisible head | none
  guard (token intro "by" && tail.all proofQuiet && supportedTacticSequence seq)
  return [⟨.inline_,head⟩,⟨.nested,[seq]⟩,⟨.inline_,tail⟩]

private def alternative (p : Piece) : Bool :=
  p.category == "Lean.Parser.Tactic.inductionAlt"

private def alternativeList (p : Piece) : Bool :=
  match p with
  | .node "null" xs => xs.any alternative && xs.all (fun c => proofQuiet c || alternative c)
  | _ => false

private def unwrapAlternatives (p : Piece) : List Piece :=
  match p with
  | .node "null" xs =>
    match proofVisible xs with
    | [a] => if a.category == "Lean.Parser.Tactic.inductionAlts" then xs else [p]
    | _ => [p]
  | _ => [p]

/-- Only a known induction/cases parser alternative wrapper, containing the
    actual "with" token and its genuine ordered nonempty list, is reflowed.
    No cases are invented and optional tactic introductions keep raw reading. -/
private def proofAlternativesCandidate (p : Piece) : Option (List Region) := do
  let .node tag ps := p | none
  guard (["Lean.Parser.Tactic.induction","Lean.Parser.Tactic.cases"].contains tag)
  let flat := ps.flatMap unwrapAlternatives
  let (opening,alts,tail) ← splitFirst flat (·.category == "Lean.Parser.Tactic.inductionAlts")
  let .node _ children := alts | none
  let (before,wrapper,after) ← splitFirst children alternativeList
  let .node "null" items := wrapper | none
  let [withToken] := proofVisible before | none
  guard (token withToken "with" && (after++tail).all proofQuiet &&
    proofClean (opening++before))
  let head := proofVisible opening
  guard (head.head?.any (fun c => token c "induction" || token c "cases"))
  return [⟨.inline_,opening++before⟩,⟨.nested,items⟩,⟨.inline_,after++tail⟩]

private def unwrapBranch (p : Piece) : List Piece :=
  match p with
  | .node "null" xs =>
    match proofVisible xs with
    | [arrow,seq] => if token arrow "=>" && tacticSequence seq then xs else [p]
    | _ => [p]
  | _ => [p]

private def bulletHeading (ps : List Piece) : Bool :=
  (piecesLeaves ps).any fun leaf =>
    leaf.1 == "token" && (leaf.2.1 == "·".toUTF8.data.toList ||
      leaf.2.1 == ".".toUTF8.data.toList)

/-- A recognized real alternative / case / focused bullet heading and its
    direct tactic sequence. A nested arrow in a term is never searched. -/
private def proofBranchCandidate (p : Piece) : Option (List Region) := do
  let .node tag ps := p | none
  let bullet := ["Lean.cdot","Lean.Parser.Tactic.cdot"].contains tag
  guard (bullet || ["Lean.Parser.Tactic.inductionAlt","Lean.Parser.Tactic.case",
    "Lean.Parser.Tactic.case'"].contains tag)
  let flat := ps.flatMap unwrapBranch
  let (head,seq,tail) ← splitFirst flat tacticSequence
  guard (!(proofVisible head).isEmpty && tail.all proofQuiet && proofClean head && supportedTacticSequence seq)
  guard (if bullet then bulletHeading head else (proofVisible head).getLast?.any (fun a => token a "=>"))
  return [⟨.inline_,head⟩,⟨.nested,[seq]⟩,⟨.inline_,tail⟩]

private def proofTacticCandidate (p : Piece) : Option (List Region) :=
  proofByCandidate p <|> tacticItemsCandidate p <|>
    proofAlternativesCandidate p <|> proofBranchCandidate p

def proofTacticPlan? (p : Piece) : Option (List Region) :=
  (proofTacticCandidate p).bind (checked [p])

theorem proofTactic_exact (p : Piece) (rs : List Region)
    (h : proofTacticPlan? p = some rs) :
    bytes rs = p.bytes ∧ regionLeaves rs = pieceLeaves p := by
  unfold proofTacticPlan? at h
  cases hp : proofTacticCandidate p with
  | none => simp [hp] at h
  | some candidate =>
    have exactness := checked_exact [p] candidate rs (by simpa [hp] using h)
    simpa [piecesBytes,piecesLeaves] using exactness

/-- Preserve the direct declaration := and by heading together. Unknown
    proof terms, suffixes or comments retain the previous raw projection. -/
private def proofBodyCandidate (ps : List Piece) : Option (List Region) := do
  let (lead,wrapper,trail) ← splitFirst ps (·.category == "Lean.Parser.Command.declValSimple")
  let .node _ children := wrapper | none
  let (before,term,after) ← splitFirst children (·.category == "Lean.Parser.Term.byTactic")
  let [assign] := proofVisible before | none
  guard (token assign ":=" && lead.all proofQuiet && (after++trail).all proofQuiet)
  let [head,seq,tail] ← proofByCandidate term | none
  return [⟨.inline_,lead++before++head.parts⟩,seq,⟨.inline_,tail.parts++after++trail⟩]

def proofBody? (ps : List Piece) : Option (List Region) :=
  (proofBodyCandidate ps).bind (checked ps)

theorem proofBody_exact (ps : List Piece) (rs : List Region)
    (h : proofBody? ps = some rs) :
    bytes rs = piecesBytes ps ∧ regionLeaves rs = piecesLeaves ps :=
  checked_option_exact ps _ rs h

/-! Responsive reading is a projection of existing parser regions. The
    compact alternative retains the original spelling; a stacked alternative
    may break only at direct, recognized parser-owned boundaries. -/

private def simpBracket (p : Piece) : Bool :=
  match p with
  | .node "null" children =>
    match proofVisible children with
    | [openToken,.node "null" _,closeToken] => token openToken "[" && token closeToken "]"
    | _ => false
  | _ => false

private def simpLemma (p : Piece) : Bool :=
  p.category == "Lean.Parser.Tactic.simpLemma"

/-- Each real lemma keeps its following comma. Whitespace, including the
    trivia following a comma, remains in the original ordered regions. -/
private def simpItems : Nat → List Piece → Option (List Region)
  | 0,_ => none
  | n+1,ps => do
    if let some (before,comma,after) := splitFirst ps (fun p => token p ",") then
      let [lemma] := proofVisible before | none
      guard (simpLemma lemma && !(proofVisible after).isEmpty)
      let rest ← simpItems n after
      return ⟨.nested,before++[comma]⟩ :: rest
    else
      let [lemma] := proofVisible ps | none
      guard (simpLemma lemma)
      return [⟨.nested,ps⟩]

private def simpWrapCandidate (p : Piece) : Option (List Region) := do
  let .node "Lean.Parser.Tactic.simp" ps := p | none
  let (opening,bracket,suffix) ← splitFirst ps simpBracket
  let .node "null" xs := bracket | none
  let (head,args,tail) ← splitFirst xs (fun p =>
    match p with | .node "null" children => children.any simpLemma | _ => false)
  let .node "null" items := args | none
  let [openToken] := proofVisible head | none
  let [closeToken] := proofVisible tail | none
  guard (token openToken "[" && token closeToken "]" && suffix.all proofQuiet &&
    proofClean [p] && (proofVisible opening).head?.any (fun c => token c "simp"))
  let rs ← simpItems 16 items
  guard (rs.length ≥ 2)
  return [⟨.inline_,opening++head⟩] ++ rs ++ [⟨.inline_,tail++suffix⟩]

def simpWrap? (p : Piece) : Option (List Region) :=
  (simpWrapCandidate p).bind (checked [p])

theorem simpWrap_exact (p : Piece) (rs : List Region) (h : simpWrap? p = some rs) :
    bytes rs = p.bytes ∧ regionLeaves rs = pieceLeaves p := by
  unfold simpWrap? at h
  have exactness := checked_option_exact [p] (simpWrapCandidate p) rs h
  simpa [piecesBytes,piecesLeaves] using exactness

/-- A genuine direct binary notation node. Reflow at its original token;
    never reassociate or search for a delimiter inside an operand. -/
private def binaryWrapCandidate (p : Piece) : Option (List Region) := do
  let .node tag ps := p | none
  let op ← if tag == "«term_∧_»" then some "∧"
    else if tag == "«term_∈_»" then some "∈"
    else if tag == "«term_=_»" then some "="
    else none
  let (before,sep,after) ← splitFirst ps (fun c => token c op)
  let [_] := proofVisible before | none
  let [_] := proofVisible after | none
  guard (proofClean ps)
  return [⟨.flow,before⟩,⟨.inline_,[sep]⟩,⟨.nested,after⟩]

/-- Actual forall node with direct comma, never a search through its body. -/
private def forallWrapCandidate (p : Piece) : Option (List Region) := do
  let .node tag ps := p | none
  guard (["Lean.Parser.Term.forall","Lean.Parser.Term.«forall»"].contains tag)
  let (before,sep,after) ← splitFirst ps (fun c => token c ",")
  let [_] := proofVisible after | none
  guard ((proofVisible before).head?.any (fun c => token c "∀" || token c "forall") &&
    proofClean ps)
  return [⟨.inline_,before++[sep]⟩,⟨.nested,after⟩]

/-- Actual application head and ordered argument list. Keep each original
    argument intact; do not fragment a long indivisible name or literal. -/
private def appWrapCandidate (p : Piece) : Option (List Region) := do
  let .node "Lean.Parser.Term.app" ps := p | none
  let (head,args,tail) ← splitFirst ps (·.category == "null")
  let [_] := proofVisible head | none
  let .node "null" children := args | none
  let actual := proofVisible children
  guard (!actual.isEmpty && actual.length ≤ 16 && tail.all proofQuiet && proofClean ps)
  return [⟨.flow,head⟩] ++ children.map (fun c =>
    ⟨if proofQuiet c then .inline_ else .nested,[c]⟩) ++ [⟨.inline_,tail⟩]

/-- Direct parser projection: the receiver stays whole and its original
    dot and field travel together. No qualification/name string is split. -/
private def projectionWrapCandidate (p : Piece) : Option (List Region) := do
  let .node "Lean.Parser.Term.proj" ps := p | none
  let (before,dot,after) ← splitFirst ps (fun c => token c ".")
  let [_] := proofVisible before | none
  let [field] := proofVisible after | none
  guard (!field.bytes.isEmpty && proofClean ps)
  return [⟨.flow,before⟩,⟨.nested,dot::after⟩]

private def openParen (p : Piece) : Bool :=
  if token p "(" then true else
    match p with
    | .node "Lean.Parser.Term.hygienicLParen" ps =>
      match proofVisible ps with | [c] => token c "(" | _ => false
    | _ => false

/-- The actual parser-owned parenthesized term retains both delimiters
    and its single enclosed term; its grouping is never reconstructed. -/
private def parenWrapCandidate (p : Piece) : Option (List Region) := do
  let .node "Lean.Parser.Term.paren" ps := p | none
  let (leading,opening,rest) ← splitFirst ps (!proofQuiet ·)
  guard (openParen opening)
  let (before,closing,tail) ← splitFirst rest (fun c => token c ")")
  let [_] := proofVisible before | none
  guard (tail.all proofQuiet && proofClean ps)
  return [⟨.inline_,leading++[opening]⟩,⟨.nested,before⟩,⟨.inline_,closing::tail⟩]

private def termWrapCandidate (p : Piece) : Option (List Region) :=
  binaryWrapCandidate p <|> forallWrapCandidate p <|> appWrapCandidate p <|>
    projectionWrapCandidate p <|> parenWrapCandidate p

def termWrap? (p : Piece) : Option (List Region) :=
  (termWrapCandidate p).bind (checked [p])

theorem termWrap_exact (p : Piece) (rs : List Region) (h : termWrap? p = some rs) :
    bytes rs = p.bytes ∧ regionLeaves rs = pieceLeaves p := by
  unfold termWrap? at h
  have exactness := checked_option_exact [p] (termWrapCandidate p) rs h
  simpa [piecesBytes,piecesLeaves] using exactness

end Progred.LeanSequence
