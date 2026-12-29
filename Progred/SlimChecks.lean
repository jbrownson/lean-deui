import Progred.Slim
import Progred.Derived.Tree
import Progred.ViewLaws
import Progred.Prelude

/-! Focused regression checks for syntax-directed notation. These check
both operator binding decisions and the actual GID value classification;
Lean elaboration and evaluation continue through Skinny independently. -/

namespace Progred.Slim

private def info (name : String) : Operator := (Operator.ofName name).get!
private def term (name : String) : TermClass := .infix (info name)

#guard infixParens (info "multiply") .left (term "add")
#guard !infixParens (info "add") .right (term "multiply")
#guard !infixParens (info "subtract") .left (term "subtract")
#guard infixParens (info "subtract") .right (term "subtract")
#guard infixParens (info "add") .right (term "add") -- Float addition cannot reassociate
#guard infixParens (info "equals") .left (term "less")
#guard infixParens (info "append") .right (term "append")
#guard !infixParens (info "append") .left (term "append")
#guard infixParens (info "Function") .left (term "Function")
#guard !infixParens (info "Function") .right (term "Function")
#guard applicationParens .application
#guard applicationParens .block
#guard !applicationParens .atom
#guard infixParens (info "equals") .left (.prefix 40) -- `!` can absorb a following comparison
#guard !infixParens (info "multiply") .right (.prefix 75)
#guard prefixParens 75 (term "multiply")
#guard !prefixParens 40 (term "equals")
#guard termClass (Value.f64 (-1.0)) == .prefix 75
#guard termClass (Value.f64 1.0) == .atom
#guard termClass (Value.ofKind Kinds.let_ []) == .block
#guard termClass (Value.ofKind Kinds.lambda []) == .block

private def supplied (name : String) : Builtin.Function := (Builtin.functions.find? (·.name == name)).getD ⟨Kinds.call, "", [], none⟩
private def call (name : String) (args : List Value) : Value :=
  let f := supplied name
  Value.ofKind Kinds.call ((Kinds.function, .cell f.id) :: (f.params.map (·.1)).zip args)

#guard termClass (call "add" [Value.u64 2, Value.u64 3]) == term "add"
#guard termClass (call "if" []) == .block
#guard termClass (call "not" []) == .prefix 40
#guard termClass (call "neg" []) == .prefix 75
#guard termClass (call "range" [Value.u64 10]) == .application
#guard termClass (call "apply" [.cell (supplied "not").id, Value.u64 1]) == .application
#guard termClass (call "apply two" [.cell (supplied "add").id, Value.u64 1, Value.u64 2]) == .application
#guard termClass (call "filter" [.cell (supplied "not").id, call "range" [Value.u64 10]]) == .infix pipeline
#guard termClass (call "filter" [.cell (supplied "not").id, .list .nil]) == .application

private def deepPipeline := call "map" [.cell (supplied "length").id,
  call "filter" [.cell (supplied "not").id, call "range" [Value.u64 10]]]
private def listParam := ((supplied "map").params.getLast?.map (·.1)).getD Kinds.value
#guard ((Derived.callShape 3 deepPipeline).field? listParam).any (fun v => termClass v == .infix pipeline)
private def negMultiply := call "multiply" [Value.f64 (-2.0), Value.f64 3.0]
#guard ((Derived.callShape 3 negMultiply).field? ((supplied "multiply").params.head?.map (·.1) |>.getD Kinds.value)).any
  (fun v => termClass v == .prefix 75)

#guard needsQuotes "half size"
#guard needsQuotes "def"
#guard needsQuotes "2x"
#guard !needsQuotes "Lean.Meta.inferType"
#guard !needsQuotes "ρ₁"

/-- info: 'Progred.Slim.weaker_grouped' depends on axioms: [propext] -/
#guard_msgs in #print axioms weaker_grouped

/-- info: 'Progred.Slim.left_associated' depends on axioms: [propext] -/
#guard_msgs in #print axioms left_associated

/-- info: 'Progred.Slim.right_associated' depends on axioms: [propext] -/
#guard_msgs in #print axioms right_associated

end Progred.Slim

/-- info: 'Progred.ViewLaws.codeGroup_alt_stops' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.ViewLaws.codeGroup_alt_stops

/-- info: 'Progred.ViewLaws.codeApply_alt_stops' depends on axioms: [propext] -/
#guard_msgs in #print axioms Progred.ViewLaws.codeApply_alt_stops

/-- info: 'Progred.ViewLaws.lambda_alt_stops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Progred.ViewLaws.lambda_alt_stops


namespace Progred

-- A source reader's declaration kind gives a frameless projected document
-- block without changing selection identity, even in ordinary All.
private def sourceLook (_ : CellId) : Option Value := some (Value.ofKind LeanData.block [])
#guard (Boxed.cell sourceLook { preset := .all } [] true LeanData.block).same (.pad 2 (.slot 0))
#guard (Boxed.cell sourceLook { preset := .plain } [] true LeanData.block).same (.around .paren (.slot 0))
#guard (Boxed.cell sourceLook { preset := .all } [.follow] true LeanData.block).same (.around .paren (.slot 0))
#guard (Boxed.cell sourceLook { preset := .exceptKinds [LeanData.block] } [] true LeanData.block).same
  (.around .paren (.slot 0))

end Progred

namespace Progred.LeanData

private def testLeaf (tag spelling : String) : Piece :=
  .leaf tag spelling.toUTF8.data.toList

/-- A declaration wrapper as emitted by the actual importer. The binder
deliberately contains an assignment token, which must not split the
theorem before the conclusion. -/
private def testTheorem (keywordSpelling assignment : String)
    (bodyKind : String := "Lean.Parser.Command.declValSimple") : Piece :=
  .node "Lean.Parser.Command.declaration" [
    testLeaf "trivia" "\n\n",
    .node "Lean.Parser.Command.declaration" [
      .node "Lean.Parser.Command.theorem" [
        testLeaf "token" keywordSpelling,
        testLeaf "trivia" " ",
        .node "Lean.Parser.Command.declId" [testLeaf "identifier" "sample"],
        .node "Lean.Parser.Command.declSig" [
          testLeaf "trivia" " (n : Nat ",
          testLeaf "token" ":=",
          testLeaf "trivia" " 1) : n = n "],
        .node bodyKind [testLeaf "token" assignment, testLeaf "trivia" " ",
          .node "Lean.Parser.Term.byTactic" [testLeaf "token" "by", testLeaf "trivia" " rfl"]]]],
    testLeaf "trivia" "\n"]

#guard (theoremParts? (testTheorem "theorem" ":=")).any (fun (statement, proof) =>
  piecesBytes statement == "\n\ntheorem sample (n : Nat := 1) : n = n ".toUTF8.data.toList &&
  piecesBytes proof == ":= by rfl\n".toUTF8.data.toList)
#guard (theoremParts? (testTheorem "def" ":=")).isNone
#guard (theoremParts? (testTheorem "theorem" "=")).isNone
#guard (theoremParts? (testTheorem "theorem" ":=" "Lean.Parser.Command.declValEqns")).isNone
#guard (theoremParts? (testLeaf "unparsed" "theorem sample : True := by trivial")).isNone

private def testDefinition (keyword spelling : String)
    (bodyKind : String := "Lean.Parser.Command.declValSimple") : Piece :=
  .node "Lean.Parser.Command.declaration" [
    .node "Lean.Parser.Command.docComment" [testLeaf "token" "/--",
      testLeaf "token" " A useful fact. -/"],
    testLeaf "trivia" "\n",
    .node "Lean.Parser.Command.definition" [
      testLeaf "token" keyword, testLeaf "trivia" " ",
      .node "Lean.Parser.Command.declId" [testLeaf "identifier" "sample"],
      .node "Lean.Parser.Command.optDeclSig" [testLeaf "trivia" " (n : Nat ",
        testLeaf "token" ":=", testLeaf "trivia" " 1) : Nat "],
      .node bodyKind [testLeaf "token" spelling, testLeaf "trivia" " ",testLeaf "identifier" "n"]]]

#guard (definitionParts? (testDefinition "def" ":=")).any (fun (signature, body) =>
  piecesBytes signature == "/-- A useful fact. -/\ndef sample (n : Nat := 1) : Nat :=".toUTF8.data.toList &&
  piecesBytes body == " n".toUTF8.data.toList &&
  ((readingPiecesRuns signature).head?.any (fun run =>
    run.tag == "comment" && run.spelling == "A useful fact." && run.origin.isNone)) &&
  ((addressedPiecesRuns signature).take 2).map (·.spelling) == ["/--", " A useful fact. -/"])
#guard (definitionParts? (testDefinition "theorem" ":=")).isNone
#guard (definitionParts? (testDefinition "def" "=")).isNone
#guard (definitionParts? (testDefinition "def" ":=" "Lean.Parser.Command.declValEqns")).isNone

/-- info: 'Progred.LeanData.definitionParts_bytes' depends on axioms: [propext] -/
#guard_msgs in #print axioms definitionParts_bytes

private partial def containsProofHeading : Node → Bool
  | .faint label => label == "Proof body"
  | .disclose label child => label == "Proof body" || containsProofHeading child
  | .row children | .column children | .either children => children.any containsProofHeading
  | .indent child | .pad _ child | .center child | .border child => containsProofHeading child
  | .panes left right => containsProofHeading left || containsProofHeading right
  | _ => false

/- Actual projection fields, not a painted copy: the independent label,
editable syntax tree and dependencies keep their original slots. The
footer fits either as a row or as a stack. -/
#guard (Node.read (Prelude.leanSourceProjection
    (blockValue "theorem sample" (testTheorem "theorem" ":=") [Kinds.name]))).any
      (fun layout => (Boxed.layoutFields layout).eraseDups == [Kinds.name, syntaxTree, references] &&
        containsProofHeading layout && layout.hasDisclosure)

#guard (Node.read (Prelude.leanSourceProjection
    (blockValue "theorem sample" (testTheorem "def" ":=") [Kinds.name]))).any
      (fun layout => (Boxed.layoutFields layout).eraseDups == [Kinds.name, syntaxTree, references] &&
        !containsProofHeading layout)

/-- The ordinary parser signature shape observed in Toolpaths. Implicit
and explicit binders remain in their original order and spelling. -/
private def testSignature (separator : String := " ") (colonTrivia : String := "\n  ") : List Piece :=
  [testLeaf "token" "theorem", testLeaf "trivia" " ", testLeaf "identifier" "dependent",
    testLeaf "trivia" " ",
    .node "Lean.Parser.Command.declSig" [
      .node "null" [
        .node "Lean.Parser.Term.implicitBinder" [testLeaf "token" "{α : Type}"],
        testLeaf "trivia" separator,
        .node "Lean.Parser.Term.explicitBinder" [testLeaf "token" "(x : α)"]],
      testLeaf "trivia" " ",
      .node "Lean.Parser.Term.typeSpec" [testLeaf "token" ":", testLeaf "trivia" colonTrivia,
        .node "Lean.Parser.Term.app" [testLeaf "token" "x = x"]]],
    testLeaf "trivia" " "]

#guard (theoremSignature? (testSignature " " "\n  ")).any (fun sig =>
  piecesBytes sig.opening ++ piecesBytes sig.binders ++ piecesBytes sig.conclusion ==
      piecesBytes (testSignature " " "\n  ") &&
  (signatureBinderNodes? sig.binders).any (fun bs =>
    bs.map Piece.bytes == ["{α : Type}".toUTF8.data.toList, "(x : α)".toUTF8.data.toList]) &&
  (signatureConclusionTerm? sig.conclusion).any (fun term => term.bytes == "x = x".toUTF8.data.toList))
#guard (theoremSignature? (testSignature " /- retained comment -/ ")).any
  (fun sig => (signatureBinderNodes? sig.binders).isNone)
#guard (theoremSignature? (testSignature " " " /- retained comment -/ ")).any
  (fun sig => (signatureConclusionTerm? sig.conclusion).isNone)

/-- info: 'Progred.LeanData.theoremSignature_bytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms theoremSignature_bytes

private def testFoldForm (closed : Bool) (node : Node) : Form :=
  Boxed.layout (fun _ => none) { containerClosed := closed } []
    [(Kinds.name, Value.text "editable")] node

-- Verify the three newly allocated IDs are full-width and distinct before
-- relying on the encoder/decoder tests below.
#guard [Builtin.Layout.disclose.hex, Builtin.Layout.discloseTitle.hex,
  Builtin.Layout.discloseBody.hex] == ["0b94891d561f9c6aa2ae7770e63f542a", "01ca9082c44877a660f253709bbc31f3",
  "0f14a0db9d95e366702acfe88406e35b"]

-- Generated body folds. Actual field layout cannot be hidden.
#guard (Node.read (Prelude.disclose "Proof body" (Prelude.words "body"))).any Node.hasDisclosure
#guard !((testFoldForm true (.disclose "Proof body" (.words "body"))).same
  (testFoldForm false (.disclose "Proof body" (.words "body"))))
#guard (Node.read (Prelude.disclose "Editable" (Prelude.part Kinds.name.hex))).any
  (fun layout => !layout.hasDisclosure && layout.fieldKeys == [Kinds.name])
#guard (testFoldForm true (.disclose "Editable" (.part Kinds.name))).same
  (testFoldForm false (.disclose "Editable" (.part Kinds.name)))
#guard ViewLaws.stopItems (testFoldForm true (.disclose "Editable" (.part Kinds.name))) == [.inr 0]

end Progred.LeanData

namespace Progred.LeanData

/- Equation grouping is based on actual direct parser clauses, not a text
split at every arrow. Negative controls preserve unsupported forms. -/
private def eqCase (pattern rhs : List Piece) (arrow := "=>") : Piece :=
  .node "Lean.Parser.Term.matchAlt" ([testLeaf "token" "|",testLeaf "trivia" " "] ++ pattern ++
    [testLeaf "trivia" " ",testLeaf "token" arrow,testLeaf "trivia" " "] ++ rhs)

private def equationFixture (keyword : String := "def") (arrow : String := "=>")
    (extra : List Piece := []) : Piece :=
  .node "Lean.Parser.Command.declaration" [
    testLeaf "trivia" "\n",
    .node (if keyword == "theorem" then "Lean.Parser.Command.theorem" else "Lean.Parser.Command.definition") [
      testLeaf "token" keyword, testLeaf "trivia" " ",
      .node "Lean.Parser.Command.declId" [testLeaf "identifier" "sample"],
      .node "Lean.Parser.Command.optDeclSig" [
        .node "null" [.node "Lean.Parser.Term.typeSpec" [testLeaf "token" ":",testLeaf "trivia" " ",
          .node "Lean.Parser.Term.arrow" [testLeaf "identifier" "Nat",testLeaf "trivia" " ",
          testLeaf "token" "→",testLeaf "trivia" " ",testLeaf "identifier" "Nat"]]]],
      testLeaf "trivia" "\n  ",
      .node "Lean.Parser.Command.declValEqns" [
        .node "Lean.Parser.Term.matchAltsWhereDecls" ([.node "Lean.Parser.Term.matchAlts" [
          .node "null" [
            eqCase [testLeaf "token" "0"] [testLeaf "token" "0"] arrow,
            testLeaf "trivia" " /- retained -/\n ",
            eqCase [testLeaf "identifier" "n"] [
              .node "Lean.Parser.Term.fun" [testLeaf "token" "fun",testLeaf "trivia" " ",
                testLeaf "identifier" "x",testLeaf "trivia" " ",testLeaf "token" "=>",
                testLeaf "trivia" " ",testLeaf "identifier" "x"]]]]] ++ extra)],
      testLeaf "trivia" "\n"]]

#guard (equationDeclaration? (equationFixture)).any (fun found =>
  found.bytes == (equationFixture).bytes && !found.proof &&
  (found.equations.filterMap fun i => match i with
    | .clause clause => some clause.bytes | .trivia _ => none) ==
      ["| 0 => 0".toUTF8.data.toList,"| n => fun x => x".toUTF8.data.toList] &&
  found.equations.any (fun i => match i with
    | .trivia p => p.bytes == " /- retained -/\n ".toUTF8.data.toList | _ => false))
#guard (equationDeclaration? (equationFixture "theorem")).any (·.proof)
#guard (equationDeclaration? (equationFixture "def" "=")).isNone
#guard (equationDeclaration? (equationFixture "def" "=>" [.node "Lean.Parser.Command.whereDecls" []])).isNone
#guard (equationDeclaration? (testLeaf "unparsed" "def x : Nat → Nat | 0 => 0")).isNone
#guard (equationDeclaration? (testDefinition "def" ":=")).isNone

/-- info: 'Progred.LeanData.equationDeclaration_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms equationDeclaration_bytes

private partial def containsDisclosureNamed (title : String) : Node → Bool
  | .disclose label child => label == title || containsDisclosureNamed title child
  | .row children | .column children | .either children => children.any (containsDisclosureNamed title)
  | .indent child | .pad _ child | .center child | .border child => containsDisclosureNamed title child
  | .panes left right => containsDisclosureNamed title left || containsDisclosureNamed title right
  | _ => false

#guard (Node.read (Prelude.leanSourceProjection (blockValue "def sample" equationFixture [Kinds.name]))).any
  (fun layout => (Boxed.layoutFields layout).eraseDups == [Kinds.name,syntaxTree,references] &&
    !containsDisclosureNamed "Proof cases" layout)
#guard (Node.read (Prelude.leanSourceProjection
    (blockValue "theorem sample" (equationFixture "theorem") [Kinds.name]))).any
  (fun layout => (Boxed.layoutFields layout).eraseDups == [Kinds.name,syntaxTree,references] &&
    containsDisclosureNamed "Proof cases" layout)

end Progred.LeanData

namespace Progred.LeanData

private def testDependentArrow (between : String := " ") : Piece :=
  .node "Lean.Parser.Term.depArrow" [
    .node "Lean.Parser.Term.explicitBinder" [testLeaf "token" "(n : Nat)"],
    testLeaf "trivia" between, testLeaf "token" "→",testLeaf "trivia" " ",
    .node "«term_=_»" [testLeaf "identifier" "n",testLeaf "token" "=",testLeaf "identifier" "n"]]

#guard (dependentArrowParts? testDependentArrow).any (fun (domain,result) =>
  piecesBytes domain == "(n : Nat) →".toUTF8.data.toList &&
  piecesBytes result == " n=n".toUTF8.data.toList)
#guard (dependentArrowParts? (testDependentArrow " /- do not hide -/ ")).isNone
#guard (dependentArrowParts? (testLeaf "unparsed" "(n : Nat) → n=n")).isNone

end Progred.LeanData

namespace Progred.LeanData

-- Synthetic shape guards exercise the exact parser boundary, not Lean
-- elaboration. The native proof-only check separately imports actual source.
private def proofItem (name : String) : Piece :=
  .node "Lean.Parser.Tactic.simp" [
    testLeaf "token" "simp", testLeaf "trivia" " ",
    .leaf "identifier" name.toUTF8.data.toList (some ([.inl spelling],Kinds.name))]

private def proofItems (items : List Piece) : Piece :=
  .node "Lean.Parser.Tactic.tacticSeq1Indented" [.node "null" items]

private def proofSeq (items : List Piece) : Piece :=
  .node "Lean.Parser.Tactic.tacticSeq" [proofItems items]

private def proofBy (items : List Piece) : Piece :=
  .node "Lean.Parser.Term.byTactic" [
    testLeaf "token" "by", testLeaf "trivia" " ", proofSeq items]

private def proofTactical : Piece :=
  .node "Lean.Parser.Tactic.«tactic_<;>_»" [
    .node "Lean.Parser.Tactic.cases" [testLeaf "token" "cases", testLeaf "trivia" " ",
      testLeaf "identifier" "f"],
    testLeaf "trivia" " ", testLeaf "token" "<;>", testLeaf "trivia" " ",
    .node "Lean.Parser.Tactic.tacticRfl" [testLeaf "token" "rfl"]]

#guard (LeanSequence.proofTacticPlan? (proofItems [proofTactical])).any
  (fun rs => (rs.filter (·.role == .flow)).length == 1 &&
    LeanSequence.bytes rs == proofTactical.bytes)
#guard (LeanSequence.proofTacticPlan? proofTactical).isNone
#guard (LeanSequence.proofTacticPlan? (proofItems [proofItem "a",
  testLeaf "trivia" " /- keep me -/ ", proofItem "b"])).isNone
#guard (LeanSequence.proofTacticPlan? (proofItems [proofItem "a",
  testLeaf "token" ";", proofItem "b"])).isNone
#guard (LeanSequence.proofTacticPlan? (.node "Lean.Parser.Tactic.tacticSeq"
  [.node "Lean.Parser.Tactic.tacticSeqBracketed" [testLeaf "token" "{",proofItem "a",testLeaf "token" "}"]])).isNone

private def proofBodyFixture : List Piece :=
  [.node "Lean.Parser.Command.declValSimple" [testLeaf "token" ":=",
    testLeaf "trivia" " ", proofBy [proofItem "a",testLeaf "trivia" "\n  ",proofItem "b"]]]

#guard (LeanSequence.proofBody? proofBodyFixture).any (fun rs =>
  LeanSequence.bytes rs == piecesBytes proofBodyFixture &&
  LeanSequence.regionLeaves rs == LeanSequence.piecesLeaves proofBodyFixture &&
  (rs.filter (·.role == .nested)).length == 1)
#guard (LeanSequence.proofBody? [testLeaf "unparsed" ":= by rfl"]).isNone
#guard (LeanSequence.proofTacticPlan? (.node "Lean.Parser.Term.byTactic" [testLeaf "token" "by",
    .node "Lean.Parser.Tactic.tacticSeq" [.node "Lean.Parser.Tactic.tacticSeqBracketed" [proofItem "a"]]])).isNone

private def proofAltFixture : Piece :=
  .node "Lean.Parser.Tactic.inductionAlt" [
    .node "null" [.node "Lean.Parser.Tactic.inductionAltLHS" [testLeaf "token" "|",
      testLeaf "trivia" " ",testLeaf "identifier" "cons"]],
    testLeaf "trivia" " ",
    .node "null" [testLeaf "token" "=>",testLeaf "trivia" " ",proofSeq [proofItem "a"]]]

private def proofInductionFixture : Piece :=
  .node "Lean.Parser.Tactic.induction" [
    testLeaf "token" "induction",testLeaf "trivia" " ",testLeaf "identifier" "xs",
    testLeaf "trivia" " ",.node "null" [.node "Lean.Parser.Tactic.inductionAlts" [
      testLeaf "token" "with", .node "null" [],testLeaf "trivia" "\n  ",
      .node "null" [proofAltFixture]]]]

#guard (LeanSequence.proofTacticPlan? proofAltFixture).any (fun rs =>
  LeanSequence.bytes rs == proofAltFixture.bytes && (rs.filter (·.role == .nested)).length == 1)
#guard (LeanSequence.proofTacticPlan? proofInductionFixture).any (fun rs =>
  LeanSequence.bytes rs == proofInductionFixture.bytes &&
  LeanSequence.regionLeaves rs == LeanSequence.pieceLeaves proofInductionFixture &&
  (rs.filter (·.role == .nested)).length == 1)

end Progred.LeanData

namespace Progred.LeanData

-- Shapes seen in the actual captured editor-source.gid simp and app
-- regions. Native acceptance separately exercises actual long theorem.
private def wrapSimpLemma (name : String) : Piece :=
  .node "Lean.Parser.Tactic.simpLemma" [
    .leaf "identifier" name.toUTF8.data.toList (some ([.inl spelling],Kinds.name))]

private def wrapSimp (between : String := " ") : Piece :=
  .node "Lean.Parser.Tactic.simp" [testLeaf "token" "simp", testLeaf "trivia" " ",
    .node "null" [testLeaf "token" "[",
      .node "null" [wrapSimpLemma "orientedSweeps",testLeaf "token" ",",
        testLeaf "trivia" between,wrapSimpLemma "paths_append"],testLeaf "token" "]"]]

#guard (LeanSequence.simpWrap? wrapSimp).any (fun rs =>
  LeanSequence.bytes rs == wrapSimp.bytes &&
  LeanSequence.regionLeaves rs == LeanSequence.pieceLeaves wrapSimp &&
  (rs.filter (·.role == .nested)).length == 2)
#guard (LeanSequence.simpWrap? (wrapSimp " /- keep original comment -/ ")).isNone
#guard (LeanSequence.simpWrap? (testLeaf "unparsed" "simp [a, b]")).isNone

private def wrapApp : Piece :=
  .node "Lean.Parser.Term.app" [testLeaf "identifier" "f",testLeaf "trivia" " ",
    .node "null" [testLeaf "identifier" "a",testLeaf "trivia" " ",testLeaf "identifier" "b"]]

private def wrapConjunction : Piece :=
  .node "«term_∧_»" [wrapApp,testLeaf "trivia" " ",testLeaf "token" "∧",
    testLeaf "trivia" " ",wrapApp]

#guard (LeanSequence.termWrap? wrapApp).any (fun rs =>
  LeanSequence.bytes rs == wrapApp.bytes && (rs.filter (·.role == .nested)).length == 2)
#guard (LeanSequence.termWrap? wrapConjunction).any (fun rs =>
  LeanSequence.bytes rs == wrapConjunction.bytes &&
  LeanSequence.regionLeaves rs == LeanSequence.pieceLeaves wrapConjunction)
#guard (LeanSequence.termWrap? (testLeaf "unparsed" "f a ∧ f b")).isNone

end Progred.LeanData

namespace Progred.LeanData

-- Direct projection and hygienic parenthesis shapes observed in the
-- actual editor-source.gid capture, not a string-based split.
private def wrapParenFixture : Piece :=
  .node "Lean.Parser.Term.paren" [
    .node "Lean.Parser.Term.hygienicLParen" [testLeaf "token" "("],
    .node "Lean.Parser.Term.app" [testLeaf "identifier" "f",testLeaf "trivia" " ",
      .node "null" [testLeaf "identifier" "x"]],testLeaf "token" ")"]

private def wrapProjectionFixture : Piece :=
  .node "Lean.Parser.Term.proj" [wrapParenFixture,testLeaf "token" ".",
    .leaf "identifier" "filterMap".toUTF8.data.toList (some ([.inl spelling],Kinds.name))]

#guard (LeanSequence.termWrap? wrapParenFixture).any (fun rs =>
  LeanSequence.bytes rs == wrapParenFixture.bytes &&
  LeanSequence.regionLeaves rs == LeanSequence.pieceLeaves wrapParenFixture)
#guard (LeanSequence.termWrap? wrapProjectionFixture).any (fun rs =>
  LeanSequence.bytes rs == wrapProjectionFixture.bytes &&
  LeanSequence.regionLeaves rs == LeanSequence.pieceLeaves wrapProjectionFixture &&
  (rs.find? (·.role == .nested)).any (fun r => piecesBytes r.parts == ".filterMap".toUTF8.data.toList))
#guard (LeanSequence.termWrap? (testLeaf "identifier" "some.long.qualified.name")).isNone

end Progred.LeanData
