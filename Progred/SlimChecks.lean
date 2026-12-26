import Progred.Slim
import Progred.Derived.Tree
import Progred.ViewLaws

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
#guard (Boxed.cell sourceLook { preset := .slim } [] true LeanData.block).same (.pad 2 (.slot 0))
#guard (Boxed.cell sourceLook { preset := .plain } [] true LeanData.block).same (.around .paren (.slot 0))
#guard (Boxed.cell sourceLook { preset := .all } [.follow] true LeanData.block).same (.around .paren (.slot 0))
#guard (Boxed.cell sourceLook { preset := .exceptKinds [LeanData.block] } [] true LeanData.block).same
  (.around .paren (.slot 0))

end Progred
