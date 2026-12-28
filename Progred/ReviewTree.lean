import Init

/-! An authored, ordered hierarchy. Its identities are paths of child ordinals;
the labels are presentation, never identities. Spans index the single absolute
prefix of the flattened program, not separate local stock simulations. -/
namespace Progred.ReviewTree

inductive Tree (α : Type) where
  | leaf (label : String) (item : α)
  | group (label : String) (children : List (Tree α))

def Tree.label : Tree α → String
  | .leaf label _ | .group label _ => label

mutual
  def flatten (emit : α → List β) : Tree α → List β
    | .leaf _ x => emit x
    | .group _ xs => flattenForest emit xs
  def flattenForest (emit : α → List β) : List (Tree α) → List β
    | [] => []
    | x::xs => flatten emit x ++ flattenForest emit xs
end

mutual
  def weight (emit : α → List β) : Tree α → Nat
    | .leaf _ x => (emit x).length
    | .group _ xs => weightForest emit xs
  def weightForest (emit : α → List β) : List (Tree α) → Nat
    | [] => 0
    | x::xs => weight emit x + weightForest emit xs
end

mutual
  theorem weight_exact (emit : α → List β) (t : Tree α) :
      weight emit t = (flatten emit t).length := by
    cases t with
    | leaf => rfl
    | group _ xs => exact weightForest_exact emit xs
  theorem weightForest_exact (emit : α → List β) (ts : List (Tree α)) :
      weightForest emit ts = (flattenForest emit ts).length := by
    cases ts with
    | nil => rfl
    | cons t ts => simp [weightForest, flattenForest, weight_exact emit t, weightForest_exact emit ts]
end

structure Span where
  first : Nat
  count : Nat
  deriving DecidableEq, Inhabited, Repr

def Span.endExclusive (s : Span) : Nat := s.first+s.count

def Span.clamp (s : Span) (completed : Nat) : Nat :=
  max s.first (min s.endExclusive completed)

theorem Span.clamp_within (s : Span) (completed : Nat) :
    s.first ≤ s.clamp completed ∧ s.clamp completed ≤ s.endExclusive := by
  unfold Span.clamp Span.endExclusive
  omega

inductive SpanTree where
  | leaf (label : String) (span : Span)
  | group (label : String) (span : Span) (children : List SpanTree)
  deriving Inhabited

def SpanTree.span : SpanTree → Span
  | .leaf _ s | .group _ s _ => s

def SpanTree.label : SpanTree → String
  | .leaf label _ | .group label _ _ => label

def SpanTree.children : SpanTree → List SpanTree
  | .leaf .. => []
  | .group _ _ children => children

mutual
  def annotate (emit : α → List β) : Tree α → Nat → SpanTree
    | .leaf label item, first => .leaf label ⟨first,(emit item).length⟩
    | .group label ts, first => .group label ⟨first,weightForest emit ts⟩ (annotateForest emit ts first)
  def annotateForest (emit : α → List β) : List (Tree α) → Nat → List SpanTree
    | [],_ => []
    | t::ts, first => annotate emit t first :: annotateForest emit ts (first+weight emit t)
end

theorem annotate_exact (emit : α → List β) (t : Tree α) (first : Nat) :
    (annotate emit t first).span = ⟨first,(flatten emit t).length⟩ := by
  cases t with
  | leaf => rfl
  | group label ts => simp [annotate,SpanTree.span,flatten,weightForest_exact]

def SpanTree.at? (tree : SpanTree) : List Nat → Option SpanTree
  | [] => some tree
  | i::rest => do
    let child ← tree.children[i]?
    child.at? rest

/-- A partition witness makes the absolute cut offset depend only on the
authored preceding payload, even when empty or disconnected siblings exist. -/
def splitChild : List (Tree α) → Nat → Option (List (Tree α) × Tree α × List (Tree α))
  | [],_ => none
  | t::ts,0 => some ([],t,ts)
  | t::ts,n+1 => do
    let (before,chosen,after) ← splitChild ts n
    return (t::before,chosen,after)

theorem splitChild_exact (ts : List (Tree α)) (i : Nat)
    (before : List (Tree α)) (chosen : Tree α) (after : List (Tree α))
    (h : splitChild ts i = some (before,chosen,after)) :
    ts = before ++ chosen :: after := by
  induction ts generalizing i before with
  | nil => simp [splitChild] at h
  | cons t ts ih =>
    cases i with
    | zero => simp [splitChild] at h; obtain ⟨rfl,rfl,rfl⟩ := h; rfl
    | succ i =>
      cases e : splitChild ts i with
      | none => simp [splitChild,e] at h
      | some v =>
        obtain ⟨b,c,a⟩ := v
        simp [splitChild,e] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        exact congrArg (t::·) (ih i b e)

def locate (emit : α → List β) (tree : Tree α) (first : Nat) :
    List Nat → Option (Nat × Tree α)
  | [] => some (first,tree)
  | i::rest => match tree with
    | .leaf .. => none
    | .group _ ts => do
      let (before,chosen,_) ← splitChild ts i
      locate emit chosen (first+weightForest emit before) rest

theorem flattenForest_append (emit : α → List β) (a b : List (Tree α)) :
    flattenForest emit (a++b) = flattenForest emit a ++ flattenForest emit b := by
  induction a with
  | nil => rfl
  | cons a as ih => simp [flattenForest,ih,List.append_assoc]

theorem locate_partition (emit : α → List β) (tree : Tree α) (first : Nat)
    (path : List Nat) (offset : Nat) (sub : Tree α)
    (h : locate emit tree first path = some (offset,sub)) :
    ∃ before after, flatten emit tree = before ++ flatten emit sub ++ after ∧
      offset = first+before.length := by
  induction path generalizing tree first with
  | nil =>
    simp [locate] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨[],[],by simp,rfl⟩
  | cons i rest ih =>
    cases tree with
    | leaf => simp [locate] at h
    | group label ts =>
      cases e : splitChild ts i with
      | none => simp [locate,e] at h
      | some v =>
        obtain ⟨b,c,a⟩ := v
        simp [locate,e] at h
        obtain ⟨before,after,eq,off⟩ := ih c (first+weightForest emit b) h
        refine ⟨flattenForest emit b ++ before,after ++ flattenForest emit a,?_,?_⟩
        · rw [flatten,splitChild_exact ts i b c a e,flattenForest_append]
          simp [flattenForest,eq,List.append_assoc]
        · simp [off,weightForest_exact,Nat.add_assoc]

theorem locate_focused_prefix (emit : α → List β) (tree : Tree α)
    (path : List Nat) (offset : Nat) (sub : Tree α)
    (h : locate emit tree 0 path = some (offset,sub)) (n : Nat)
    (within : n ≤ (flatten emit sub).length) :
    ∃ before, before.length = offset ∧
      (flatten emit tree).take (offset+n) = before ++ (flatten emit sub).take n := by
  obtain ⟨before,after,eq,off⟩ := locate_partition emit tree 0 path offset sub h
  have off' : offset = before.length := by simpa using off
  refine ⟨before,off'.symm,?_⟩
  rw [eq,off',List.append_assoc,List.take_append]
  simp [List.take_of_length_le (by omega : before.length ≤ before.length + n), List.take_append, within, Nat.add_sub_cancel_left, Nat.sub_eq_zero_of_le]

theorem annotateForest_child (emit : α → List β) (ts : List (Tree α)) (i first : Nat)
    (before : List (Tree α)) (chosen : Tree α) (after : List (Tree α))
    (h : splitChild ts i = some (before,chosen,after)) :
    (annotateForest emit ts first)[i]? =
      some (annotate emit chosen (first+weightForest emit before)) := by
  induction ts generalizing i first before with
  | nil => simp [splitChild] at h
  | cons t ts ih =>
    cases i with
    | zero =>
      simp [splitChild] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      simp [annotateForest,weightForest]
    | succ i =>
      cases e : splitChild ts i with
      | none => simp [splitChild,e] at h
      | some v =>
        obtain ⟨b,c,a⟩ := v
        simp [splitChild,e] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        simp only [annotateForest,List.getElem?_cons_succ,weightForest]
        rw [ih i (first+weight emit t) b e,Nat.add_assoc]

theorem annotate_at_locate (emit : α → List β) (tree : Tree α) (first : Nat)
    (path : List Nat) (offset : Nat) (sub : Tree α)
    (h : locate emit tree first path = some (offset,sub)) :
    (annotate emit tree first).at? path = some (annotate emit sub offset) := by
  induction path generalizing tree first with
  | nil =>
    simp [locate] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  | cons i rest ih =>
    cases tree with
    | leaf => simp [locate] at h
    | group label ts =>
      cases e : splitChild ts i with
      | none => simp [locate,e] at h
      | some v =>
        obtain ⟨b,c,a⟩ := v
        simp [locate,e] at h
        simp [SpanTree.at?,annotate,SpanTree.children,annotateForest_child emit ts i first b c a e,
          ih c (first+weightForest emit b) h]

theorem annotated_span_matches (emit : α → List β) (tree : Tree α) (first : Nat)
    (path : List Nat) (offset : Nat) (sub : Tree α)
    (h : locate emit tree first path = some (offset,sub)) :
    ((annotate emit tree first).at? path).map SpanTree.span =
      some ⟨offset,(flatten emit sub).length⟩ := by
  rw [annotate_at_locate emit tree first path offset sub h]
  simp [annotate_exact]

end Progred.ReviewTree
