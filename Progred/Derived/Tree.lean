import Progred.Display
import Progred.Writes
import Deui.Tree

/-!
A value as a tree, for the view drawn by derivative: a node for each list,
record, cell, blob and literal, its kids its elements' and fields' nodes in
the order the value holds them. A node's label is all its own doc is drawn
from: where it is, how its place asks it to be drawn, and its value without
what's inside its elements and fields. A node drawn from more than that
(an evaluation, by what its expression gave; a record of a kind a function
may draw) has its whole value too.

A write is an edit of the tree where it lands: `rewrite` goes down the
steps as the write does, and `rewrite_ok` says its edits take the tree to
the tree of the value after.
-/

open Deui

namespace Progred.Derived

open Display (Hint emptied shallow)

structure Label where
  path : Path
  hint : Hint
  /-- The node's value, without what's inside its elements and fields. -/
  value : Value
  /-- A deep value for computed projections, or bounded operand syntax for a call. -/
  deep : Option Value
  /-- Whether it's drawn whole, with no kids: worked out once, as the tree
  is made. -/
  leaf : Bool
  /-- For a cell: whether its definition's tree is hung under it. -/
  opened : Bool := false
  /-- How many steps its path is: a node is asked whether a selection is
  at it, or a step in, at every keystroke, and most can tell by this. -/
  depth : Nat := 0

/-- Whether a value is drawn whole, with no kids. Kept `false` so literal
records (`text`, `u64`, `f64`, `bool`) retain their `isa` and `bytes` children
in the tree for `Raw` preset while `All`/`Plain` simply ignore those slots. -/
def whole (_ : Value) : Bool := false

/-- The kinds with a form of their own, which no projection draws. -/
def special (k : CellId) : Bool :=
  k == Kinds.notebook || k == Kinds.section_ || k == Kinds.lambda || k == Kinds.valueWrapper

/-- Whether a value is drawn from more than its fields' own: an
evaluation, a record of a kind a projection may draw, or a call whose
Slim precedence depends on the syntax of its immediate arguments. -/
def reads (v : Value) : Bool :=
  match v.kind? with
  | some k => !special k
  | none => false

/-- A call's notation needs only the shape of each operand: kind, head
function, numeric payload, and the kind of its data-last input. Keep
three record levels, not every subtree. A deep rewrite in a large
function then needn't repeatedly compare the whole function's values in
its enclosing call labels. Other computed projections still need the
original complete records. -/
def callShape : Nat → Value → Value
  | 0, v => emptied v
  | n + 1, .record fields => .record (fields.mapValues fun _ v => callShape n v)
  | _ + 1, .list _ => .list .nil
  | _ + 1, v => v

/-- A node's label, from its value and that value without what's inside. -/
def labelOf (path : Path) (hint : Hint) (sv v : Value) : Label :=
  ⟨path, hint, sv, if reads sv then some (if sv.kind? == some Kinds.call then callShape 3 v else v) else none,
    whole sv, false, path.length⟩

def label (path : Path) (hint : Hint) (v : Value) : Label := labelOf path hint (shallow v) v

/-- How a list's elements are drawn, by how the list is. -/
def itemHint : Hint → Hint
  | .params => .param
  | _ => .value false

def isList : Value → Bool
  | .list _ => true
  | _ => false

/-- How a record's field is drawn: by how the record is, its kind, the
field's label, and whether the field holds a list. -/
def fieldHint (hint : Hint) (kind : Option CellId) (l : CellId) (kid : Value) : Hint :=
  match hint with
  | .name _ => .value false
  | .end_ => if l == Kinds.entries then .end_ else .value true
  | .paramType => if l == Kinds.name then .name "name" else .value false
  | _ =>
    match kind with
    | none => .value true
    | some k =>
      if k == Kinds.notebook then (if l == Kinds.entries && isList kid then .entries else .value false)
      else if k == Kinds.section_ then
        if l == Kinds.name then .name "section"
        else if l == Kinds.sectionBody && isList kid then .body
        else .value false
      else if k == Kinds.lambda then
        if l == Kinds.name then .name "λ" else if l == Kinds.params then .params else .value false
      else if k == Kinds.let_ then
        if l == Kinds.binding then .param else .value false
      else if k == Kinds.evaluation || k == Kinds.call then .value false
      -- A Lean block's name is independent outline metadata, not a second
      -- copy of the declaration's identifier. It retains its ordinary slot.
      else if k == LeanData.block && l == Kinds.name then .name "Outline label"
      else if l == Kinds.name then .name "name"
      else .value false

-- What hangs under a cell, by where it is and how it's drawn: its
-- definition's tree, where it's drawn open, or nothing.
variable (hang : Path → Hint → CellId → List (Tree Label))

mutual
/-- A value's tree, from where it is and how it's drawn there. -/
def tree (path : Path) (hint : Hint) : Value → Tree Label
  | .cell c =>
    let kids := hang path hint c
    .node { label path hint (.cell c) with opened := !kids.isEmpty } kids
  | .blob b => .node (label path hint (.blob b)) []
  | .list items => .node (label path hint (.list items)) (itemTrees path (itemHint hint) items)
  | .record fields =>
    let lab := label path hint (.record fields)
    .node lab (if lab.leaf then [] else fieldTrees path hint (Value.record fields).kind? fields)

def itemTrees (path : Path) (hint : Hint) {allows : Position → Prop} : Items allows → List (Tree Label)
  | .nil => []
  | .cons p _ x rest => tree (path ++ [.element p]) hint x :: itemTrees path hint rest

def fieldTrees (path : Path) (hint : Hint) (kind : Option CellId) {allows : CellId → Prop} :
    Fields allows → List (Tree Label)
  | .nil => []
  | .cons l _ x rest =>
    tree (path ++ [.key l]) (fieldHint hint kind l (emptied x)) x :: fieldTrees path hint kind rest
end

/-! ## Writes, as edits of the tree -/

/-- A write: what's along steps set, or taken away. -/
abbrev Writes : EditStructure := ⟨Value, TreePath × Option Value, fun d v => v.written d.1 d.2⟩

/-- A node's kids, if its value is drawn kid by kid: how many, and where a
step set lands among them. -/
def landing : Value → TreeStep → Option (Nat × Nat × Bool)
  | .record fields, .key l =>
    if whole (shallow (.record fields)) then none else some (fields.size, fields.landing l)
  | .list items, .element p => some (items.size, items.landing p)
  | _, _ => none

/-- How the value a step in is drawn. -/
def stepHint (hint : Hint) (v : Value) (s : TreeStep) (x : Value) : Hint :=
  match v, s with
  | .record _, .key l => fieldHint hint v.kind? l (emptied x)
  | .list _, _ => itemHint hint
  | _, _ => .value false

/-- The kids from `i` on, `n` of them, kept. -/
def keptFrom (i n : Nat) : List (Tree.Source Label) := (List.range' i n).map .kept

/-- The edits of a node's tree for a step set in its value: `v` before,
`v'` after, `x` what the step leads to now, and `inner` the edits that took
the kid there to `x`'s tree, if it was edited and not put in. A kid edited
is that kid's edits, and the node's label again if it's drawn from its
whole value. A kid put in, over one or between two, is the node's label
and kids again, the others kept. -/
def setEdits (path : Path) (hint : Hint) (v v' : Value) (s : TreeStep) (x : Value)
    (inner : Option (List (Tree.Edit Label))) : List (Tree.Edit Label) :=
  if whole (shallow v') then [.replace (tree hang path hint v')]
  else
    match landing v s with
    | some (n, i, true) =>
      match inner with
      | some es =>
        es.map (.kid i) ++ (if reads (shallow v') then [.reshape (label path hint v') (keptFrom 0 n)] else [])
      | none =>
        [.reshape (label path hint v')
          (keptFrom 0 i ++ .fresh (tree hang (path ++ [s.step]) (stepHint hint v' s x) x) :: keptFrom (i + 1) (n - (i + 1)))]
    | some (n, i, false) =>
      [.reshape (label path hint v')
        (keptFrom 0 i ++ .fresh (tree hang (path ++ [s.step]) (stepHint hint v' s x) x) :: keptFrom i (n - i))]
    | none => [.replace (tree hang path hint v')]

/-- The kids kept, of those a test keeps. -/
def keptWhere {α : Type} (keep : α → Bool) : List α → Nat → List (Tree.Source Label)
  | [], _ => []
  | x :: xs, j => if keep x then .kept j :: keptWhere keep xs (j + 1) else keptWhere keep xs (j + 1)

/-- The edits of a node's tree for a step taken away: the node's label and
kids again, without the kid. -/
def removeEdits (path : Path) (hint : Hint) (v v' : Value) (s : TreeStep) : List (Tree.Edit Label) :=
  if whole (shallow v) || whole (shallow v') then [.replace (tree hang path hint v')]
  else
    match v, s with
    | .record fields, .key l => [.reshape (label path hint v') (keptWhere (·.1 != l) fields.toList 0)]
    | .list items, .element p => [.reshape (label path hint v') (keptWhere (·.1 != p) items.toList 0)]
    | _, _ => [.replace (tree hang path hint v')]

/-- A value after a write, with the edits that take its tree there; none
where the write declines. It goes down the steps as the write does. A
record's kind set or taken away is the record's tree again: its fields are
drawn by its kind. -/
def rewrite (path : Path) (hint : Hint) (v : Value) :
    TreePath → Option Value → Option (Value × List (Tree.Edit Label))
  | [], some new => some (new, [.replace (tree hang path hint new)])
  | [], none => none
  | [s], some new =>
    (v.setStep s new).map fun v' =>
      (v', if s == .key Kinds.isa then [.replace (tree hang path hint v')]
        else setEdits hang path hint v v' s new none)
  | [s], none =>
    (v.withoutStep s).map fun v' =>
      (v', if s == .key Kinds.isa then [.replace (tree hang path hint v')]
        else removeEdits hang path hint v v' s)
  | s :: r :: rest, w =>
    match v.step? s with
    | none => none
    | some c =>
      match rewrite (path ++ [s.step]) (stepHint hint v s c) c (r :: rest) w with
      | none => none
      | some (c', es) => (v.setStep s c').map fun v' => (v', setEdits hang path hint v v' s c' (some es))

/-! ### The edits are right -/

theorem fieldTrees_eq (path : Path) (hint : Hint) (kind : Option CellId) {allows : CellId → Prop} :
    (fields : Fields allows) → fieldTrees hang path hint kind fields =
      fields.toList.map fun f => tree hang (path ++ [.key f.1]) (fieldHint hint kind f.1 (emptied f.2)) f.2
  | .nil => rfl
  | .cons _ _ _ rest => by simp [fieldTrees, fieldTrees_eq path hint kind rest]

theorem itemTrees_eq (path : Path) (hint : Hint) {allows : Position → Prop} :
    (items : Items allows) → itemTrees hang path hint items =
      items.toList.map fun f => tree hang (path ++ [.element f.1]) hint f.2
  | .nil => rfl
  | .cons _ _ _ rest => by simp [itemTrees, itemTrees_eq path hint rest]

theorem tree_record (path : Path) (hint : Hint) (fields : Record)
    (h : whole (shallow (.record fields)) = false) :
    tree hang path hint (.record fields) = .node (label path hint (.record fields))
      (fields.toList.map fun f =>
        tree hang (path ++ [.key f.1]) (fieldHint hint (Value.record fields).kind? f.1 (emptied f.2)) f.2) := by
  have leaf : (label path hint (.record fields)).leaf = false := h
  rw [tree]
  simp only [leaf, Bool.false_eq_true, ite_false, fieldTrees_eq]

theorem tree_list (path : Path) (hint : Hint) (items : Elements) :
    tree hang path hint (.list items) = .node (label path hint (.list items))
      (items.toList.map fun f => tree hang (path ++ [.element f.1]) (itemHint hint) f.2) := by
  rw [tree, itemTrees_eq]

theorem split_at {α : Type} (xs : List α) (i : Nat) (a : α) (h : xs[i]? = some a) :
    xs = xs.take i ++ a :: xs.drop (i + 1) ∧ (xs.take i).length = i := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  refine ⟨?_, by simp [Nat.le_of_lt hi]⟩
  rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]

theorem set_inner' {κ : Type} (T : κ × Value → Tree Label) (lab : Label) (pre post : List (κ × Value)) (k : κ)
    (c x : Value) (es : List (Tree.Edit Label)) (h : run (Tree.edits Label) es (T (k, c)) = T (k, x)) :
    run (Tree.edits Label) (es.map (.kid pre.length)) (.node lab ((pre ++ (k, c) :: post).map T)) =
      .node lab ((pre ++ (k, x) :: post).map T) := by
  have := Tree.run_kid lab (pre.map T) (T (k, c)) (post.map T) es
  rw [List.length_map] at this
  simp only [List.map_append, List.map_cons]
  rw [this, h]

/-- Edits of the kid at `i` are edits of what's there. -/
theorem set_inner {κ : Type} (T : κ × Value → Tree Label) (lab : Label) (xs : List (κ × Value)) (i : Nat) (k : κ)
    (c x : Value) (hi : xs[i]? = some (k, c)) (es : List (Tree.Edit Label))
    (h : run (Tree.edits Label) es (T (k, c)) = T (k, x)) :
    run (Tree.edits Label) (es.map (.kid i)) (.node lab (xs.map T)) =
      .node lab ((xs.take i ++ (k, x) :: xs.drop (i + 1)).map T) := by
  obtain ⟨hx, hl⟩ := split_at xs i (k, c) hi
  have := set_inner' T lab (xs.take i) (xs.drop (i + 1)) k c x es h
  rw [hl, ← hx] at this
  exact this

/-- A kid put in at `i`, the kids up to it and from `j` on kept, is the
kids with it between them. -/
theorem set_between {κ : Type} (T : κ × Value → Tree Label) (lab lab' : Label) (xs : List (κ × Value)) (i j : Nat)
    (hi : i ≤ xs.length) (hj : j ≤ xs.length) (t : Tree Label) :
    Tree.Edit.apply (.reshape lab' (keptFrom 0 i ++ .fresh t :: keptFrom j (xs.length - j)))
        (.node lab (xs.map T)) =
      .node lab' ((xs.take i).map T ++ t :: (xs.drop j).map T) := by
  simp only [Tree.Edit.apply, keptFrom, List.filterMap_append, List.filterMap_cons, Tree.Source.tree?]
  rw [Tree.kept_range (xs.map T) i 0 (by simpa using hi),
    Tree.kept_range (xs.map T) (xs.length - j) j (by simp; omega)]
  have all : ((xs.map T).drop j).take (xs.length - j) = (xs.map T).drop j := List.take_of_length_le (by simp)
  simp [all, List.map_take, List.map_drop]

/-- Every kid kept is the kids as they are, under a new label. -/
theorem relabel (lab lab' : Label) (kids : List (Tree Label)) :
    Tree.Edit.apply (.reshape lab' (keptFrom 0 kids.length)) (.node lab kids) = .node lab' kids := by
  simp only [Tree.Edit.apply, keptFrom]
  rw [Tree.kept_range kids kids.length 0 (by simp)]
  simp

theorem keptWhere_ok {κ : Type} (T : κ × Value → Tree Label) (keep : κ × Value → Bool) :
    ∀ (xs : List (κ × Value)) (pre : List (Tree Label)),
      (keptWhere keep xs pre.length).filterMap (Tree.Source.tree? (pre ++ xs.map T)) = (xs.filter keep).map T
  | [], _ => rfl
  | x :: xs, pre => by
    have ih := keptWhere_ok T keep xs (pre ++ [T x])
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, List.append_assoc,
      List.cons_append, List.nil_append] at ih
    simp only [keptWhere, List.map_cons, List.filter_cons]
    cases hk : keep x with
    | true =>
      simp only [ite_true, List.filterMap_cons, Tree.Source.tree?, List.map_cons]
      rw [List.getElem?_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem?_cons_zero]
      rw [ih]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact ih

theorem map_replace {κ β : Type} (f : κ × Value → β) (xs : List (κ × Value)) (i : Nat) (a b : κ × Value)
    (hi : xs[i]? = some a) (h : f b = f a) : (xs.take i ++ b :: xs.drop (i + 1)).map f = xs.map f := by
  conv => rhs; rw [(split_at xs i a hi).1]
  simp [h]

/-- A step set leaves a value the kind of thing it was. -/
theorem emptied_setStep (v : Value) (s : TreeStep) (x v' : Value) (h : v.setStep s x = some v') :
    emptied v' = emptied v := by
  cases v <;> cases s <;> simp only [Value.setStep, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

theorem emptied_withoutStep (v : Value) (s : TreeStep) (v' : Value) (h : v.withoutStep s = some v') :
    emptied v' = emptied v := by
  cases v <;> cases s <;> simp only [Value.withoutStep, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

/-- And so does a write a step or more in. -/
theorem emptied_put (v : Value) (s : TreeStep) (rest : TreePath) (w : Option Value) (v' : Value)
    (h : v.put (s :: rest) w = some v') : emptied v' = emptied v := by
  cases rest with
  | nil =>
    cases w with
    | some x => exact emptied_setStep v s x v' h
    | none => exact emptied_withoutStep v s v' h
  | cons r rest =>
    obtain ⟨c, c', _, _, hset⟩ := Value.put_deep v s r rest w v' h
    exact emptied_setStep v s c' v' hset

theorem kind_of_step (v v' : Value) (h : v'.step? (.key Kinds.isa) = v.step? (.key Kinds.isa)) :
    v'.kind? = v.kind? := by
  simp only [Value.kind?]
  have : v'.field? Kinds.isa = v.field? Kinds.isa := h
  rw [this]

/-- A step set other than the kind's leaves the kind. -/
theorem kind_setStep (v : Value) (s : TreeStep) (x v' : Value) (h : v.setStep s x = some v')
    (hs : s ≠ .key Kinds.isa) : v'.kind? = v.kind? :=
  kind_of_step v v' (Value.step_setStep_other v s x v' h _ (Ne.symm hs))

theorem kind_withoutStep (v : Value) (s : TreeStep) (v' : Value) (h : v.withoutStep s = some v')
    (hs : s ≠ .key Kinds.isa) : v'.kind? = v.kind? :=
  kind_of_step v v' (Value.step_withoutStep_other v s v' h _ (Ne.symm hs))

/-- A value that isn't a cell set where one that isn't a cell was leaves
the kind: neither is a kind. -/
theorem kind_setStep_deep (v : Value) (s : TreeStep) (c c' v' : Value) (hc : v.step? s = some c)
    (h : v.setStep s c' = some v') (nc : ∀ k, c ≠ .cell k) (nc' : ∀ k, c' ≠ .cell k) : v'.kind? = v.kind? := by
  by_cases hs : s = .key Kinds.isa
  · subst hs
    have h' := Value.step_setStep_same v _ c' v' h
    have e : v.field? Kinds.isa = some c := hc
    have e' : v'.field? Kinds.isa = some c' := h'
    simp only [Value.kind?, e, e']
    cases c <;> cases c' <;> first | rfl | exact absurd rfl (nc _) | exact absurd rfl (nc' _)
  · exact kind_setStep v s c' v' h hs

theorem run_single (e : Tree.Edit Label) (t : Tree Label) :
    run (Tree.edits Label) [e] t = Tree.Edit.apply e t := rfl

theorem run_append_single (es : List (Tree.Edit Label)) (e : Tree.Edit Label) (t : Tree Label) :
    run (Tree.edits Label) (es ++ [e]) t = Tree.Edit.apply e (run (Tree.edits Label) es t) := by
  rw [run_append]
  rfl

/-- The edits for a step set take the tree to the tree of the value after,
if the set leaves the value's kind: `inner`, if there is one, takes the
kid the step led to to the tree of what it leads to now, which is the kind
of thing it was. -/
theorem setEdits_ok (path : Path) (hint : Hint) (v v' : Value) (s : TreeStep) (x : Value)
    (hset : v.setStep s x = some v') (hkind : v'.kind? = v.kind?) (inner : Option (List (Tree.Edit Label)))
    (hinner : ∀ es, inner = some es → ∃ c, v.step? s = some c ∧ emptied x = emptied c ∧
      run (Tree.edits Label) es (tree hang (path ++ [s.step]) (stepHint hint v s c) c) =
        tree hang (path ++ [s.step]) (stepHint hint v s c) x) :
    run (Tree.edits Label) (setEdits hang path hint v v' s x inner) (tree hang path hint v) = tree hang path hint v' := by
  unfold setEdits
  cases hw : whole (shallow v') with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases v <;> cases s <;> simp only [Value.setStep, Option.some.injEq, reduceCtorEq] at hset
    all_goals simp only [TreeStep.step_key, TreeStep.step_element] at hinner ⊢
    · -- A list, an element set.
      rename_i items p
      subst hset
      obtain ⟨h1, h2, h3⟩ := Sorted.landing_ok p x items.toList
      simp only [landing, Ordered.size_eq, Ordered.landing_eq]
      rw [tree_list, tree_list, Ordered.toList_set]
      generalize Sorted.landing p items.toList = land at h1 h2 h3
      obtain ⟨i, rep⟩ := land
      cases rep with
      | false =>
        simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at h2 ⊢
        rw [h2]
        have := set_between (fun f => tree hang (path ++ [.element f.1]) (itemHint hint) f.2)
          (label path hint (.list items)) (label path hint (.list (items.set p trivial x)))
          items.toList i i h1 h1 (tree hang (path ++ [.element p]) (itemHint hint) x)
        show Tree.Edit.apply _ _ = _
        simpa [stepHint] using this
      | true =>
        obtain ⟨c, hc, hf⟩ := h3 rfl
        have hlt : i < items.toList.length := (List.getElem?_eq_some_iff.mp hc).1
        simp only [ite_true] at h2 ⊢
        rw [h2]
        cases inner with
        | none =>
          have := set_between (fun f => tree hang (path ++ [.element f.1]) (itemHint hint) f.2)
            (label path hint (.list items)) (label path hint (.list (items.set p trivial x)))
            items.toList i (i + 1) h1 hlt (tree hang (path ++ [.element p]) (itemHint hint) x)
          show Tree.Edit.apply _ _ = _
          simpa [stepHint] using this
        | some es =>
          obtain ⟨c0, hstep, hemp, hrun⟩ := hinner es rfl
          have same : c0 = c := by
            simp only [Value.step?, Ordered.get?_eq, hf, Option.map_some, Option.some.injEq] at hstep
            exact hstep.symm
          subst same
          have hsh : shallow (.list (items.set p trivial x)) = shallow (.list items) := by
            simp only [shallow]
            refine congrArg Value.list (Ordered.toList_inj _ _ ?_)
            simp only [Ordered.toList_mapValues, Ordered.toList_set]
            rw [h2, map_replace (fun f : Position × Value => (f.1, emptied f.2)) items.toList i (p, c0) (p, x) hc
              (by simp [hemp])]
          have hlab : label path hint (.list (items.set p trivial x)) = label path hint (.list items) := by
            have nr : reads (shallow (Value.list items)) = false := rfl
            simp only [label, labelOf, hsh, nr, Bool.false_eq_true, ite_false]
          have noreads : reads (shallow (.list (items.set p trivial x))) = false := rfl
          simp only [noreads, Bool.false_eq_true, ite_false, List.append_nil, hlab]
          exact set_inner (fun f => tree hang (path ++ [.element f.1]) (itemHint hint) f.2) _ items.toList i p c0 x
            hc es (by simpa [stepHint] using hrun)
    · -- A record, a field set.
      rename_i fields l
      subst hset
      obtain ⟨h1, h2, h3⟩ := Sorted.landing_ok l x fields.toList
      simp only [landing, Ordered.size_eq, Ordered.landing_eq]
      cases hwv : whole (shallow (.record fields)) with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        rw [tree_record hang _ _ _ hwv, tree_record hang _ _ _ hw, hkind, Ordered.toList_set]
        generalize hT : (fun f : CellId × Value =>
          tree hang (path ++ [.key f.1]) (fieldHint hint (Value.record fields).kind? f.1 (emptied f.2)) f.2) = T
        have hfresh : tree hang (path ++ [.key l]) (stepHint hint (.record (fields.set l trivial x)) (.key l) x) x =
            T (l, x) := by
          rw [← hT]
          simp only [stepHint, hkind]
        rw [hfresh]
        generalize Sorted.landing l fields.toList = land at h1 h2 h3
        obtain ⟨i, rep⟩ := land
        cases rep with
        | false =>
          simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at h2 ⊢
          have := set_between T (label path hint (.record fields))
            (label path hint (.record (fields.set l trivial x))) fields.toList i i h1 h1 (T (l, x))
          rw [h2]
          show Tree.Edit.apply _ _ = _
          simpa using this
        | true =>
          obtain ⟨c, hc, hf⟩ := h3 rfl
          have hlt : i < fields.toList.length := (List.getElem?_eq_some_iff.mp hc).1
          simp only [ite_true] at h2 ⊢
          cases inner with
          | none =>
            have := set_between T (label path hint (.record fields))
              (label path hint (.record (fields.set l trivial x))) fields.toList i (i + 1) h1 hlt (T (l, x))
            rw [h2]
            show Tree.Edit.apply _ _ = _
            simpa using this
          | some es =>
            obtain ⟨c0, hstep, hemp, hrun⟩ := hinner es rfl
            have same : c0 = c := by
              simp only [Value.step?, Value.field?, Ordered.get?_eq, hf, Option.map_some, Option.some.injEq] at hstep
              exact hstep.symm
            subst same
            have hsh : shallow (.record (fields.set l trivial x)) = shallow (.record fields) := by
              simp only [shallow]
              refine congrArg Value.record (Ordered.toList_inj _ _ ?_)
              simp only [Ordered.toList_mapValues, Ordered.toList_set]
              rw [h2, map_replace (fun f : CellId × Value => (f.1, emptied f.2)) fields.toList i (l, c0) (l, x) hc
                (by simp [hemp])]
            have hrun' : run (Tree.edits Label) es (T (l, c0)) = T (l, x) := by
              rw [← hT]
              simp only [stepHint] at hrun
              simp only [hemp]
              exact hrun
            have inner_ := set_inner T (label path hint (.record fields)) fields.toList i l c0 x hc es hrun'
            have len : ((fields.toList.take i ++ (l, x) :: fields.toList.drop (i + 1)).map T).length = fields.toList.length := by
              simp
              omega
            cases hr : reads (shallow (.record (fields.set l trivial x))) with
            | true =>
              simp only [ite_true]
              rw [run_append_single, inner_, h2, ← len]
              exact relabel _ _ _
            | false =>
              have hlab : label path hint (.record (fields.set l trivial x)) =
                  label path hint (.record fields) := by
                simp only [label, labelOf, hsh] at hr ⊢
                simp [hr]
              simp only [Bool.false_eq_true, ite_false, List.append_nil, hlab]
              rw [inner_, h2]

/-- The edits for a step taken away take the tree to the tree of the value
after, if taking it away leaves the value's kind. -/
theorem removeEdits_ok (path : Path) (hint : Hint) (v v' : Value) (s : TreeStep) (hw : v.withoutStep s = some v')
    (hkind : v'.kind? = v.kind?) :
    run (Tree.edits Label) (removeEdits hang path hint v v' s) (tree hang path hint v) = tree hang path hint v' := by
  unfold removeEdits
  cases hwh : (whole (shallow v) || whole (shallow v')) with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    obtain ⟨hv, hv'⟩ : whole (shallow v) = false ∧ whole (shallow v') = false := by simpa using hwh
    cases v <;> cases s <;> simp only [Value.withoutStep, Option.some.injEq, reduceCtorEq] at hw
    · rename_i items p
      subst hw
      show Tree.Edit.apply _ _ = _
      rw [tree_list, tree_list, Ordered.toList_erase]
      simp only [Tree.Edit.apply]
      have := keptWhere_ok (fun f => tree hang (path ++ [.element f.1]) (itemHint hint) f.2)
        (fun f : Position × Value => f.1 != p) items.toList []
      simp only [List.length_nil, List.nil_append] at this
      rw [this]
    · rename_i fields l
      subst hw
      show Tree.Edit.apply _ _ = _
      rw [tree_record hang _ _ _ hv, tree_record hang _ _ _ hv', hkind, Ordered.toList_erase]
      simp only [Tree.Edit.apply]
      have := keptWhere_ok
        (fun f => tree hang (path ++ [.key f.1]) (fieldHint hint (Value.record fields).kind? f.1 (emptied f.2)) f.2)
        (fun f : CellId × Value => f.1 != l) fields.toList []
      simp only [List.length_nil, List.nil_append] at this
      rw [this]

/-- A write more than a step in, as the write a step in, set back. -/
theorem put_deep_eq (v : Value) (s r : TreeStep) (rest : TreePath) (w : Option Value) :
    v.put (s :: r :: rest) w =
      (v.step? s).bind fun c => (c.put (r :: rest) w).bind fun c' => v.setStep s c' :=
  Value.put_deep_eq v s r rest w

/-- Rewriting is right: it gives the value the write does, with edits that
take the tree to that value's; and it declines where the write does. -/
theorem rewrite_ok : ∀ (rel : TreePath) (path : Path) (hint : Hint) (v : Value) (w : Option Value),
    match rewrite hang path hint v rel w with
    | some (v', es) => v.put rel w = some v' ∧ run (Tree.edits Label) es (tree hang path hint v) = tree hang path hint v'
    | none => v.put rel w = none
  | [], _, _, _, some _ => ⟨rfl, rfl⟩
  | [], _, _, _, none => rfl
  | [s], path, hint, v, some new => by
    simp only [rewrite]
    rcases h : v.setStep s new with _ | v'
    · exact h
    · simp only [Option.map_some]
      refine ⟨h, ?_⟩
      by_cases hs : s = .key Kinds.isa
      · simp only [hs, beq_self_eq_true, ite_true]
        rfl
      · have hb : (s == TreeStep.key Kinds.isa) = false := by simpa using hs
        simp only [hb, Bool.false_eq_true, ite_false]
        exact setEdits_ok hang path hint v v' s new h (kind_setStep v s new v' h hs) none (fun _ e => by cases e)
  | [s], path, hint, v, none => by
    simp only [rewrite]
    rcases h : v.withoutStep s with _ | v'
    · exact h
    · simp only [Option.map_some]
      refine ⟨h, ?_⟩
      by_cases hs : s = .key Kinds.isa
      · simp only [hs, beq_self_eq_true, ite_true]
        rfl
      · have hb : (s == TreeStep.key Kinds.isa) = false := by simpa using hs
        simp only [hb, Bool.false_eq_true, ite_false]
        exact removeEdits_ok hang path hint v v' s h (kind_withoutStep v s v' h hs)
  | s :: r :: rest, path, hint, v, w => by
    simp only [rewrite]
    rw [put_deep_eq]
    cases hs : v.step? s with
    | none => rfl
    | some c =>
      have ih := rewrite_ok (r :: rest) (path ++ [s.step]) (stepHint hint v s c) c w
      rcases hr : rewrite hang (path ++ [s.step]) (stepHint hint v s c) c (r :: rest) w with _ | ⟨c', es⟩
      · simp only [hr] at ih ⊢
        simp [ih]
      · simp only [hr] at ih ⊢
        obtain ⟨hput, hrun⟩ := ih
        simp only [Option.bind_some, hput]
        rcases h : v.setStep s c' with _ | v'
        · simp only [Option.map_none]
        · simp only [Option.map_some]
          obtain ⟨_, nc, nc'⟩ := Value.put_other c r rest w c' hput
          exact ⟨trivial, setEdits_ok hang path hint v v' s c' h (kind_setStep_deep v s c c' v' hs h nc nc') (some es)
            fun es' e => by
              cases e
              exact ⟨c, hs, emptied_put c r rest w c' hput, hrun⟩⟩

end Progred.Derived
