import Progred.Derived.Tree
import Progred.Cells

/-!
A value's tree, hung with definitions: under a cell that's drawn open, its
definition's tree; under a parameter, its definition's, of which its type
is drawn. So the tree is a function of the value, the definitions and the
folds, and an edit of any of them is an edit of the tree.

A write goes where it lands (`rewrite`). An edit of the definitions or the
folds walks the tree for its cells (`relink`): one that opens or closes, or
whose definition is written, has what hangs under it made again; one that
stays as it is is walked on into. `treed_ok` is the law.
-/

open Deui

namespace Progred.Derived

open Display (Hint emptied shallow)

/-! ## Definitions -/

abbrev Cells := Std.TreeMap CellId Value

abbrev cellsEdits : EditStructure := ⟨Cells, Model.CellsEdit, Model.CellsEdit.apply⟩

/-- The library's definitions, by cell. -/
def table : Cells := Builtin.library.foldr (fun (c, v) m => m.insert c v) {}

/-- A cell's definition: the document's, else the library's. -/
def lookup (cells : Cells) (c : CellId) : Option Value := (cells[c]?).orElse fun _ => table[c]?

/-- Whether an edit of the definitions writes a cell. -/
def writes (c : CellId) : Model.CellsEdit → Bool
  | .set x _ => x == c
  | .all _ => true

/-- A cell no edit of a run writes has the definition it had. -/
theorem cells_untouched (ces : List Model.CellsEdit) (cells : Cells) (c : CellId)
    (h : ces.any (writes c) = false) : (run cellsEdits ces cells)[c]? = cells[c]? := by
  induction ces generalizing cells with
  | nil => rfl
  | cons ce rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    show (run cellsEdits rest (Model.CellsEdit.apply ce cells))[c]? = _
    rw [ih _ h.2]
    cases ce with
    | all new => simp [writes] at h
    | set x v =>
      have ne : c ≠ x := fun e => by simp [writes, e] at h
      simp only [Model.CellsEdit.apply, Model.defined_other cells x v c ne]

/-! ## What hangs under a cell -/

/-- What a tree is hung with: the definitions, and the folds the user set,
by path, true for closed. -/
structure Links where
  cells : Cells
  folds : List (Path × Bool)

/-- Whether a cell is drawn open at a path: as the user set it, else open
when it has a definition of the document's that's more than a name, isn't
inside another cell's definition, and is the root, a list's element, an
evaluation's expression, or a field of a record with no kind. -/
def isOpen (ln : Links) (path : Path) (c : CellId) (plain : Bool) : Bool :=
  match ln.folds.find? (·.1 == path) with
  | some (_, closed) => !closed && (lookup ln.cells c).isSome
  | none =>
    let more := match ln.cells[c]? with
      | some (.record [(l, _)]) => l != Kinds.name
      | some _ => true
      | none => false
    more && !(path.contains .follow) &&
      match path.getLast? with
      | none | some (.element _) => true
      | some (.key l) => l == Kinds.expression || (l != Kinds.isa && plain)
      | some .follow => false

/-- Whether a cell has its definition hung under it, by how it's drawn: a
parameter always, for its type; a value where it's drawn open. -/
def opens (ln : Links) (path : Path) (hint : Hint) (c : CellId) : Bool :=
  match hint with
  | .param => true
  | .value plain => isOpen ln path c plain
  | .params => isOpen ln path c false
  | .entries => isOpen ln path c false
  | .body => isOpen ln path c false
  | _ => false

/-- How a definition hung under a cell is drawn. -/
def linkHint : Hint → Hint
  | .param => .paramType
  | _ => .value false

/-- The definition hung under a cell, if one is. -/
def target (ln : Links) (path : Path) (hint : Hint) (c : CellId) : Option Value :=
  if opens ln path hint c then lookup ln.cells c else none

/-- What hangs under a cell: its definition's tree, with what hangs under
the cells in that, as far as `n` definitions in. -/
def linked (ln : Links) : Nat → Path → Hint → CellId → List (Tree Label)
  | 0, _, _, _ => []
  | n + 1, path, hint, c =>
    match target ln path hint c with
    | some d => [tree (linked ln n) (path ++ [.follow]) (linkHint hint) d]
    | none => []

/-- How many definitions in a tree goes: more than cells are opened
inside one another. -/
def follows : Nat := 32

/-! ## Links made again -/

section relink

variable (inner : Label → List (Tree Label) → List (Tree.Edit Label))

mutual
/-- The edits of a tree for its cells, each as `inner` says, from the
cell's label and what hangs under it. A subtree with no cell edited gives
none. -/
def relinkTree : Tree Label → List (Tree.Edit Label)
  | .node l kids =>
    match l.value with
    | .cell _ => inner l kids
    | _ =>
      let runs := relinkKids kids
      if runs.isEmpty then [] else [.each runs]

def relinkKids : List (Tree Label) → List (List (Tree.Edit Label))
  | [] => []
  | k :: ks =>
    let run := relinkTree k
    let rest := relinkKids ks
    if run.isEmpty && rest.isEmpty then [] else run :: rest
end

variable (hang hang' : Path → Hint → CellId → List (Tree Label))

/-- A kid's run and the runs of the kids after it, applied, where each
takes its own where it goes. -/
theorem relinkKids_cons (k k' : Tree Label) (ks ks' : List (Tree Label))
    (hk : run (Tree.edits Label) (relinkTree inner k) k = k')
    (ih : Tree.Edit.applyEach (relinkKids inner ks) ks = ks') :
    Tree.Edit.applyEach (relinkKids inner (k :: ks)) (k :: ks) = k' :: ks' := by
  simp only [relinkKids]
  cases hn : ((relinkTree inner k).isEmpty && (relinkKids inner ks).isEmpty) with
  | true =>
    obtain ⟨h1, h2⟩ : relinkTree inner k = [] ∧ relinkKids inner ks = [] := by simpa using hn
    rw [h1] at hk
    rw [h2, Tree.Edit.applyEach_nil] at ih
    simp only [ite_true, Tree.Edit.applyEach_nil]
    rw [← ih]
    exact congrArg (· :: ks) hk
  | false =>
    simp only [Bool.false_eq_true, ite_false, Tree.Edit.applyEach, Tree.Edit.applyRun_eq]
    rw [hk, ih]

/-- A node that isn't a cell, with its kids' runs applied. -/
theorem relink_node (l : Label) (ks ks' : List (Tree Label)) (hl : ∀ c, l.value ≠ .cell c)
    (h : Tree.Edit.applyEach (relinkKids inner ks) ks = ks') :
    run (Tree.edits Label) (relinkTree inner (.node l ks)) (.node l ks) = .node l ks' := by
  have step : relinkTree inner (.node l ks) =
      if (relinkKids inner ks).isEmpty then [] else [.each (relinkKids inner ks)] := by
    rw [relinkTree]
    cases hv : l.value with
    | cell c => exact absurd hv (hl c)
    | blob _ => rfl
    | list _ => rfl
    | record _ => rfl
  rw [step]
  cases he : (relinkKids inner ks).isEmpty with
  | true =>
    have none_ : relinkKids inner ks = [] := by simpa using he
    rw [none_, Tree.Edit.applyEach_nil] at h
    simp only [ite_true]
    show Tree.node l ks = _
    rw [h]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    show Tree.Edit.apply (.each (relinkKids inner ks)) (.node l ks) = _
    simp only [Tree.Edit.apply, h]

theorem label_not_cell (path : Path) (hint : Hint) (v : Value) (hv : ∀ c, v ≠ .cell c) :
    ∀ c, (label path hint v).value ≠ .cell c := by
  intro c
  cases v with
  | cell x => exact absurd rfl (hv x)
  | blob _ => intro e; cases e
  | list _ => intro e; cases e
  | record _ => intro e; cases e

mutual
/-- Relinking takes a value's tree hung one way to its tree hung another,
if `inner` takes each cell there. -/
theorem relinkTree_ok
    (hinner : ∀ path hint c, run (Tree.edits Label)
        (relinkTree inner (tree hang path hint (.cell c))) (tree hang path hint (.cell c)) =
      tree hang' path hint (.cell c)) :
    ∀ (v : Value) (path : Path) (hint : Hint),
      run (Tree.edits Label) (relinkTree inner (tree hang path hint v)) (tree hang path hint v) =
        tree hang' path hint v
  | .cell c, path, hint => hinner path hint c
  | .blob b, path, hint => by
    rw [tree, tree]
    exact relink_node inner _ [] [] (label_not_cell path hint (.blob b) (fun c e => by cases e)) rfl
  | .list items, path, hint => by
    rw [tree, tree]
    exact relink_node inner _ _ _ (label_not_cell path hint (.list items) (fun c e => by cases e))
      (relinkItems_ok hinner items path (itemHint hint))
  | .record fields, path, hint => by
    rw [tree, tree]
    cases hleaf : (label path hint (.record fields)).leaf with
    | true =>
      simp only [ite_true]
      exact relink_node inner _ [] [] (label_not_cell path hint (.record fields) (fun c e => by cases e)) rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact relink_node inner _ _ _ (label_not_cell path hint (.record fields) (fun c e => by cases e))
        (relinkFields_ok hinner fields path hint _)

theorem relinkItems_ok
    (hinner : ∀ path hint c, run (Tree.edits Label)
        (relinkTree inner (tree hang path hint (.cell c))) (tree hang path hint (.cell c)) =
      tree hang' path hint (.cell c)) :
    ∀ (items : List (Position × Value)) (path : Path) (hint : Hint),
      Tree.Edit.applyEach (relinkKids inner (itemTrees hang path hint items)) (itemTrees hang path hint items) =
        itemTrees hang' path hint items
  | [], _, _ => by
    simp only [itemTrees]
    rfl
  | (p, x) :: rest, path, hint => by
    simp only [itemTrees]
    exact relinkKids_cons inner _ _ _ _ (relinkTree_ok hinner x _ _) (relinkItems_ok hinner rest path hint)

theorem relinkFields_ok
    (hinner : ∀ path hint c, run (Tree.edits Label)
        (relinkTree inner (tree hang path hint (.cell c))) (tree hang path hint (.cell c)) =
      tree hang' path hint (.cell c)) :
    ∀ (fields : List (CellId × Value)) (path : Path) (hint : Hint) (kind : Option CellId),
      Tree.Edit.applyEach (relinkKids inner (fieldTrees hang path hint kind fields))
          (fieldTrees hang path hint kind fields) =
        fieldTrees hang' path hint kind fields
  | [], _, _, _ => by
    simp only [fieldTrees]
    rfl
  | (l, x) :: rest, path, hint, kind => by
    simp only [fieldTrees]
    exact relinkKids_cons inner _ _ _ _ (relinkTree_ok hinner x _ _) (relinkFields_ok hinner rest path hint kind)
end

end relink

/-- The edits of a cell's node when what the tree is hung with changes:
`touched` says whether a cell's definition was written. A cell that's hung
before and after with the definition it had is walked on into; any other
whose hanging changes has it made again. -/
def relinkCell (ln ln' : Links) (touched : CellId → Bool) :
    Nat → Label → List (Tree Label) → List (Tree.Edit Label)
  | 0, _, _ => []
  | n + 1, l, kids =>
    match l.value with
    | .cell c =>
      match target ln l.path l.hint c, target ln' l.path l.hint c, kids with
      | none, none, _ => []
      | some _, some _, [kid] =>
        if touched c then [.replace (tree (linked ln' (n + 1)) l.path l.hint (.cell c))]
        else (relinkTree (relinkCell ln ln' touched n) kid).map (.kid 0)
      | _, _, _ => [.replace (tree (linked ln' (n + 1)) l.path l.hint (.cell c))]
    | _ => []

theorem cell_tree (hang : Path → Hint → CellId → List (Tree Label)) (path : Path) (hint : Hint) (c : CellId) :
    tree hang path hint (.cell c) =
      .node { label path hint (.cell c) with opened := !(hang path hint c).isEmpty } (hang path hint c) := by
  rw [tree]

/-- A cell's node, relinked, is the node hung the new way: if a cell that
isn't touched has the definition it had. -/
theorem relinkCell_ok (ln ln' : Links) (touched : CellId → Bool)
    (hsame : ∀ c, touched c = false → lookup ln'.cells c = lookup ln.cells c) :
    ∀ (n : Nat) (path : Path) (hint : Hint) (c : CellId),
      run (Tree.edits Label)
          (relinkTree (relinkCell ln ln' touched n) (tree (linked ln n) path hint (.cell c)))
          (tree (linked ln n) path hint (.cell c)) =
        tree (linked ln' n) path hint (.cell c)
  | 0, path, hint, c => by
    rw [cell_tree, cell_tree, relinkTree]
    rfl
  | n + 1, path, hint, c => by
    have ih := relinkTree_ok (relinkCell ln ln' touched n) (linked ln n) (linked ln' n)
      (relinkCell_ok ln ln' touched hsame n)
    rw [cell_tree (linked ln (n + 1)), relinkTree]
    simp only [label, labelOf, shallow, relinkCell]
    cases ht : target ln path hint c with
    | none =>
      have lk : linked ln (n + 1) path hint c = [] := by simp only [linked, ht]
      rw [lk]
      cases ht' : target ln' path hint c with
      | none =>
        have lk' : linked ln' (n + 1) path hint c = [] := by simp only [linked, ht']
        rw [cell_tree (linked ln' (n + 1)), lk']
        rfl
      | some d' => rfl
    | some d =>
      have lk : linked ln (n + 1) path hint c = [tree (linked ln n) (path ++ [.follow]) (linkHint hint) d] := by
        simp only [linked, ht]
      rw [lk]
      cases ht' : target ln' path hint c with
      | none => rfl
      | some d' =>
        cases htc : touched c with
        | true => rfl
        | false =>
          have same : d' = d := by
            simp only [target] at ht ht'
            split at ht <;> split at ht' <;> simp_all [hsame c htc]
          subst same
          have lk' : linked ln' (n + 1) path hint c =
              [tree (linked ln' n) (path ++ [.follow]) (linkHint hint) d'] := by simp only [linked, ht']
          rw [cell_tree (linked ln' (n + 1)), lk']
          have step := Tree.run_kid
            ({ label path hint (.cell c) with opened := true } : Label)
            [] (tree (linked ln n) (path ++ [.follow]) (linkHint hint) d') []
            (relinkTree (relinkCell ln ln' touched n) (tree (linked ln n) (path ++ [.follow]) (linkHint hint) d'))
          rw [ih d' (path ++ [Step.follow]) (linkHint hint)] at step
          exact step

/-! ## The tree, as an incremental function -/

/-- What a part is drawn under: what of the editor's state it's drawn
with, and the definitions. -/
abbrev Under : EditStructure := prod (latest Display.Seen) (runs cellsEdits)

def links (u : Under.Value) : Links := ⟨u.2, u.1.folds⟩

/-- What a tree is of: where it starts, how the value there is drawn, and
the value. -/
structure Seed where
  path : Path
  hint : Hint
  value : Value

/-- An edit of what a tree is of: another altogether, or a write in its
value. -/
inductive Seed.Edit where
  | replace (seed : Seed)
  | write (rel : List Step) (w : Option Value)

def Seed.Edit.apply : Seed.Edit → Seed → Seed
  | .replace seed, _ => seed
  | .write rel w, seed => { seed with value := seed.value.written rel w }

abbrev Seeds : EditStructure := ⟨Seed, Seed.Edit, Seed.Edit.apply⟩

/-- A seed's tree, hung with definitions. -/
def Seed.tree (hang : Path → Hint → CellId → List (Tree Label)) (seed : Seed) : Tree Label :=
  Derived.tree hang seed.path seed.hint seed.value

/-- A run of edits of a seed, as the seed after and the edits of its tree:
a write where it lands, another seed as its tree. -/
def reseeds (hang : Path → Hint → CellId → List (Tree Label)) :
    List Seed.Edit → Seed → List (Tree.Edit Label) × Seed
  | [], seed => ([], seed)
  | .replace seed' :: es, _ =>
    let rest := reseeds hang es seed'
    (.replace (seed'.tree hang) :: rest.1, rest.2)
  | .write rel w :: es, seed =>
    match rewrite hang seed.path seed.hint seed.value rel w with
    | some (v', ed) =>
      let rest := reseeds hang es { seed with value := v' }
      (ed ++ rest.1, rest.2)
    | none => reseeds hang es seed

theorem reseeds_ok (hang : Path → Hint → CellId → List (Tree Label)) :
    ∀ (es : List Seed.Edit) (seed : Seed),
      (reseeds hang es seed).2 = run Seeds es seed ∧
        run (Tree.edits Label) (reseeds hang es seed).1 (seed.tree hang) = (run Seeds es seed).tree hang
  | [], _ => ⟨rfl, rfl⟩
  | .replace seed' :: es, seed => by
    obtain ⟨r1, r2⟩ := reseeds_ok hang es seed'
    exact ⟨r1, r2⟩
  | .write rel w :: es, seed => by
    have h := rewrite_ok hang rel seed.path seed.hint seed.value w
    have e : run Seeds (.write rel w :: es) seed = run Seeds es { seed with value := seed.value.written rel w } := rfl
    rw [e]
    simp only [reseeds]
    cases hr : rewrite hang seed.path seed.hint seed.value rel w with
    | none =>
      rw [hr] at h
      have same : seed.value.written rel w = seed.value := by simp [Value.written, h]
      rw [same]
      exact reseeds_ok hang es seed
    | some made =>
      obtain ⟨v', ed⟩ := made
      rw [hr] at h
      have to : seed.value.written rel w = v' := by simp [Value.written, h.1]
      rw [to]
      obtain ⟨r1, r2⟩ := reseeds_ok hang es { seed with value := v' }
      refine ⟨r1, ?_⟩
      show run (Tree.edits Label) (ed ++ _) _ = _
      rw [run_append]
      have step : run (Tree.edits Label) ed (seed.tree hang) = ({ seed with value := v' } : Seed).tree hang := h.2
      rw [step, r2]

/-- Whether a run of edits of the definitions writes a cell. -/
def touchedBy (ces : List Model.CellsEdit) (c : CellId) : Bool := ces.any (writes c)

/-! ### A tree no edit reaches -/

section same

variable (hang hang' : Path → Hint → CellId → List (Tree Label)) (quiet : Label → Prop)

mutual
/-- A value's tree is the same hung two ways, if each of its cells is:
`quiet` is something that holds of every label in it. -/
theorem tree_same
    (hcell : ∀ p h c, (∀ l ∈ Tree.labels (tree hang p h (.cell c)), quiet l) →
      tree hang' p h (.cell c) = tree hang p h (.cell c)) :
    ∀ (v : Value) (p : Path) (h : Hint), (∀ l ∈ Tree.labels (tree hang p h v), quiet l) →
      tree hang' p h v = tree hang p h v
  | .cell c, p, h, hq => hcell p h c hq
  | .blob b, p, h, _ => by rw [tree, tree]
  | .list items, p, h, hq => by
    rw [tree] at hq
    rw [tree, tree, itemTrees_same hcell items p (itemHint h) fun l hl => hq l (by simp [Tree.labels_node, hl])]
  | .record fields, p, h, hq => by
    rw [tree] at hq
    rw [tree, tree]
    cases hleaf : (label p h (.record fields)).leaf with
    | true => simp only [ite_true]
    | false =>
      simp only [hleaf, Bool.false_eq_true, ite_false] at hq ⊢
      rw [fieldTrees_same hcell fields p h _ fun l hl => hq l (by simp [Tree.labels_node, hl])]

theorem itemTrees_same
    (hcell : ∀ p h c, (∀ l ∈ Tree.labels (tree hang p h (.cell c)), quiet l) →
      tree hang' p h (.cell c) = tree hang p h (.cell c)) :
    ∀ (items : List (Position × Value)) (p : Path) (h : Hint),
      (∀ l ∈ Tree.labelsAll (itemTrees hang p h items), quiet l) → itemTrees hang' p h items = itemTrees hang p h items
  | [], _, _, _ => by simp only [itemTrees]
  | (q, x) :: rest, p, h, hq => by
    simp only [itemTrees] at hq ⊢
    rw [tree_same hcell x _ _ fun l hl => hq l (by simp [Tree.labelsAll_cons, hl]),
      itemTrees_same hcell rest p h fun l hl => hq l (by simp [Tree.labelsAll_cons, hl])]

theorem fieldTrees_same
    (hcell : ∀ p h c, (∀ l ∈ Tree.labels (tree hang p h (.cell c)), quiet l) →
      tree hang' p h (.cell c) = tree hang p h (.cell c)) :
    ∀ (fields : List (CellId × Value)) (p : Path) (h : Hint) (kind : Option CellId),
      (∀ l ∈ Tree.labelsAll (fieldTrees hang p h kind fields), quiet l) →
        fieldTrees hang' p h kind fields = fieldTrees hang p h kind fields
  | [], _, _, _, _ => by simp only [fieldTrees]
  | (f, x) :: rest, p, h, kind, hq => by
    simp only [fieldTrees] at hq ⊢
    rw [tree_same hcell x _ _ fun l hl => hq l (by simp [Tree.labelsAll_cons, hl]),
      fieldTrees_same hcell rest p h kind fun l hl => hq l (by simp [Tree.labelsAll_cons, hl])]
end

end same

section under

variable (hang : Path → Hint → CellId → List (Tree Label))

mutual
/-- Every node of a value's tree is at the value or under it, if what
hangs under each cell is under the cell. -/
theorem tree_under (hh : ∀ p h c, ∀ l ∈ Tree.labelsAll (hang p h c), p <+: l.path) :
    ∀ (v : Value) (p : Path) (h : Hint), ∀ l ∈ Tree.labels (tree hang p h v), p <+: l.path
  | .cell c, p, h, l, hl => by
    rw [cell_tree, Tree.labels_node] at hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact List.prefix_refl _
    · exact hh p h c l hl
  | .blob b, p, h, l, hl => by
    rw [tree, Tree.labels_node] at hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact List.prefix_refl _
    · simp [Tree.labelsAll] at hl
  | .list items, p, h, l, hl => by
    rw [tree, Tree.labels_node] at hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact List.prefix_refl _
    · exact itemTrees_under hh items p (itemHint h) l hl
  | .record fields, p, h, l, hl => by
    rw [tree, Tree.labels_node] at hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact List.prefix_refl _
    · split at hl
      · simp [Tree.labelsAll] at hl
      · exact fieldTrees_under hh fields p h _ l hl

theorem itemTrees_under (hh : ∀ p h c, ∀ l ∈ Tree.labelsAll (hang p h c), p <+: l.path) :
    ∀ (items : List (Position × Value)) (p : Path) (h : Hint),
      ∀ l ∈ Tree.labelsAll (itemTrees hang p h items), p <+: l.path
  | [], _, _, l, hl => by simp [itemTrees, Tree.labelsAll] at hl
  | (q, x) :: rest, p, h, l, hl => by
    simp only [itemTrees, Tree.labelsAll_cons, List.mem_append] at hl
    rcases hl with hl | hl
    · exact (List.prefix_append p [.element q]).trans (tree_under hh x _ _ l hl)
    · exact itemTrees_under hh rest p h l hl

theorem fieldTrees_under (hh : ∀ p h c, ∀ l ∈ Tree.labelsAll (hang p h c), p <+: l.path) :
    ∀ (fields : List (CellId × Value)) (p : Path) (h : Hint) (kind : Option CellId),
      ∀ l ∈ Tree.labelsAll (fieldTrees hang p h kind fields), p <+: l.path
  | [], _, _, _, l, hl => by simp [fieldTrees, Tree.labelsAll] at hl
  | (f, x) :: rest, p, h, kind, l, hl => by
    simp only [fieldTrees, Tree.labelsAll_cons, List.mem_append] at hl
    rcases hl with hl | hl
    · exact (List.prefix_append p [.key f]).trans (tree_under hh x _ _ l hl)
    · exact fieldTrees_under hh rest p h kind l hl
end

/-- A node is over another when the other's path goes on from its own. -/
def Label.over (a b : Label) : Prop := a.path <+: b.path

mutual
/-- Every node of a value's tree has the nodes under it at paths that go
on from its own, if that's so of what hangs under each cell. -/
theorem tree_nested (hh : ∀ p h c, ∀ l ∈ Tree.labelsAll (hang p h c), p <+: l.path)
    (hn : ∀ p h c, Tree.nestedAll Label.over (hang p h c)) :
    ∀ (v : Value) (p : Path) (h : Hint), Tree.nested Label.over (tree hang p h v)
  | .cell c, p, h => by
    rw [cell_tree]
    simp only [Tree.nested]
    exact ⟨fun x hx => hh p h c x hx, hn p h c⟩
  | .blob b, p, h => by
    rw [tree]
    simp [Tree.nested, Tree.nestedAll, Tree.labelsAll]
  | .list items, p, h => by
    rw [tree]
    simp only [Tree.nested]
    exact ⟨fun x hx => itemTrees_under hang hh items p (itemHint h) x hx, itemTrees_nested hh hn items p (itemHint h)⟩
  | .record fields, p, h => by
    rw [tree]
    simp only [Tree.nested]
    split
    · simp [Tree.nestedAll, Tree.labelsAll]
    · exact ⟨fun x hx => fieldTrees_under hang hh fields p h _ x hx, fieldTrees_nested hh hn fields p h _⟩

theorem itemTrees_nested (hh : ∀ p h c, ∀ l ∈ Tree.labelsAll (hang p h c), p <+: l.path)
    (hn : ∀ p h c, Tree.nestedAll Label.over (hang p h c)) :
    ∀ (items : List (Position × Value)) (p : Path) (h : Hint), Tree.nestedAll Label.over (itemTrees hang p h items)
  | [], _, _ => by simp [itemTrees, Tree.nestedAll]
  | (q, x) :: rest, p, h => by
    simp only [itemTrees, Tree.nestedAll]
    exact ⟨tree_nested hh hn x _ _, itemTrees_nested hh hn rest p h⟩

theorem fieldTrees_nested (hh : ∀ p h c, ∀ l ∈ Tree.labelsAll (hang p h c), p <+: l.path)
    (hn : ∀ p h c, Tree.nestedAll Label.over (hang p h c)) :
    ∀ (fields : List (CellId × Value)) (p : Path) (h : Hint) (kind : Option CellId),
      Tree.nestedAll Label.over (fieldTrees hang p h kind fields)
  | [], _, _, _ => by simp [fieldTrees, Tree.nestedAll]
  | (f, x) :: rest, p, h, kind => by
    simp only [fieldTrees, Tree.nestedAll]
    exact ⟨tree_nested hh hn x _ _, fieldTrees_nested hh hn rest p h kind⟩
end

end under

/-- What hangs under a cell is under the cell. -/
theorem linked_under (ln : Links) : ∀ (n : Nat) (p : Path) (h : Hint) (c : CellId),
    ∀ l ∈ Tree.labelsAll (linked ln n p h c), p <+: l.path
  | 0, _, _, _, l, hl => by simp [linked, Tree.labelsAll] at hl
  | n + 1, p, h, c, l, hl => by
    simp only [linked] at hl
    cases ht : target ln p h c with
    | none => simp [ht, Tree.labelsAll] at hl
    | some d =>
      simp only [ht, Tree.labelsAll_cons, List.mem_append] at hl
      rcases hl with hl | hl
      · exact (List.prefix_append p [.follow]).trans (tree_under (linked ln n) (linked_under ln n) d _ _ l hl)
      · simp [Tree.labelsAll] at hl

/-- A cell is hung the same by two sets of links that agree on the fold
where it is and on its definition. -/
theorem target_same (ln ln' : Links) (p : Path) (h : Hint) (c : CellId)
    (hfolds : ln'.folds.find? (·.1 == p) = ln.folds.find? (·.1 == p))
    (hc : ln'.cells[c]? = ln.cells[c]?) : target ln' p h c = target ln p h c := by
  have look : lookup ln'.cells c = lookup ln.cells c := by simp only [lookup, hc]
  have open_ : ∀ plain, isOpen ln' p c plain = isOpen ln p c plain := by
    intro plain
    simp only [isOpen, hfolds, look, hc]
  have opens_ : opens ln' p h c = opens ln p h c := by
    cases h <;> simp only [opens, open_]
  simp only [target, opens_, look]

/-- A value's tree is the same hung by two sets of links, if they hang
every cell in it the same: nothing in it is opened, shut or redefined. -/
theorem linked_same (ln ln' : Links) (quiet : Label → Prop)
    (htarget : ∀ l c, quiet l → l.value = .cell c → target ln' l.path l.hint c = target ln l.path l.hint c) :
    ∀ (n : Nat) (v : Value) (p : Path) (h : Hint),
      (∀ l ∈ Tree.labels (tree (linked ln n) p h v), quiet l) → tree (linked ln' n) p h v = tree (linked ln n) p h v
  | 0, v, p, h, hq =>
    tree_same (linked ln 0) (linked ln' 0) quiet (fun p h c _ => by rw [cell_tree, cell_tree]; rfl) v p h hq
  | n + 1, v, p, h, hq =>
    tree_same (linked ln (n + 1)) (linked ln' (n + 1)) quiet (fun p h c hc => by
      rw [cell_tree] at hc
      have ht : target ln' p h c = target ln p h c :=
        htarget { label p h (.cell c) with opened := !(linked ln (n + 1) p h c).isEmpty } c
          (hc _ (by simp [Tree.labels_node])) rfl
      rw [cell_tree, cell_tree]
      simp only [linked, ht]
      cases hd : target ln p h c with
      | none => rfl
      | some d =>
        have inner : ∀ l ∈ Tree.labels (tree (linked ln n) (p ++ [Step.follow]) (linkHint h) d), quiet l := by
          intro l hl
          refine hc l ?_
          simp only [linked, hd, Tree.labels_node, Tree.labelsAll_cons, List.mem_cons, List.mem_append]
          exact Or.inr (Or.inl hl)
        simp only
        rw [linked_same ln ln' quiet htarget n d _ _ inner]) v p h hq

/-- What hangs under a cell is nested by path, as far in as it goes. -/
theorem linked_nested (ln : Links) : ∀ (n : Nat) (p : Path) (h : Hint) (c : CellId),
    Tree.nestedAll Label.over (linked ln n p h c)
  | 0, _, _, _ => by simp [linked, Tree.nestedAll]
  | n + 1, p, h, c => by
    simp only [linked]
    cases ht : target ln p h c with
    | none => simp [Tree.nestedAll]
    | some d =>
      simp only [Tree.nestedAll, and_true]
      exact tree_nested (linked ln n) (linked_under ln n) (linked_nested ln n) d _ _

/-! ## The tree's edits -/

/-- The tree's edits and the seed after, for an edit of what it's under
and a run of edits of the seed: its cells relinked, unless `still` says
the tree hangs as it did; then the seed's edits. `u'` is what it's under
after the edit, which whoever asks has worked out. -/
def treed.dfWith (still : Bool) (u' u : Under.Value) (seed : Seed) (t : Tree Label) (d : Under.Edit)
    (es : List Seed.Edit) : List (Tree.Edit Label) × Seed :=
  let first :=
    if still then [] else relinkTree (relinkCell (links u) (links u') (touchedBy d.2) follows) t
  let made := reseeds (linked (links u') follows) es seed
  (first ++ made.1, made.2)

/-- An edit that writes no definition and leaves the folds hangs every
tree as it was. -/
theorem still_of_calm (u : Under.Value) (d : Under.Edit) (seed : Seed) (h1 : d.2 = []) (h2 : d.1.folds = u.1.folds) :
    seed.tree (linked (links (Under.apply d u)) follows) = seed.tree (linked (links u) follows) := by
  obtain ⟨seen, cells⟩ := u
  obtain ⟨seen', ces⟩ := d
  cases h1
  show seed.tree (linked ⟨cells, seen'.folds⟩ follows) = seed.tree (linked ⟨cells, seen.folds⟩ follows)
  rw [h2]

/-- The tree's edits are right: they take the seed's tree to the tree of
the seed after its edits, hung with what it's under after its edit. -/
theorem treed_df_ok (still : Bool) (u : Under.Value) (seed : Seed) (d : Under.Edit) (es : List Seed.Edit)
    (hstill : still = true →
      seed.tree (linked (links (Under.apply d u)) follows) = seed.tree (linked (links u) follows)) :
    (treed.dfWith still (Under.apply d u) u seed (seed.tree (linked (links u) follows)) d es).2 = run Seeds es seed ∧
      run (Tree.edits Label)
          (treed.dfWith still (Under.apply d u) u seed (seed.tree (linked (links u) follows)) d es).1
          (seed.tree (linked (links u) follows)) =
        (run Seeds es seed).tree (linked (links (Under.apply d u)) follows) := by
  obtain ⟨r1, r2⟩ := reseeds_ok (linked (links (Under.apply d u)) follows) es seed
  refine ⟨r1, ?_⟩
  simp only [treed.dfWith]
  rw [run_append]
  have first : run (Tree.edits Label)
      (if still then []
        else relinkTree (relinkCell (links u) (links (Under.apply d u)) (touchedBy d.2) follows)
          (seed.tree (linked (links u) follows))) (seed.tree (linked (links u) follows)) =
      seed.tree (linked (links (Under.apply d u)) follows) := by
    cases hc : still with
    | true => exact (hstill hc).symm
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact relinkTree_ok _ _ _
        (relinkCell_ok (links u) (links (Under.apply d u)) (touchedBy d.2)
          (fun c hc => by
            show ((run cellsEdits d.2 u.2)[c]?).orElse _ = (u.2[c]?).orElse _
            rw [cells_untouched d.2 u.2 c hc]) follows) seed.value seed.path seed.hint
  rw [first]
  exact r2

end Progred.Derived
