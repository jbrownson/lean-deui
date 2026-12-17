import Progred.Derived.Tree
import Progred.Cells

/-!
A value's tree, hung with definitions: under a cell that's drawn open, its
definition's tree; under a parameter, its definition's, of which its type
is drawn. So the tree is a function of the value, the definitions and the
folds, and an edit of any of them is an edit of the tree.

A write goes where it lands (`rewrite`). An edit of the definitions or the
folds walks the tree for its cells (`relinkTree`): one that opens or
closes, or whose definition is written, has what hangs under it made
again; one that stays as it is is walked on into. The walk goes beside
notes of the tree, and passes a subtree that whoever asks says is hung as
it was. `treed_df_ok` is the law.
-/

open Deui

namespace Progred.Derived

open Display (Hint emptied shallow)

/-! ## Definitions -/

abbrev Cells := Std.ExtTreeMap CellId Value

abbrev cellsEdits : EditStructure := ⟨Cells, Model.CellsEdit, Model.CellsEdit.apply⟩

/-- The library's definitions, by cell. -/
def table : Cells := Builtin.library.foldr (fun (c, v) m => m.insert c v) {}

/-- The first definition wins, including when a library names a cell twice. -/
private theorem table_lookup (lib : Library) (c : CellId) :
    (lib.foldr (fun (k, v) (m : Cells) => m.insert k v) {})[c]? =
      (lib.find? (·.1 == c)).map Prod.snd := by
  induction lib with
  | nil => simp
  | cons entry rest ih =>
    obtain ⟨k, v⟩ := entry
    by_cases h : k = c
    · subst k; simp
    · simp [Std.ExtTreeMap.getElem?_insert, h, ih]

/-- The document first, then the extra libraries in order, then the built-ins. -/
def lookup (cells : Cells) (extra : Library) (c : CellId) : Option Value :=
  (cells[c]?).orElse fun _ =>
    ((extra.find? (·.1 == c)).map Prod.snd).orElse fun _ => table[c]?

/-- The lookup used for links and forms agrees with the editor's lookup. -/
theorem lookup_eq (doc : Document) (extra : Library) (c : CellId) :
    lookup doc.cells extra c = doc.lookup? (Library.merge extra Builtin.library) c := by
  have ht : table[c]? = (Builtin.library.find? (·.1 == c)).map Prod.snd := table_lookup _ _
  simp only [lookup, ht, Document.lookup?, Document.definition?, Library.merge, List.find?_append]
  cases extra.find? (·.1 == c) <;> rfl

/-- Whether an edit of the definitions writes a cell. -/
def writes (c : CellId) : Model.CellsEdit → Bool
  | .set x _ => x == c
  | .within x _ _ => x == c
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
    | within x steps w =>
      have ne : c ≠ x := fun e => by simp [writes, e] at h
      simp only [Model.CellsEdit.apply, Model.definedWithin_other cells x steps w c ne]

/-! ## What hangs under a cell -/

/-- What a tree is hung with: the definitions, and the folds the user set,
by path, true for closed. -/
structure Links where
  cells : Cells
  folds : List (Path × Bool)
  extra : Library

/-- Whether a cell is drawn open at a path: as the user set it, else open
when it has a definition of the document's that's more than a name, isn't
inside another cell's definition, and is the root, a list's element, an
evaluation's expression, or a field of a record with no kind. -/
def isOpen (ln : Links) (path : Path) (c : CellId) (plain : Bool) : Bool :=
  match ln.folds.find? (·.1 == path) with
  | some (_, closed) => !closed && (lookup ln.cells ln.extra c).isSome
  | none =>
    let more := match ln.cells[c]? with
      | some (.record (.cons l _ _ .nil)) => l != Kinds.name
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
  if opens ln path hint c then lookup ln.cells ln.extra c else none

/-- An explicit fold on a value wins over automatic opening. Opening
shows precisely the definition the editor would read, even in a library. -/
theorem target_fold (doc : Document) (extra : Library) (folds : List (Path × Bool))
    (path : Path) (c : CellId) (plain closed : Bool)
    (fold : folds.find? (·.1 == path) = some (path, closed)) :
    target ⟨doc.cells, folds, extra⟩ path (.value plain) c =
      if closed then none else doc.lookup? (Library.merge extra Builtin.library) c := by
  simp only [target, opens, isOpen, fold, lookup_eq doc]
  cases closed <;> cases doc.lookup? (Library.merge extra Builtin.library) c <;> rfl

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

variable {M : Type} (inner : Label → List (Tree Label) → List (Tree M) → List (Tree.Edit Label))
  (enter : Label → Bool) (miss : M → Bool)

mutual
/-- The edits of a tree for its cells, each as `inner` says, from the
cell's label, what hangs under it, and that's notes. The walk goes beside
the tree's notes, and passes a subtree `enter` doesn't hold of the top of
and whose note `miss` holds of. A subtree with no cell edited gives
none. -/
def relinkTree : Tree Label → Tree M → List (Tree.Edit Label)
  | .node l kids, .node m ns =>
    if !enter l && miss m then []
    else
      match l.value with
      | .cell _ => inner l kids ns
      | _ =>
        let runs := relinkKids kids ns
        if runs.isEmpty then [] else [.each runs]

def relinkKids : List (Tree Label) → List (Tree M) → List (List (Tree.Edit Label))
  | k :: ks, n :: ns =>
    let run := relinkTree k n
    let rest := relinkKids ks ns
    if run.isEmpty && rest.isEmpty then [] else run :: rest
  | _, _ => []
end

variable (μ : Label → M) (join : M → M → M) (hang hang' : Path → Hint → CellId → List (Tree Label))

/-- A kid's run and the runs of the kids after it, applied, where each
takes its own where it goes. -/
theorem relinkKids_cons (k k' : Tree Label) (ks ks' : List (Tree Label))
    (hk : run (Tree.edits Label) (relinkTree inner enter miss k (Tree.notes μ join k)) k = k')
    (ih : Tree.Edit.applyEach (relinkKids inner enter miss ks (Tree.notesAll μ join ks)) ks = ks') :
    Tree.Edit.applyEach (relinkKids inner enter miss (k :: ks) (Tree.notesAll μ join (k :: ks))) (k :: ks) =
      k' :: ks' := by
  simp only [Tree.notesAll, relinkKids]
  cases hn : ((relinkTree inner enter miss k (Tree.notes μ join k)).isEmpty &&
      (relinkKids inner enter miss ks (Tree.notesAll μ join ks)).isEmpty) with
  | true =>
    obtain ⟨h1, h2⟩ : relinkTree inner enter miss k (Tree.notes μ join k) = [] ∧
        relinkKids inner enter miss ks (Tree.notesAll μ join ks) = [] := by simpa using hn
    rw [h1] at hk
    rw [h2, Tree.Edit.applyEach_nil] at ih
    simp only [ite_true, Tree.Edit.applyEach_nil]
    rw [← ih]
    exact congrArg (· :: ks) hk
  | false =>
    simp only [Bool.false_eq_true, ite_false, Tree.Edit.applyEach, Tree.Edit.applyRun_eq]
    rw [hk, ih]

/-- A node that isn't a cell, with its kids' runs applied: if, where it's
passed, its kids are as they were. -/
theorem relink_node (l : Label) (ks ks' : List (Tree Label)) (hl : ∀ c, l.value ≠ .cell c)
    (hskip : enter l = false → miss (Tree.top (Tree.notes μ join (.node l ks))) = true → ks' = ks)
    (h : Tree.Edit.applyEach (relinkKids inner enter miss ks (Tree.notesAll μ join ks)) ks = ks') :
    run (Tree.edits Label) (relinkTree inner enter miss (.node l ks) (Tree.notes μ join (.node l ks))) (.node l ks) =
      .node l ks' := by
  have e : Tree.notes μ join (.node l ks) =
      .node (Tree.sum join (μ l) (Tree.notesAll μ join ks)) (Tree.notesAll μ join ks) := by simp only [Tree.notes]
  rw [e] at hskip ⊢
  rw [relinkTree]
  cases hp : (!enter l && miss (Tree.sum join (μ l) (Tree.notesAll μ join ks))) with
  | true =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    simp only [ite_true]
    rw [hskip hp.1 hp.2]
    rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases he : (relinkKids inner enter miss ks (Tree.notesAll μ join ks)).isEmpty with
    | true =>
      have none_ : relinkKids inner enter miss ks (Tree.notesAll μ join ks) = [] := by simpa using he
      rw [none_, Tree.Edit.applyEach_nil] at h
      simp only [ite_true]
      show Tree.node l ks = _
      rw [h]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      show Tree.Edit.apply (.each (relinkKids inner enter miss ks (Tree.notesAll μ join ks))) (.node l ks) = _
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
/-- Relinking takes a value's tree hung one way to its tree hung another:
if `inner` takes each cell there, and a subtree that's passed is hung the
same both ways. -/
theorem relinkTree_ok
    (hinner : ∀ path hint c, run (Tree.edits Label)
        (relinkTree inner enter miss (tree hang path hint (.cell c)) (Tree.notes μ join (tree hang path hint (.cell c))))
        (tree hang path hint (.cell c)) =
      tree hang' path hint (.cell c))
    (hskip : ∀ (v : Value) (path : Path) (hint : Hint) (l : Label) (ks : List (Tree Label)),
      tree hang path hint v = .node l ks → enter l = false →
        miss (Tree.top (Tree.notes μ join (.node l ks))) = true → tree hang' path hint v = tree hang path hint v) :
    ∀ (v : Value) (path : Path) (hint : Hint),
      run (Tree.edits Label)
          (relinkTree inner enter miss (tree hang path hint v) (Tree.notes μ join (tree hang path hint v)))
          (tree hang path hint v) =
        tree hang' path hint v
  | .cell c, path, hint => hinner path hint c
  | .blob b, path, hint => by
    rw [tree, tree]
    exact relink_node inner enter miss μ join _ [] [] (label_not_cell path hint (.blob b) (fun c e => by cases e))
      (fun _ _ => rfl) rfl
  | .list items, path, hint => by
    have same := hskip (.list items) path hint
    rw [tree, tree] at same
    rw [tree, tree]
    exact relink_node inner enter miss μ join _ _ _ (label_not_cell path hint (.list items) (fun c e => by cases e))
      (fun he hm => by injection same _ _ rfl he hm)
      (relinkItems_ok hinner hskip items path (itemHint hint))
  | .record fields, path, hint => by
    have same := hskip (.record fields) path hint
    rw [tree, tree] at same
    rw [tree, tree]
    cases hleaf : (label path hint (.record fields)).leaf with
    | true =>
      simp only [ite_true]
      exact relink_node inner enter miss μ join _ [] []
        (label_not_cell path hint (.record fields) (fun c e => by cases e)) (fun _ _ => rfl) rfl
    | false =>
      simp only [hleaf, Bool.false_eq_true, ite_false] at same ⊢
      exact relink_node inner enter miss μ join _ _ _
        (label_not_cell path hint (.record fields) (fun c e => by cases e))
        (fun he hm => by injection same _ _ rfl he hm)
        (relinkFields_ok hinner hskip fields path hint _)

theorem relinkItems_ok
    (hinner : ∀ path hint c, run (Tree.edits Label)
        (relinkTree inner enter miss (tree hang path hint (.cell c)) (Tree.notes μ join (tree hang path hint (.cell c))))
        (tree hang path hint (.cell c)) =
      tree hang' path hint (.cell c))
    (hskip : ∀ (v : Value) (path : Path) (hint : Hint) (l : Label) (ks : List (Tree Label)),
      tree hang path hint v = .node l ks → enter l = false →
        miss (Tree.top (Tree.notes μ join (.node l ks))) = true → tree hang' path hint v = tree hang path hint v) {allows : Position → Prop} :
    ∀ (items : Items allows) (path : Path) (hint : Hint),
      Tree.Edit.applyEach
          (relinkKids inner enter miss (itemTrees hang path hint items) (Tree.notesAll μ join (itemTrees hang path hint items)))
          (itemTrees hang path hint items) =
        itemTrees hang' path hint items
  | .nil, _, _ => by
    simp only [itemTrees]
    rfl
  | .cons p _ x rest, path, hint => by
    simp only [itemTrees]
    exact relinkKids_cons inner enter miss μ join _ _ _ _ (relinkTree_ok hinner hskip x _ _)
      (relinkItems_ok hinner hskip rest path hint)

theorem relinkFields_ok
    (hinner : ∀ path hint c, run (Tree.edits Label)
        (relinkTree inner enter miss (tree hang path hint (.cell c)) (Tree.notes μ join (tree hang path hint (.cell c))))
        (tree hang path hint (.cell c)) =
      tree hang' path hint (.cell c))
    (hskip : ∀ (v : Value) (path : Path) (hint : Hint) (l : Label) (ks : List (Tree Label)),
      tree hang path hint v = .node l ks → enter l = false →
        miss (Tree.top (Tree.notes μ join (.node l ks))) = true → tree hang' path hint v = tree hang path hint v) {allows : CellId → Prop} :
    ∀ (fields : Fields allows) (path : Path) (hint : Hint) (kind : Option CellId),
      Tree.Edit.applyEach
          (relinkKids inner enter miss (fieldTrees hang path hint kind fields)
            (Tree.notesAll μ join (fieldTrees hang path hint kind fields)))
          (fieldTrees hang path hint kind fields) =
        fieldTrees hang' path hint kind fields
  | .nil, _, _, _ => by
    simp only [fieldTrees]
    rfl
  | .cons l _ x rest, path, hint, kind => by
    simp only [fieldTrees]
    exact relinkKids_cons inner enter miss μ join _ _ _ _ (relinkTree_ok hinner hskip x _ _)
      (relinkFields_ok hinner hskip rest path hint kind)
end

end relink

/-- The edits of a cell's node when what the tree is hung with changes:
`touched` says whether a cell's definition was written. A cell that's hung
before and after with the definition it had is walked on into; any other
whose hanging changes has it made again. -/
def relinkCell {M : Type} (ln ln' : Links) (touched : CellId → Bool) (enter : Label → Bool) (miss : M → Bool) :
    Nat → Label → List (Tree Label) → List (Tree M) → List (Tree.Edit Label)
  | 0, _, _, _ => []
  | n + 1, l, kids, ns =>
    match l.value with
    | .cell c =>
      match target ln l.path l.hint c, target ln' l.path l.hint c, kids, ns with
      | none, none, _, _ => []
      | some _, some _, [kid], [nk] =>
        if touched c then [.replace (tree (linked ln' (n + 1)) l.path l.hint (.cell c))]
        else (relinkTree (relinkCell ln ln' touched enter miss n) enter miss kid nk).map (.kid 0)
      | _, _, _, _ => [.replace (tree (linked ln' (n + 1)) l.path l.hint (.cell c))]
    | _ => []

theorem cell_tree (hang : Path → Hint → CellId → List (Tree Label)) (path : Path) (hint : Hint) (c : CellId) :
    tree hang path hint (.cell c) =
      .node { label path hint (.cell c) with opened := !(hang path hint c).isEmpty } (hang path hint c) := by
  rw [tree]

/-- A cell's node, relinked, is the node hung the new way: if a cell that
isn't touched has the definition it had, and a subtree that's passed is
hung the same both ways. -/
theorem relinkCell_ok {M : Type} (ln ln' : Links) (touched : CellId → Bool) (enter : Label → Bool) (miss : M → Bool)
    (μ : Label → M) (join : M → M → M)
    (hsame : ∀ c, touched c = false → lookup ln'.cells ln'.extra c = lookup ln.cells ln.extra c)
    (hskip : ∀ (n : Nat) (v : Value) (path : Path) (hint : Hint) (l : Label) (ks : List (Tree Label)),
      tree (linked ln n) path hint v = .node l ks → enter l = false →
        miss (Tree.top (Tree.notes μ join (.node l ks))) = true →
        tree (linked ln' n) path hint v = tree (linked ln n) path hint v) :
    ∀ (n : Nat) (path : Path) (hint : Hint) (c : CellId),
      run (Tree.edits Label)
          (relinkTree (relinkCell ln ln' touched enter miss n) enter miss (tree (linked ln n) path hint (.cell c))
            (Tree.notes μ join (tree (linked ln n) path hint (.cell c))))
          (tree (linked ln n) path hint (.cell c)) =
        tree (linked ln' n) path hint (.cell c) := by
  intro n path hint c
  have same := hskip n (.cell c) path hint _ _ (cell_tree (linked ln n) path hint c)
  rw [cell_tree (linked ln n)] at same ⊢
  have e : Tree.notes μ join
        (.node { label path hint (.cell c) with opened := !(linked ln n path hint c).isEmpty } (linked ln n path hint c)) =
      .node (Tree.sum join (μ { label path hint (.cell c) with opened := !(linked ln n path hint c).isEmpty })
          (Tree.notesAll μ join (linked ln n path hint c))) (Tree.notesAll μ join (linked ln n path hint c)) := by
    simp only [Tree.notes]
  rw [e] at same ⊢
  rw [relinkTree]
  cases hp : (!enter { label path hint (.cell c) with opened := !(linked ln n path hint c).isEmpty } &&
      miss (Tree.sum join (μ { label path hint (.cell c) with opened := !(linked ln n path hint c).isEmpty })
        (Tree.notesAll μ join (linked ln n path hint c)))) with
  | true =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    simp only [ite_true]
    rw [same hp.1 hp.2]
    rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases n with
    | zero =>
      rw [cell_tree (linked ln' 0)]
      rfl
    | succ n =>
      have ih := relinkTree_ok (relinkCell ln ln' touched enter miss n) enter miss μ join (linked ln n) (linked ln' n)
        (relinkCell_ok ln ln' touched enter miss μ join hsame hskip n) (hskip n)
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
          simp only [Tree.notesAll]
          cases htc : touched c with
          | true => rfl
          | false =>
            have same' : d' = d := by
              simp only [target] at ht ht'
              split at ht <;> split at ht' <;> simp_all [hsame c htc]
            subst same'
            have lk' : linked ln' (n + 1) path hint c =
                [tree (linked ln' n) (path ++ [.follow]) (linkHint hint) d'] := by simp only [linked, ht']
            rw [cell_tree (linked ln' (n + 1)), lk']
            have step := Tree.run_kid
              ({ label path hint (.cell c) with opened := true } : Label)
              [] (tree (linked ln n) (path ++ [.follow]) (linkHint hint) d') []
              (relinkTree (relinkCell ln ln' touched enter miss n) enter miss
                (tree (linked ln n) (path ++ [.follow]) (linkHint hint) d')
                (Tree.notes μ join (tree (linked ln n) (path ++ [.follow]) (linkHint hint) d')))
            rw [ih d' (path ++ [Step.follow]) (linkHint hint)] at step
            exact step
termination_by n => n

/-! ## The tree, as an incremental function -/

/-- What a part is drawn under: what of the editor's state it's drawn
with, and the definitions. -/
abbrev Under : EditStructure := prod (latest Display.Seen) (runs cellsEdits)

def links (u : Under.Value) : Links := ⟨u.2, u.1.folds, u.1.extraLib.val⟩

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
  | write (rel : TreePath) (w : Option Value)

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
      tree hang' p h (.cell c) = tree hang p h (.cell c)) {allows : Position → Prop} :
    ∀ (items : Items allows) (p : Path) (h : Hint),
      (∀ l ∈ Tree.labelsAll (itemTrees hang p h items), quiet l) → itemTrees hang' p h items = itemTrees hang p h items
  | .nil, _, _, _ => by simp only [itemTrees]
  | .cons q _ x rest, p, h, hq => by
    simp only [itemTrees] at hq ⊢
    rw [tree_same hcell x _ _ fun l hl => hq l (by simp [Tree.labelsAll_cons, hl]),
      itemTrees_same hcell rest p h fun l hl => hq l (by simp [Tree.labelsAll_cons, hl])]

theorem fieldTrees_same
    (hcell : ∀ p h c, (∀ l ∈ Tree.labels (tree hang p h (.cell c)), quiet l) →
      tree hang' p h (.cell c) = tree hang p h (.cell c)) {allows : CellId → Prop} :
    ∀ (fields : Fields allows) (p : Path) (h : Hint) (kind : Option CellId),
      (∀ l ∈ Tree.labelsAll (fieldTrees hang p h kind fields), quiet l) →
        fieldTrees hang' p h kind fields = fieldTrees hang p h kind fields
  | .nil, _, _, _, _ => by simp only [fieldTrees]
  | .cons f _ x rest, p, h, kind, hq => by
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

theorem itemTrees_under (hh : ∀ p h c, ∀ l ∈ Tree.labelsAll (hang p h c), p <+: l.path) {allows : Position → Prop} :
    ∀ (items : Items allows) (p : Path) (h : Hint),
      ∀ l ∈ Tree.labelsAll (itemTrees hang p h items), p <+: l.path
  | .nil, _, _, l, hl => by simp [itemTrees, Tree.labelsAll] at hl
  | .cons q _ x rest, p, h, l, hl => by
    simp only [itemTrees, Tree.labelsAll_cons, List.mem_append] at hl
    rcases hl with hl | hl
    · exact (List.prefix_append p [.element q]).trans (tree_under hh x _ _ l hl)
    · exact itemTrees_under hh rest p h l hl

theorem fieldTrees_under (hh : ∀ p h c, ∀ l ∈ Tree.labelsAll (hang p h c), p <+: l.path) {allows : CellId → Prop} :
    ∀ (fields : Fields allows) (p : Path) (h : Hint) (kind : Option CellId),
      ∀ l ∈ Tree.labelsAll (fieldTrees hang p h kind fields), p <+: l.path
  | .nil, _, _, _, l, hl => by simp [fieldTrees, Tree.labelsAll] at hl
  | .cons f _ x rest, p, h, kind, l, hl => by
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
    (hn : ∀ p h c, Tree.nestedAll Label.over (hang p h c)) {allows : Position → Prop} :
    ∀ (items : Items allows) (p : Path) (h : Hint), Tree.nestedAll Label.over (itemTrees hang p h items)
  | .nil, _, _ => by simp [itemTrees, Tree.nestedAll]
  | .cons q _ x rest, p, h => by
    simp only [itemTrees, Tree.nestedAll]
    exact ⟨tree_nested hh hn x _ _, itemTrees_nested hh hn rest p h⟩

theorem fieldTrees_nested (hh : ∀ p h c, ∀ l ∈ Tree.labelsAll (hang p h c), p <+: l.path)
    (hn : ∀ p h c, Tree.nestedAll Label.over (hang p h c)) {allows : CellId → Prop} :
    ∀ (fields : Fields allows) (p : Path) (h : Hint) (kind : Option CellId),
      Tree.nestedAll Label.over (fieldTrees hang p h kind fields)
  | .nil, _, _, _ => by simp [fieldTrees, Tree.nestedAll]
  | .cons f _ x rest, p, h, kind => by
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
    (hc : ln'.cells[c]? = ln.cells[c]?) (hl : ln'.extra = ln.extra) : target ln' p h c = target ln p h c := by
  have look : lookup ln'.cells ln'.extra c = lookup ln.cells ln.extra c := by simp only [lookup, hc, hl]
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

/-- A change of library can change the definition under any open cell. -/
def relinkTouched (u : Under.Value) (d : Under.Edit) : CellId → Bool :=
  if equal d.1.extraLib u.1.extraLib then touchedBy d.2 else fun _ => true

/-- The tree's edits and the seed after, for an edit of what it's under
and a run of edits of the seed: its cells relinked, by its notes, then the
seed's edits. `u'` is what it's under after the edit, which whoever asks
has worked out. -/
def treed.df {M : Type} (enter : Label → Bool) (miss : M → Bool) (u' u : Under.Value) (seed : Seed) (t : Tree Label)
    (n : Tree M) (d : Under.Edit) (es : List Seed.Edit) : List (Tree.Edit Label) × Seed :=
  let first := relinkTree (relinkCell (links u) (links u') (relinkTouched u d) enter miss follows) enter miss t n
  let made := reseeds (linked (links u') follows) es seed
  (first ++ made.1, made.2)

/-- The tree's edits are right: they take the seed's tree to the tree of
the seed after its edits, hung with what it's under after its edit; if a
subtree the walk passes is hung the same before the edit and after. -/
theorem treed_df_ok {M : Type} (enter : Label → Bool) (miss : M → Bool) (μ : Label → M) (join : M → M → M)
    (u : Under.Value) (seed : Seed) (d : Under.Edit) (es : List Seed.Edit)
    (hskip : ∀ (n : Nat) (v : Value) (path : Path) (hint : Hint) (l : Label) (ks : List (Tree Label)),
      tree (linked (links u) n) path hint v = .node l ks → enter l = false →
        miss (Tree.top (Tree.notes μ join (.node l ks))) = true →
        tree (linked (links (Under.apply d u)) n) path hint v = tree (linked (links u) n) path hint v) :
    (treed.df enter miss (Under.apply d u) u seed (seed.tree (linked (links u) follows))
        (Tree.notes μ join (seed.tree (linked (links u) follows))) d es).2 = run Seeds es seed ∧
      run (Tree.edits Label)
          (treed.df enter miss (Under.apply d u) u seed (seed.tree (linked (links u) follows))
            (Tree.notes μ join (seed.tree (linked (links u) follows))) d es).1
          (seed.tree (linked (links u) follows)) =
        (run Seeds es seed).tree (linked (links (Under.apply d u)) follows) := by
  obtain ⟨r1, r2⟩ := reseeds_ok (linked (links (Under.apply d u)) follows) es seed
  refine ⟨r1, ?_⟩
  simp only [treed.df]
  rw [run_append]
  have first : run (Tree.edits Label)
      (relinkTree (relinkCell (links u) (links (Under.apply d u)) (relinkTouched u d) enter miss follows) enter miss
        (seed.tree (linked (links u) follows)) (Tree.notes μ join (seed.tree (linked (links u) follows))))
      (seed.tree (linked (links u) follows)) =
      seed.tree (linked (links (Under.apply d u)) follows) :=
    relinkTree_ok _ enter miss μ join _ _
      (relinkCell_ok (links u) (links (Under.apply d u)) (relinkTouched u d) enter miss μ join
        (fun c hc => by
          unfold relinkTouched at hc
          split at hc
          · rename_i same
            change lookup (run cellsEdits d.2 u.2) d.1.extraLib.val c = lookup u.2 u.1.extraLib.val c
            simp only [lookup, equal_sound _ _ same, cells_untouched d.2 u.2 c hc]
          · contradiction) hskip follows) (hskip follows) seed.value seed.path seed.hint
  rw [first]
  exact r2

end Progred.Derived
