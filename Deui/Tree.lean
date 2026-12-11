import Deui.Fit
import Deui.Combine

/-!
A tree taken node by node: each node's own part of what's drawn, from its
label and a context, with places in it for its kids'. The result is a
tree of the same shape, and an incremental function of the context and
the tree. An edit of the tree is the same edit of the result. An edit of
the context takes again the nodes it makes stale, and no others: a node
says whether an edit of the context could change its own, and what it
says is held to a law. Nothing is recorded on the way; a node taken from
what it looks up by key is stale when one of its keys is touched.

What a node's own is isn't said here: a doc for text in lines
(`Deui/Fit.lean`, whose frames are the last section), or a form for
boxes.
-/

namespace Deui

/-- A tree: a label, and kids. -/
inductive Tree (L : Type) where
  | node (label : L) (kids : List (Tree L))

namespace Tree

variable {L D S : Type}

/-- Where a kid comes from, when a node is given a new label and kids: one
it had, or a new one. -/
inductive Source (L : Type) where
  | kept (j : Nat)
  | fresh (t : Tree L)

/-- The kid a source gives; none for a kid the node never had. -/
def Source.tree? (olds : List (Tree L)) : Source L → Option (Tree L)
  | .kept j => olds[j]?
  | .fresh t => some t

/-- An edit of a tree: a new tree; an edit of a kid; or a new label, with
kids kept and new. -/
inductive Edit (L : Type) where
  | replace (t : Tree L)
  | kid (i : Nat) (e : Edit L)
  | reshape (label : L) (kids : List (Source L))
  /-- Runs of edits, a run for each kid, in the kids' order: what many
  `kid` edits come to, as one. -/
  | each (runs : List (List (Edit L)))

mutual
def Edit.apply : Edit L → Tree L → Tree L
  | .replace t, _ => t
  | .kid i e, .node l kids => .node l (kids.modify i (Edit.apply e))
  | .reshape l sources, .node _ kids => .node l (sources.filterMap (Source.tree? kids))
  | .each runs, .node l kids => .node l (Edit.applyEach runs kids)

/-- A run of edits, applied in order. -/
def Edit.applyRun : List (Edit L) → Tree L → Tree L
  | [], t => t
  | e :: es, t => Edit.applyRun es (Edit.apply e t)

/-- Each kid with its run applied. -/
def Edit.applyEach : List (List (Edit L)) → List (Tree L) → List (Tree L)
  | es :: runs, k :: ks => Edit.applyRun es k :: Edit.applyEach runs ks
  | _, ks => ks
end

abbrev edits (L : Type) : EditStructure := ⟨Tree L, Edit L, Edit.apply⟩

theorem Edit.applyRun_eq : ∀ (es : List (Edit L)) (t : Tree L), Edit.applyRun es t = run (edits L) es t
  | [], _ => rfl
  | e :: es, t => by
    rw [Edit.applyRun]
    exact Edit.applyRun_eq es (Edit.apply e t)

theorem Edit.applyEach_nil (ks : List (Tree L)) : Edit.applyEach [] ks = ks := by
  cases ks <;> rfl

/-- A run of edits of one kid. -/
theorem run_kid (l : L) (pre : List (Tree L)) (x : Tree L) (post : List (Tree L)) (es : List (Edit L)) :
    run (edits L) (es.map (.kid pre.length)) (.node l (pre ++ x :: post)) =
      .node l (pre ++ run (edits L) es x :: post) := by
  induction es generalizing x with
  | nil => rfl
  | cons e es ih =>
    show run (edits L) (es.map (.kid pre.length)) (Edit.apply (.kid pre.length e) (.node l (pre ++ x :: post))) = _
    simp only [Edit.apply, Fit.modify_append_cons]
    exact ih (Edit.apply e x)

/-- Kids kept, one after another, are the kids there. -/
theorem kept_range (kids : List (Tree L)) : ∀ (n i : Nat), i + n ≤ kids.length →
    ((List.range' i n).map Source.kept).filterMap (Source.tree? kids) = (kids.drop i).take n
  | 0, _, _ => by simp
  | n + 1, i, h => by
    have hi : i < kids.length := by omega
    rw [List.range'_succ, List.map_cons, List.filterMap_cons]
    simp only [Source.tree?, List.getElem?_eq_getElem hi]
    rw [kept_range kids n (i + 1) (by omega), List.drop_eq_getElem_cons hi, List.take_succ_cons]

mutual
/-- What holds of a node whenever it holds of its kids holds of every
tree. -/
theorem induct {P : Tree L → Prop} (node : ∀ l kids, (∀ k ∈ kids, P k) → P (.node l kids)) : ∀ t, P t
  | .node l kids => node l kids (inductAll node kids)

theorem inductAll {P : Tree L → Prop} (node : ∀ l kids, (∀ k ∈ kids, P k) → P (.node l kids)) :
    ∀ ks : List (Tree L), ∀ k ∈ ks, P k
  | [] => fun _ h => absurd h List.not_mem_nil
  | k :: ks => fun x h => (List.mem_cons.mp h).elim (fun e => e ▸ induct node k) (inductAll node ks x)
end

/-- A tree's kids. -/
def kids : Tree L → List (Tree L)
  | .node _ ks => ks

theorem kids_node (l : L) (ks : List (Tree L)) : kids (.node l ks) = ks := rfl

theorem Edit.applyRun_append : ∀ (es es' : List (Edit L)) (t : Tree L),
    Edit.applyRun (es ++ es') t = Edit.applyRun es' (Edit.applyRun es t)
  | [], _, _ => by simp only [List.nil_append, Edit.applyRun]
  | e :: es, es', t => by
    simp only [List.cons_append, Edit.applyRun]
    exact Edit.applyRun_append es es' (Edit.apply e t)

/-! ## Node by node -/

mutual
/-- A tree, each label taken by `own`. -/
def map (own : L → D) : Tree L → Tree D
  | .node l kids => .node (own l) (maps own kids)

def maps (own : L → D) : List (Tree L) → List (Tree D)
  | [] => []
  | k :: ks => map own k :: maps own ks
end

theorem maps_eq (own : L → D) (ks : List (Tree L)) : maps own ks = ks.map (map own) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [maps, ih]

theorem map_node (own : L → D) (l : L) (kids : List (Tree L)) :
    map own (.node l kids) = .node (own l) (kids.map (map own)) := by
  rw [map, maps_eq]

/-- A source of a kid, as a source of the kid taken by `own`. -/
def Source.map (own : L → D) : Source L → Source D
  | .kept j => .kept j
  | .fresh t => .fresh (Tree.map own t)

mutual
/-- An edit of a tree, as the edit of the tree taken by `own`: the same,
node for node. -/
def Edit.map (own : L → D) : Edit L → Edit D
  | .replace t => .replace (Tree.map own t)
  | .kid i e => .kid i (Edit.map own e)
  | .reshape l sources => .reshape (own l) (sources.map (Source.map own))
  | .each runs => .each (Edit.mapEach own runs)

/-- A run of edits, each taken. -/
def Edit.mapRun (own : L → D) : List (Edit L) → List (Edit D)
  | [] => []
  | e :: es => Edit.map own e :: Edit.mapRun own es

def Edit.mapEach (own : L → D) : List (List (Edit L)) → List (List (Edit D))
  | [] => []
  | es :: runs => Edit.mapRun own es :: Edit.mapEach own runs
end

theorem modify_map {α β : Type} (f : α → β) (g : β → β) (h : α → α) :
    ∀ (xs : List α) (i : Nat), (∀ x, xs[i]? = some x → g (f x) = f (h x)) →
      (xs.map f).modify i g = (xs.modify i h).map f
  | [], _, _ => by simp
  | x :: xs, 0, hx => by simp [List.modify_cons, hx x]
  | x :: xs, i + 1, hx => by
    simp only [List.map_cons, List.modify_succ_cons]
    rw [modify_map f g h xs i fun y hy => hx y (by simpa using hy)]

mutual
/-- An edit of the tree is the same edit of the tree taken by `own`. -/
theorem Edit.map_ok (own : L → D) : ∀ (e : Edit L) (t : Tree L),
    Edit.apply (e.map own) (Tree.map own t) = Tree.map own (e.apply t)
  | .replace _, _ => by simp only [Edit.map, Edit.apply]
  | .kid i e, .node l kids => by
    simp only [Edit.map, Edit.apply, map_node]
    rw [modify_map (Tree.map own) _ (Edit.apply e) kids i fun x _ => Edit.map_ok own e x]
  | .reshape l sources, .node l0 kids => by
    simp only [Edit.map, Edit.apply, map_node]
    congr 1
    induction sources with
    | nil => rfl
    | cons s rest ih =>
      cases s with
      | fresh t => simp [Source.map, Source.tree?, ih]
      | kept j =>
        cases hj : kids[j]? <;> simp [Source.map, Source.tree?, hj, ih]
  | .each runs, .node l kids => by
    simp only [Edit.map, Edit.apply, map_node]
    rw [Edit.mapEach_ok own runs kids]

theorem Edit.mapRun_ok (own : L → D) : ∀ (es : List (Edit L)) (t : Tree L),
    Edit.applyRun (Edit.mapRun own es) (Tree.map own t) = Tree.map own (Edit.applyRun es t)
  | [], _ => rfl
  | e :: es, t => by
    simp only [Edit.mapRun, Edit.applyRun]
    rw [Edit.map_ok own e t]
    exact Edit.mapRun_ok own es (Edit.apply e t)

theorem Edit.mapEach_ok (own : L → D) : ∀ (runs : List (List (Edit L))) (ks : List (Tree L)),
    Edit.applyEach (Edit.mapEach own runs) (ks.map (Tree.map own)) =
      (Edit.applyEach runs ks).map (Tree.map own)
  | [], ks => by
    cases ks <;> simp [Edit.mapEach, Edit.applyEach]
  | es :: runs, [] => by simp [Edit.mapEach, Edit.applyEach]
  | es :: runs, k :: ks => by
    simp only [Edit.mapEach, Edit.applyEach, List.map_cons]
    rw [Edit.mapRun_ok own es k, Edit.mapEach_ok own runs ks]
end

/-- A run of edits of the tree is the same run of the tree taken by
`own`. -/
theorem map_run (own : L → D) (es : List (Edit L)) (t : Tree L) :
    run (edits D) (Edit.mapRun own es) (map own t) = map own (run (edits L) es t) := by
  rw [← Edit.applyRun_eq, ← Edit.applyRun_eq]
  exact Edit.mapRun_ok own es t

/-- A tree taken by `own`, as an incremental function of the tree. -/
def mapped (own : L → D) : Inc (runs (edits L)) (runs (edits D)) :=
  ⟨map own, fun _ es => Edit.mapRun own es⟩

theorem mapped_ok (own : L → D) : (mapped own).ok := fun t es => map_run own es t

/-! ## A new context -/

mutual
/-- The edits that take again each node that's stale, its kids kept: the
node's own, then its kids' runs as one edit, so what follows walks each
node once however many of its kids changed. A subtree with nothing stale
gives none. -/
def refresh (own : L → D) (stale : L → Bool) : Tree L → List (Edit D)
  | .node l kids =>
    let runs := refreshKids own stale kids
    let below := if runs.isEmpty then [] else [Edit.each runs]
    if stale l then .reshape (own l) ((List.range kids.length).map .kept) :: below else below

/-- Each kid's run, as far as the last kid that has one. -/
def refreshKids (own : L → D) (stale : L → Bool) : List (Tree L) → List (List (Edit D))
  | [] => []
  | k :: ks =>
    let run := refresh own stale k
    let rest := refreshKids own stale ks
    if run.isEmpty && rest.isEmpty then [] else run :: rest
end

mutual
/-- A tree's labels: the node's, then its kids', in order. -/
def labels : Tree L → List L
  | .node l kids => l :: labelsAll kids

def labelsAll : List (Tree L) → List L
  | [] => []
  | k :: ks => labels k ++ labelsAll ks
end

theorem labels_node (l : L) (kids : List (Tree L)) : labels (.node l kids) = l :: labelsAll kids := by
  rw [labels]

theorem labelsAll_cons (k : Tree L) (ks : List (Tree L)) : labelsAll (k :: ks) = labels k ++ labelsAll ks := by
  rw [labelsAll]

theorem kept_all {α : Type} (d : α) (xs : List α) :
    (List.range xs.length).map (fun j => (xs[j]?).getD d) = xs := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp at h1
    simp [h1]

/-- Every kid kept is the kids there. -/
theorem kept_every (kids : List (Tree L)) (n : Nat) (h : n = kids.length) :
    ((List.range n).map Source.kept).filterMap (Source.tree? kids) = kids := by
  subst h
  have := kept_range kids kids.length 0 (by omega)
  rw [List.range_eq_range']
  simpa using this

mutual
/-- Taking the stale nodes again takes the tree to what the new way
gives, if every node of the tree that isn't stale is taken the same by
it. -/
theorem refresh_ok (own own' : L → D) (stale : L → Bool) :
    ∀ t : Tree L, (∀ l ∈ labels t, stale l = false → own' l = own l) →
      run (edits D) (refresh own' stale t) (map own t) = map own' t
  | .node l kids, h => by
    have below := refreshKids_ok own own' stale kids fun x hx => h x (by simp [labels_node, hx])
    -- The kids' runs, on a node with any label.
    have deep : ∀ x : D,
        run (edits D) (if (refreshKids own' stale kids).isEmpty then []
          else [Edit.each (refreshKids own' stale kids)]) (.node x (maps own kids)) =
          .node x (maps own' kids) := by
      intro x
      cases hr : (refreshKids own' stale kids).isEmpty with
      | true =>
        have none_ : refreshKids own' stale kids = [] := by simpa using hr
        rw [none_, Edit.applyEach_nil] at below
        simp only [ite_true]
        show Tree.node x (maps own kids) = _
        rw [below]
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        show Edit.apply (.each (refreshKids own' stale kids)) (.node x (maps own kids)) = _
        simp only [Edit.apply, below]
    simp only [refresh, map]
    cases hs : stale l with
    | true =>
      simp only [ite_true]
      show run (edits D) _
        (Edit.apply (.reshape (own' l) ((List.range kids.length).map .kept)) (.node (own l) (maps own kids))) = _
      simp only [Edit.apply, kept_every (maps own kids) kids.length (by simp [maps_eq])]
      exact deep (own' l)
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [← h l (by simp [labels_node]) hs]
      exact deep (own' l)

theorem refreshKids_ok (own own' : L → D) (stale : L → Bool) :
    ∀ ks : List (Tree L), (∀ l ∈ labelsAll ks, stale l = false → own' l = own l) →
      Edit.applyEach (refreshKids own' stale ks) (maps own ks) = maps own' ks
  | [], _ => rfl
  | k :: ks, h => by
    have first := refresh_ok own own' stale k fun x hx => h x (by simp [labelsAll_cons, hx])
    have rest := refreshKids_ok own own' stale ks fun x hx => h x (by simp [labelsAll_cons, hx])
    simp only [refreshKids, maps]
    cases hn : ((refresh own' stale k).isEmpty && (refreshKids own' stale ks).isEmpty) with
    | true =>
      obtain ⟨h1, h2⟩ : refresh own' stale k = [] ∧ refreshKids own' stale ks = [] := by simpa using hn
      rw [h1] at first
      rw [h2, Edit.applyEach_nil] at rest
      simp only [ite_true, Edit.applyEach_nil]
      rw [← rest]
      exact congrArg (· :: maps own ks) first
    | false =>
      simp only [Bool.false_eq_true, ite_false, Edit.applyEach, Edit.applyRun_eq]
      rw [first, rest]
end

/-! ## What agrees on a tree's labels -/

mutual
/-- Two ways that agree on a tree's labels take it to the same. -/
theorem map_congr (own own' : L → D) : ∀ t : Tree L,
    (∀ l ∈ labels t, own' l = own l) → map own' t = map own t
  | .node l kids, h => by
    simp only [map]
    rw [h l (by simp [labels_node]),
      maps_congr own own' kids fun x hx => h x (by simp [labels_node, hx])]

theorem maps_congr (own own' : L → D) : ∀ ks : List (Tree L),
    (∀ l ∈ labelsAll ks, own' l = own l) → maps own' ks = maps own ks
  | [], _ => rfl
  | k :: ks, h => by
    simp only [maps]
    rw [map_congr own own' k fun x hx => h x (by simp [labelsAll_cons, hx]),
      maps_congr own own' ks fun x hx => h x (by simp [labelsAll_cons, hx])]
end

/-! ## A kept summary

Each node's note is what its own label and every label under it add up
to: a note for the label, joined with its kids' notes. Kept beside the
tree, the note at the top says something of every node at once, so a walk
that would find nothing can be told so before it starts. An edit of the
tree is an edit of its notes along the same path. -/

variable {M : Type}

/-- The note at a tree of notes' top. -/
def top : Tree M → M
  | .node m _ => m

theorem top_node (m : M) (ns : List (Tree M)) : top (.node m ns) = m := rfl

/-- A node's note: its own, joined with its kids'. -/
def sum (join : M → M → M) (own : M) (ns : List (Tree M)) : M := ns.foldl (fun m n => join m (top n)) own

mutual
/-- A tree's notes. -/
def notes (μ : L → M) (join : M → M → M) : Tree L → Tree M
  | .node l kids =>
    let ns := notesAll μ join kids
    .node (sum join (μ l) ns) ns

def notesAll (μ : L → M) (join : M → M → M) : List (Tree L) → List (Tree M)
  | [] => []
  | k :: ks => notes μ join k :: notesAll μ join ks
end

theorem notesAll_eq (μ : L → M) (join : M → M → M) (ks : List (Tree L)) :
    notesAll μ join ks = ks.map (notes μ join) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [notesAll, ih]

theorem notes_node (μ : L → M) (join : M → M → M) (l : L) (kids : List (Tree L)) :
    notes μ join (.node l kids) = .node (sum join (μ l) (kids.map (notes μ join))) (kids.map (notes μ join)) := by
  rw [notes, notesAll_eq]

/-- The note of a kid a source gives; none for a kid the node never had. -/
def Source.note (μ : L → M) (join : M → M → M) (ns : List (Tree M)) : Source L → Option (Tree M)
  | .kept j => ns[j]?
  | .fresh t => some (notes μ join t)

mutual
/-- A tree's notes after an edit, from the tree and its notes before: the
notes of what's new, and each node's above it joined again. -/
def Edit.note (μ : L → M) (join : M → M → M) : Edit L → Tree L → Tree M → Tree M
  | .replace t, _, _ => Tree.notes μ join t
  | .kid i e, .node l kids, .node m ns =>
    match kids[i]? with
    | some k =>
      let ns' := ns.modify i (Edit.note μ join e k)
      .node (sum join (μ l) ns') ns'
    | none => .node m ns
  | .reshape l sources, .node _ _, .node _ ns =>
    let ns' := sources.filterMap (Source.note μ join ns)
    .node (sum join (μ l) ns') ns'
  | .each runs, .node l kids, .node _ ns =>
    let ns' := Edit.noteEach μ join runs kids ns
    .node (sum join (μ l) ns') ns'

def Edit.noteRun (μ : L → M) (join : M → M → M) : List (Edit L) → Tree L → Tree M → Tree M
  | [], _, n => n
  | e :: es, t, n => Edit.noteRun μ join es (Edit.apply e t) (Edit.note μ join e t n)

def Edit.noteEach (μ : L → M) (join : M → M → M) : List (List (Edit L)) → List (Tree L) → List (Tree M) → List (Tree M)
  | es :: runs, k :: ks, n :: ns => Edit.noteRun μ join es k n :: Edit.noteEach μ join runs ks ns
  | _, _, ns => ns
end

mutual
/-- The notes after an edit are the notes of the tree after it. -/
theorem Edit.note_ok (μ : L → M) (join : M → M → M) : ∀ (e : Edit L) (t : Tree L),
    Edit.note μ join e t (notes μ join t) = notes μ join (e.apply t)
  | .replace _, .node _ _ => by
    rw [notes_node]
    rfl
  | .kid i e, .node l kids => by
    rw [notes_node]
    simp only [Edit.apply, Edit.note]
    cases hk : kids[i]? with
    | none =>
      have out : kids.length ≤ i := by
        rcases Nat.lt_or_ge i kids.length with h | h
        · simp [List.getElem?_eq_getElem h] at hk
        · exact h
      simp only [List.modify_eq_self out]
      rw [notes_node]
    | some k =>
      simp only
      rw [notes_node, modify_map (notes μ join) _ (Edit.apply e) kids i fun x hx => by
        rw [hk] at hx
        cases hx
        exact Edit.note_ok μ join e k]
  | .reshape l' sources, .node l kids => by
    rw [notes_node]
    simp only [Edit.apply, Edit.note]
    rw [notes_node]
    have same : sources.filterMap (Source.note μ join (kids.map (notes μ join))) =
        (sources.filterMap (Source.tree? kids)).map (notes μ join) := by
      induction sources with
      | nil => rfl
      | cons s rest ih =>
        cases s with
        | fresh t => simp [Source.note, Source.tree?, ih]
        | kept j => cases hj : kids[j]? <;> simp [Source.note, Source.tree?, hj, ih]
    rw [same]
  | .each runs, .node l kids => by
    simp only [Edit.apply]
    rw [notes, notes]
    simp only [Edit.note, Edit.noteEach_ok μ join runs kids]

theorem Edit.noteRun_ok (μ : L → M) (join : M → M → M) : ∀ (es : List (Edit L)) (t : Tree L),
    Edit.noteRun μ join es t (notes μ join t) = notes μ join (Edit.applyRun es t)
  | [], _ => rfl
  | e :: es, t => by
    simp only [Edit.noteRun, Edit.applyRun]
    rw [Edit.note_ok μ join e t]
    exact Edit.noteRun_ok μ join es (Edit.apply e t)

theorem Edit.noteEach_ok (μ : L → M) (join : M → M → M) : ∀ (runs : List (List (Edit L))) (ks : List (Tree L)),
    Edit.noteEach μ join runs ks (notesAll μ join ks) = notesAll μ join (Edit.applyEach runs ks)
  | [], ks => by
    cases ks <;> simp [Edit.noteEach, Edit.applyEach, notesAll]
  | es :: runs, [] => by simp [Edit.noteEach, Edit.applyEach, notesAll]
  | es :: runs, k :: ks => by
    simp only [Edit.noteEach, Edit.applyEach, notesAll]
    rw [Edit.noteRun_ok μ join es k, Edit.noteEach_ok μ join runs ks]
end

/-- A run of edits' notes are the notes of the tree after the run. -/
theorem Edit.noteRun_run (μ : L → M) (join : M → M → M) (es : List (Edit L)) (t : Tree L) :
    Edit.noteRun μ join es t (notes μ join t) = notes μ join (run (edits L) es t) := by
  rw [Edit.noteRun_ok, Edit.applyRun_eq]

mutual
/-- Two notes for a label that agree on a tree's labels give it the same
notes. -/
theorem notes_congr (μ μ' : L → M) (join : M → M → M) : ∀ t : Tree L,
    (∀ l ∈ labels t, μ' l = μ l) → notes μ' join t = notes μ join t
  | .node l kids, h => by
    simp only [notes]
    rw [h l (by simp [labels_node]),
      notesAll_congr μ μ' join kids fun x hx => h x (by simp [labels_node, hx])]

theorem notesAll_congr (μ μ' : L → M) (join : M → M → M) : ∀ ks : List (Tree L),
    (∀ l ∈ labelsAll ks, μ' l = μ l) → notesAll μ' join ks = notesAll μ join ks
  | [], _ => rfl
  | k :: ks, h => by
    simp only [notesAll]
    rw [notes_congr μ μ' join k fun x hx => h x (by simp [labelsAll_cons, hx]),
      notesAll_congr μ μ' join ks fun x hx => h x (by simp [labelsAll_cons, hx])]
end

/-- What holds of a sum holds of what was summed, if it holds of both that
are joined when it holds of what they're joined to. -/
theorem sum_all (holds : M → Bool) (join : M → M → M)
    (h : ∀ a b, holds (join a b) = true → holds a = true ∧ holds b = true) :
    ∀ (ns : List (Tree M)) (m : M), holds (sum join m ns) = true →
      holds m = true ∧ ∀ n ∈ ns, holds (top n) = true
  | [], _, hs => ⟨hs, fun _ hn => by simp at hn⟩
  | n :: ns, m, hs => by
    obtain ⟨h1, h2⟩ := sum_all holds join h ns (join m (top n)) hs
    obtain ⟨h3, h4⟩ := h m (top n) h1
    refine ⟨h3, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h4
    · exact h2 x hx

mutual
/-- What holds of the note at the top holds of the note of every label in
the tree. -/
theorem notes_all (μ : L → M) (join : M → M → M) (holds : M → Bool)
    (h : ∀ a b, holds (join a b) = true → holds a = true ∧ holds b = true) : ∀ t : Tree L,
    holds (top (notes μ join t)) = true → ∀ l ∈ labels t, holds (μ l) = true
  | .node l kids, hs, x, hx => by
    rw [notes] at hs
    obtain ⟨h0, hk⟩ := sum_all holds join h (notesAll μ join kids) (μ l) hs
    rw [labels_node] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h0
    · exact notesAll_all μ join holds h kids hk x hx

theorem notesAll_all (μ : L → M) (join : M → M → M) (holds : M → Bool)
    (h : ∀ a b, holds (join a b) = true → holds a = true ∧ holds b = true) : ∀ ks : List (Tree L),
    (∀ n ∈ notesAll μ join ks, holds (top n) = true) → ∀ l ∈ labelsAll ks, holds (μ l) = true
  | [], _, x, hx => by simp [labelsAll] at hx
  | k :: ks, hk, x, hx => by
    rw [labelsAll_cons] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact notes_all μ join holds h k (hk _ (by simp [notesAll])) x hx
    · exact notesAll_all μ join holds h ks (fun n hn => hk n (by simp [notesAll, hn])) x hx
end

/-! ## A fold, kept

Each node's result is `alg` of its label and its kids' results: what's
worked out from the leaves up, as a box is from a form and the boxes of
what's inside it. Kept at every node, beside the tree, an edit of the
tree works out again the nodes it changes and the nodes above them, and
no others. -/

variable {B : Type}

mutual
/-- A tree's fold at every node: each node's result, from its label and
its kids' results. -/
def folds (alg : L → List B → B) : Tree L → Tree B
  | .node l kids =>
    let bs := foldsAll alg kids
    .node (alg l (bs.map top)) bs

def foldsAll (alg : L → List B → B) : List (Tree L) → List (Tree B)
  | [] => []
  | k :: ks => folds alg k :: foldsAll alg ks
end

theorem foldsAll_eq (alg : L → List B → B) (ks : List (Tree L)) : foldsAll alg ks = ks.map (folds alg) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [foldsAll, ih]

theorem folds_node (alg : L → List B → B) (l : L) (kids : List (Tree L)) :
    folds alg (.node l kids) = .node (alg l ((kids.map (folds alg)).map top)) (kids.map (folds alg)) := by
  rw [folds, foldsAll_eq]

/-- The fold of a kid a source gives; none for a kid the node never had. -/
def Source.fold (alg : L → List B → B) (bs : List (Tree B)) : Source L → Option (Tree B)
  | .kept j => bs[j]?
  | .fresh t => some (folds alg t)

mutual
/-- A tree's fold after an edit, from the tree and its fold before: the
fold of what's new, and each node above it worked out again from its
kids' results, kept and new. -/
def Edit.fold (alg : L → List B → B) : Edit L → Tree L → Tree B → Tree B
  | .replace t, _, _ => Tree.folds alg t
  | .kid i e, .node l kids, .node b bs =>
    match kids[i]? with
    | some k =>
      let bs' := bs.modify i (Edit.fold alg e k)
      .node (alg l (bs'.map top)) bs'
    | none => .node b bs
  | .reshape l sources, .node _ _, .node _ bs =>
    let bs' := sources.filterMap (Source.fold alg bs)
    .node (alg l (bs'.map top)) bs'
  | .each runs, .node l kids, .node _ bs =>
    let bs' := Edit.foldEach alg runs kids bs
    .node (alg l (bs'.map top)) bs'

def Edit.foldRun (alg : L → List B → B) : List (Edit L) → Tree L → Tree B → Tree B
  | [], _, b => b
  | e :: es, t, b => Edit.foldRun alg es (Edit.apply e t) (Edit.fold alg e t b)

def Edit.foldEach (alg : L → List B → B) : List (List (Edit L)) → List (Tree L) → List (Tree B) → List (Tree B)
  | es :: runs, k :: ks, b :: bs => Edit.foldRun alg es k b :: Edit.foldEach alg runs ks bs
  | _, _, bs => bs
end

mutual
/-- The fold after an edit is the fold of the tree after it. -/
theorem Edit.fold_ok (alg : L → List B → B) : ∀ (e : Edit L) (t : Tree L),
    Edit.fold alg e t (folds alg t) = folds alg (e.apply t)
  | .replace _, .node _ _ => by
    rw [folds_node]
    rfl
  | .kid i e, .node l kids => by
    rw [folds_node]
    simp only [Edit.apply, Edit.fold]
    cases hk : kids[i]? with
    | none =>
      have out : kids.length ≤ i := by
        rcases Nat.lt_or_ge i kids.length with h | h
        · simp [List.getElem?_eq_getElem h] at hk
        · exact h
      simp only [List.modify_eq_self out]
      rw [folds_node]
    | some k =>
      simp only
      rw [folds_node, modify_map (folds alg) _ (Edit.apply e) kids i fun x hx => by
        rw [hk] at hx
        cases hx
        exact Edit.fold_ok alg e k]
  | .reshape l' sources, .node l kids => by
    rw [folds_node]
    simp only [Edit.apply, Edit.fold]
    rw [folds_node]
    have same : sources.filterMap (Source.fold alg (kids.map (folds alg))) =
        (sources.filterMap (Source.tree? kids)).map (folds alg) := by
      induction sources with
      | nil => rfl
      | cons s rest ih =>
        cases s with
        | fresh t => simp [Source.fold, Source.tree?, ih]
        | kept j => cases hj : kids[j]? <;> simp [Source.fold, Source.tree?, hj, ih]
    rw [same]
  | .each runs, .node l kids => by
    simp only [Edit.apply]
    rw [folds, folds]
    simp only [Edit.fold, Edit.foldEach_ok alg runs kids]

theorem Edit.foldRun_ok (alg : L → List B → B) : ∀ (es : List (Edit L)) (t : Tree L),
    Edit.foldRun alg es t (folds alg t) = folds alg (Edit.applyRun es t)
  | [], _ => rfl
  | e :: es, t => by
    simp only [Edit.foldRun, Edit.applyRun]
    rw [Edit.fold_ok alg e t]
    exact Edit.foldRun_ok alg es (Edit.apply e t)

theorem Edit.foldEach_ok (alg : L → List B → B) : ∀ (runs : List (List (Edit L))) (ks : List (Tree L)),
    Edit.foldEach alg runs ks (foldsAll alg ks) = foldsAll alg (Edit.applyEach runs ks)
  | [], ks => by
    cases ks <;> simp [Edit.foldEach, Edit.applyEach, foldsAll]
  | es :: runs, [] => by simp [Edit.foldEach, Edit.applyEach, foldsAll]
  | es :: runs, k :: ks => by
    simp only [Edit.foldEach, Edit.applyEach, foldsAll]
    rw [Edit.foldRun_ok alg es k, Edit.foldEach_ok alg runs ks]
end

/-- A run of edits' fold is the fold of the tree after the run. -/
theorem Edit.foldRun_run (alg : L → List B → B) (es : List (Edit L)) (t : Tree L) :
    Edit.foldRun alg es t (folds alg t) = folds alg (run (edits L) es t) := by
  rw [Edit.foldRun_ok, Edit.applyRun_eq]

/-! ## Edits that change nothing

A node taken again can come out as it was. Told so before anything is
made of its edit, what's kept from the tree does nothing for it. -/

/-- Whether sources are the kids a node has, each kept, in order from
`i`. -/
def Source.inOrder : List (Source L) → Nat → Bool
  | [], _ => true
  | .kept j :: rest, i => j == i && Source.inOrder rest (i + 1)
  | .fresh _ :: _, _ => false

theorem Source.inOrder_eq : ∀ (sources : List (Source L)) (i : Nat), Source.inOrder sources i = true →
    sources = (List.range' i sources.length).map .kept
  | [], _, _ => rfl
  | .kept j :: rest, i, h => by
    simp only [Source.inOrder, Bool.and_eq_true, beq_iff_eq] at h
    rw [List.length_cons, List.range'_succ, List.map_cons, h.1, ← Source.inOrder_eq rest (i + 1) h.2]
  | .fresh _ :: _, _, h => by simp [Source.inOrder] at h

mutual
/-- An edit, without what of it changes nothing: none where that's all of
it. `same` says two labels are the same; a node given the label it has,
with the kids it has in the order they're in, isn't changed. -/
def Edit.trim (same : L → L → Bool) : Edit L → Tree L → Option (Edit L)
  | .replace t, _ => some (.replace t)
  | .kid i e, .node _ kids =>
    match kids[i]? with
    | some k => (Edit.trim same e k).map (.kid i)
    | none => none
  | .reshape l sources, .node l0 kids =>
    if same l l0 && sources.length == kids.length && Source.inOrder sources 0 then none
    else some (.reshape l sources)
  | .each runs, .node _ kids =>
    let made := Edit.trimEach same runs kids
    if made.all (·.isEmpty) then none else some (.each made)

/-- A run of edits, each without what changes nothing. -/
def Edit.trimRun (same : L → L → Bool) : List (Edit L) → Tree L → List (Edit L)
  | [], _ => []
  | e :: es, t =>
    match Edit.trim same e t with
    | some e' => e' :: Edit.trimRun same es (Edit.apply e t)
    | none => Edit.trimRun same es (Edit.apply e t)

def Edit.trimEach (same : L → L → Bool) : List (List (Edit L)) → List (Tree L) → List (List (Edit L))
  | es :: runs, k :: ks => Edit.trimRun same es k :: Edit.trimEach same runs ks
  | _, _ => []
end

/-- Runs with no edit in them change no kid. -/
theorem Edit.applyEach_empty : ∀ (runs : List (List (Edit L))) (ks : List (Tree L)),
    runs.all (·.isEmpty) = true → Edit.applyEach runs ks = ks
  | [], ks, _ => Edit.applyEach_nil ks
  | es :: runs, [], _ => rfl
  | es :: runs, k :: ks, h => by
    simp only [List.all_cons, Bool.and_eq_true, List.isEmpty_iff] at h
    simp only [Edit.applyEach, h.1, Edit.applyRun, Edit.applyEach_empty runs ks h.2]

mutual
/-- What's left of an edit does what the edit does, and an edit with
nothing left changes nothing: if `same` holds only of labels that are the
same. -/
theorem Edit.trim_ok (same : L → L → Bool) (sound : ∀ a b, same a b = true → a = b) :
    ∀ (e : Edit L) (t : Tree L),
      (match Edit.trim same e t with
        | some e' => Edit.apply e' t
        | none => t) = Edit.apply e t
  | .replace _, _ => by simp only [Edit.trim]
  | .kid i e, .node l kids => by
    simp only [Edit.trim]
    cases hk : kids[i]? with
    | none =>
      have out : kids.length ≤ i := by
        rcases Nat.lt_or_ge i kids.length with h | h
        · simp [List.getElem?_eq_getElem h] at hk
        · exact h
      simp only [Edit.apply, List.modify_eq_self out]
    | some k =>
      have ih := Edit.trim_ok same sound e k
      have hi : i < kids.length := by
        rcases Nat.lt_or_ge i kids.length with h | h
        · exact h
        · simp [List.getElem?_eq_none h] at hk
      have hk' : kids[i] = k := by
        rw [List.getElem?_eq_getElem hi] at hk
        exact Option.some.inj hk
      cases ht : Edit.trim same e k with
      | none =>
        rw [ht] at ih
        have ih' : k = Edit.apply e k := ih
        simp only [ht, Option.map_none, Edit.apply]
        congr 1
        apply List.ext_getElem
        · simp
        · intro j h1 h2
          simp only [List.getElem_modify]
          split
          · next hij => subst hij; rw [hk', ← ih']
          · rfl
      | some e' =>
        rw [ht] at ih
        have ih' : Edit.apply e' k = Edit.apply e k := ih
        simp only [ht, Option.map_some, Edit.apply]
        congr 1
        apply List.ext_getElem
        · simp
        · intro j h1 h2
          simp only [List.getElem_modify]
          split
          · next hij => subst hij; rw [hk', ih']
          · rfl
  | .reshape l sources, .node l0 kids => by
    simp only [Edit.trim]
    cases hc : (same l l0 && sources.length == kids.length && Source.inOrder sources 0) with
    | true =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      have e := Source.inOrder_eq sources 0 h3
      simp only [ite_true, Edit.apply]
      rw [sound l l0 h1, e, h2]
      have := kept_range kids kids.length 0 (by omega)
      simpa using this.symm
    | false => simp only [Bool.false_eq_true, ite_false]
  | .each runs, .node l kids => by
    have ih := Edit.trimEach_ok same sound runs kids
    simp only [Edit.trim]
    cases hc : (Edit.trimEach same runs kids).all (·.isEmpty) with
    | true => simp only [ite_true, Edit.apply, ← ih, Edit.applyEach_empty _ kids hc]
    | false => simp only [Bool.false_eq_true, ite_false, Edit.apply, ih]

theorem Edit.trimRun_ok (same : L → L → Bool) (sound : ∀ a b, same a b = true → a = b) :
    ∀ (es : List (Edit L)) (t : Tree L), Edit.applyRun (Edit.trimRun same es t) t = Edit.applyRun es t
  | [], _ => rfl
  | e :: es, t => by
    have one := Edit.trim_ok same sound e t
    have rest := Edit.trimRun_ok same sound es (Edit.apply e t)
    simp only [Edit.trimRun]
    cases ht : Edit.trim same e t with
    | none =>
      rw [ht] at one
      simp only [Edit.applyRun]
      rw [← rest, ← one]
    | some e' =>
      rw [ht] at one
      simp only [Edit.applyRun, one, rest]

theorem Edit.trimEach_ok (same : L → L → Bool) (sound : ∀ a b, same a b = true → a = b) :
    ∀ (runs : List (List (Edit L))) (ks : List (Tree L)),
      Edit.applyEach (Edit.trimEach same runs ks) ks = Edit.applyEach runs ks
  | [], ks => by cases ks <;> rfl
  | es :: runs, [] => rfl
  | es :: runs, k :: ks => by
    simp only [Edit.trimEach, Edit.applyEach]
    rw [Edit.trimRun_ok same sound es k, Edit.trimEach_ok same sound runs ks]
end

/-- A run without what changes nothing takes the tree where the run
does. -/
theorem Edit.trimRun_run (same : L → L → Bool) (sound : ∀ a b, same a b = true → a = b) (es : List (Edit L))
    (t : Tree L) : run (edits L) (Edit.trimRun same es t) t = run (edits L) es t := by
  rw [← Edit.applyRun_eq, ← Edit.applyRun_eq]
  exact Edit.trimRun_ok same sound es t

/-- A tree's fold, kept at every node, as an incremental function of the
tree: what it gives is the fold at the top. A run that changes no node
gives no edit, and nothing is worked out for it; any other gives the new
top, the nodes it changes and those above them worked out again. It
keeps the tree and its fold. -/
def folded (alg : L → List B → B) (same : L → L → Bool) : Cached (runs (edits L)) (runs (latest B)) where
  Cache := Tree L × Tree B
  f t :=
    let made := folds alg t
    (top made, t, made)
  df k es :=
    let left := Edit.trimRun same es k.1
    if left.isEmpty then ([], k)
    else
      let made := Edit.foldRun alg left k.1 k.2
      ([top made], run (edits L) left k.1, made)

theorem folded_ok (alg : L → List B → B) (same : L → L → Bool) (sound : ∀ a b, same a b = true → a = b) :
    (folded alg same).ok := by
  intro t es
  have took := Edit.trimRun_run same sound es t
  have made := Edit.foldRun_run alg (Edit.trimRun same es t) t
  rw [took] at made
  show ((runs (latest B)).apply ((folded alg same).df (t, folds alg t) es).1 (top (folds alg t)),
      ((folded alg same).df (t, folds alg t) es).2) =
    (top (folds alg (run (edits L) es t)), run (edits L) es t, folds alg (run (edits L) es t))
  simp only [folded]
  cases hl : (Edit.trimRun same es t).isEmpty with
  | true =>
    have none : Edit.trimRun same es t = [] := List.isEmpty_iff.mp hl
    rw [none] at took
    have stays : t = run (edits L) es t := took
    simp only [ite_true]
    rw [← stays]
    rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [made, took]
    rfl

/-! ## Walks that are guided

A walk that asks each node whether it's stale needn't enter a subtree
that it can tell has nothing stale in it. Two things can tell it. The
notes kept beside the tree: a note says no for everything under it at
once. And the tree's own shape: where a node's label says nothing under
it could be stale, which takes knowing how every node under a node stands
to it (`nested`), a property of how the tree was made. What the guided
walk gives is what the walk of every node gives. -/

mutual
/-- A tree with nothing stale in it has no node to draw again. -/
theorem refresh_none (own : L → D) (stale : L → Bool) : ∀ t : Tree L,
    (∀ l ∈ labels t, stale l = false) → refresh own stale t = []
  | .node l kids, h => by
    simp only [refresh, h l (by simp [labels_node]),
      refreshKids_none own stale kids fun x hx => h x (by simp [labels_node, hx])]
    rfl

theorem refreshKids_none (own : L → D) (stale : L → Bool) : ∀ ks : List (Tree L),
    (∀ l ∈ labelsAll ks, stale l = false) → refreshKids own stale ks = []
  | [], _ => rfl
  | k :: ks, h => by
    simp only [refreshKids, refresh_none own stale k fun x hx => h x (by simp [labelsAll_cons, hx]),
      refreshKids_none own stale ks fun x hx => h x (by simp [labelsAll_cons, hx])]
    rfl
end

mutual
/-- Whether every node of a tree has each node under it standing to it as
`below` says. -/
def nested (below : L → L → Prop) : Tree L → Prop
  | .node l kids => (∀ x ∈ labelsAll kids, below l x) ∧ nestedAll below kids

def nestedAll (below : L → L → Prop) : List (Tree L) → Prop
  | [] => True
  | k :: ks => nested below k ∧ nestedAll below ks
end

mutual
/-- The edits that draw again each stale node, by the tree's labels and
its notes: a subtree is entered only if `enter` holds of its node's label
or `miss` doesn't of its note. -/
def refreshGuided (own : L → D) (stale : L → Bool) (enter : L → Bool) (miss : M → Bool) :
    Tree L → Tree M → List (Edit D)
  | .node l kids, .node m ns =>
    if !enter l && miss m then []
    else
      let runs := refreshKidsGuided own stale enter miss kids ns
      let below := if runs.isEmpty then [] else [Edit.each runs]
      if stale l then .reshape (own l) ((List.range kids.length).map .kept) :: below else below

def refreshKidsGuided (own : L → D) (stale : L → Bool) (enter : L → Bool) (miss : M → Bool) :
    List (Tree L) → List (Tree M) → List (List (Edit D))
  | k :: ks, n :: ns =>
    let run := refreshGuided own stale enter miss k n
    let rest := refreshKidsGuided own stale enter miss ks ns
    if run.isEmpty && rest.isEmpty then [] else run :: rest
  | _, _ => []
end

mutual
/-- The guided walk gives the edits the whole walk gives: if what `miss`
holds of a sum it holds of what was summed; and if, at a node `enter`
doesn't hold of or under one, a node whose own note `miss` holds of isn't
stale. -/
theorem refreshGuided_eq (own : L → D) (stale : L → Bool) (enter : L → Bool) (below : L → L → Prop)
    (μ : L → M) (join : M → M → M) (miss : M → Bool)
    (hjoin : ∀ a b, miss (join a b) = true → miss a = true ∧ miss b = true)
    (hskip : ∀ l x, enter l = false → (x = l ∨ below l x) → miss (μ x) = true → stale x = false) :
    ∀ t : Tree L, nested below t → refreshGuided own stale enter miss t (notes μ join t) = refresh own stale t
  | .node l kids, h => by
    have e : notes μ join (.node l kids) =
        .node (sum join (μ l) (notesAll μ join kids)) (notesAll μ join kids) := by simp only [notes]
    simp only [nested] at h
    rw [e, refreshGuided]
    cases hs : (!enter l && miss (sum join (μ l) (notesAll μ join kids))) with
    | true =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs
      simp only [ite_true]
      have all := notes_all μ join miss hjoin (.node l kids) (by rw [e]; exact hs.2)
      refine (refresh_none own stale _ fun x hx => ?_).symm
      refine hskip l x hs.1 ?_ (all x hx)
      rw [labels_node] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl rfl
      · exact Or.inr (h.1 x hx)
    | false =>
      simp only [Bool.false_eq_true, ite_false, refresh,
        refreshKidsGuided_eq own stale enter below μ join miss hjoin hskip kids h.2]

theorem refreshKidsGuided_eq (own : L → D) (stale : L → Bool) (enter : L → Bool) (below : L → L → Prop)
    (μ : L → M) (join : M → M → M) (miss : M → Bool)
    (hjoin : ∀ a b, miss (join a b) = true → miss a = true ∧ miss b = true)
    (hskip : ∀ l x, enter l = false → (x = l ∨ below l x) → miss (μ x) = true → stale x = false) :
    ∀ ks : List (Tree L), nestedAll below ks →
      refreshKidsGuided own stale enter miss ks (notesAll μ join ks) = refreshKids own stale ks
  | [], _ => by simp only [refreshKidsGuided, refreshKids]
  | k :: ks, h => by
    simp only [nestedAll] at h
    simp only [notesAll, refreshKidsGuided, refreshKids,
      refreshGuided_eq own stale enter below μ join miss hjoin hskip k h.1,
      refreshKidsGuided_eq own stale enter below μ join miss hjoin hskip ks h.2]
end

mutual
/-- A tree's notes by another way of noting, from its notes by the first:
a subtree whose note `miss` holds of keeps its notes. -/
def renote (μ : L → M) (join : M → M → M) (miss : M → Bool) : Tree L → Tree M → Tree M
  | .node l kids, .node m ns =>
    if miss m then .node m ns
    else
      let ns' := renoteAll μ join miss kids ns
      .node (sum join (μ l) ns') ns'

def renoteAll (μ : L → M) (join : M → M → M) (miss : M → Bool) : List (Tree L) → List (Tree M) → List (Tree M)
  | k :: ks, n :: ns => renote μ join miss k n :: renoteAll μ join miss ks ns
  | _, ns => ns
end

mutual
/-- The notes kept are the notes from nothing by the other way, if it
notes the same every node whose own note `miss` holds of. -/
theorem renote_ok (μ μ' : L → M) (join : M → M → M) (miss : M → Bool)
    (hjoin : ∀ a b, miss (join a b) = true → miss a = true ∧ miss b = true)
    (hmiss : ∀ l, miss (μ l) = true → μ' l = μ l) :
    ∀ t : Tree L, renote μ' join miss t (notes μ join t) = notes μ' join t
  | .node l kids => by
    have e : ∀ ν : L → M, notes ν join (.node l kids) =
        .node (sum join (ν l) (notesAll ν join kids)) (notesAll ν join kids) := fun ν => by simp only [notes]
    rw [e μ, renote]
    cases hm : miss (sum join (μ l) (notesAll μ join kids)) with
    | true =>
      simp only [ite_true]
      rw [← e μ]
      refine (notes_congr μ μ' join _ fun x hx => hmiss x ?_).symm
      exact notes_all μ join miss hjoin (.node l kids) (by rw [e μ]; exact hm) x hx
    | false =>
      simp only [Bool.false_eq_true, ite_false, renoteAll_ok μ μ' join miss hjoin hmiss kids]
      rw [e μ']

theorem renoteAll_ok (μ μ' : L → M) (join : M → M → M) (miss : M → Bool)
    (hjoin : ∀ a b, miss (join a b) = true → miss a = true ∧ miss b = true)
    (hmiss : ∀ l, miss (μ l) = true → μ' l = μ l) :
    ∀ ks : List (Tree L), renoteAll μ' join miss ks (notesAll μ join ks) = notesAll μ' join ks
  | [] => by simp only [notesAll, renoteAll]
  | k :: ks => by
    simp only [notesAll, renoteAll, renote_ok μ μ' join miss hjoin hmiss k,
      renoteAll_ok μ μ' join miss hjoin hmiss ks]
end

/-! ## Under a context -/

variable {cc : EditStructure}

/-- The edits for a new way of taking each node and a run of edits of the
tree: the stale nodes taken again, unless the new way is the old, then
the tree's edits. -/
def redraw (own' : L → D) (stale : L → Bool) (calm : Bool) (t : Tree L) (es : List (Edit L)) :
    List (Edit D) :=
  let after := Edit.mapRun own' es
  if calm then after else refresh own' stale t ++ after

/-- Taking again is right, if a calm change leaves the tree as it was
taken, and one that isn't has the stale nodes' edits take it there. -/
theorem redraw_ok (own own' : L → D) (stale : L → Bool) (calm : Bool) (t : Tree L) (es : List (Edit L))
    (hcalm : calm = true → map own' t = map own t)
    (hstale : calm = false → run (edits D) (refresh own' stale t) (map own t) = map own' t) :
    run (edits D) (redraw own' stale calm t es) (map own t) = map own' (run (edits L) es t) := by
  have after := map_run own' es t
  simp only [redraw]
  cases hc : calm with
  | true =>
    simp only [ite_true]
    rw [← hcalm hc]
    exact after
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [run_append, hstale hc]
    exact after

/-- A tree's edits follow whatever edits take it to the new way of taking
each node. -/
theorem redrawn_ok (own own' : L → D) (first : List (Edit D)) (t : Tree L) (es : List (Edit L))
    (h : run (edits D) first (map own t) = map own' t) :
    run (edits D) (first ++ Edit.mapRun own' es) (map own t) = map own' (run (edits L) es t) := by
  rw [run_append, h]
  exact map_run own' es t

/-- A tree taken node by node, as an incremental function of a context
and the tree. `prepare` works out once what an edit of the context is;
`stale` says from that whether the edit could change what a node's label
is taken to, and `calm` whether an edit of a context changes none. An
edit of the tree is the same edit of the result; an edit of the context
that isn't calm takes the stale nodes again, and walks the rest. -/
def drawn {P : Type} (own : cc.Value → L → D) (prepare : cc.Value → cc.Edit → P) (stale : P → L → Bool)
    (calm : cc.Value → cc.Edit → Bool) : Inc (prod cc (runs (edits L))) (runs (edits D)) where
  f a := map (own a.1) a.2
  df a d := redraw (own (cc.apply d.1 a.1)) (stale (prepare a.1 d.1)) (calm a.1 d.1) a.2 d.2

/-- Taking a tree under a context is right, if a calm edit changes no
node's, and an edit changes only those of nodes it makes stale. -/
theorem drawn_ok {P : Type} (own : cc.Value → L → D) (prepare : cc.Value → cc.Edit → P)
    (stale : P → L → Bool) (calm : cc.Value → cc.Edit → Bool)
    (hcalm : ∀ c d l, calm c d = true → own (cc.apply d c) l = own c l)
    (hstale : ∀ c d l, stale (prepare c d) l = false → own (cc.apply d c) l = own c l) :
    (drawn own prepare stale calm).ok := by
  intro a d
  have after := map_run (own (cc.apply d.1 a.1)) d.2 a.2
  show run (edits D) _ (map (own a.1) a.2) = map (own (cc.apply d.1 a.1)) (run (edits L) d.2 a.2)
  simp only [drawn, redraw]
  cases hc : calm a.1 d.1 with
  | true =>
    have same : own (cc.apply d.1 a.1) = own a.1 := funext fun l => hcalm a.1 d.1 l hc
    simp only [ite_true]
    rw [same] at after ⊢
    exact after
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [run_append, refresh_ok (own a.1) (own (cc.apply d.1 a.1)) (stale (prepare a.1 d.1)) a.2
      fun l _ => hstale a.1 d.1 l]
    exact after

/-! ## Drawn from what's looked up -/

variable {K A : Type}

/-- A node drawn from its label and what its keys look up in the context:
the context reaches the doc only through the answers. -/
def reading (get : cc.Value → K → A) (keys : L → List K) (draw : L → List A → D) :
    cc.Value → L → D :=
  fun c l => draw l ((keys l).map (get c))

/-- Whether an edit touches one of a node's keys. -/
def touched (touches : cc.Edit → K → Bool) (keys : L → List K) : cc.Value → cc.Edit → L → Bool :=
  fun _ d l => (keys l).any (touches d)

/-- A node none of whose keys an edit touches is drawn as it was, if a key
an edit doesn't touch looks up what it did. -/
theorem reading_touched (get : cc.Value → K → A) (keys : L → List K) (draw : L → List A → D)
    (touches : cc.Edit → K → Bool) (h : ∀ c d k, touches d k = false → get (cc.apply d c) k = get c k)
    (c : cc.Value) (d : cc.Edit) (l : L) (hl : touched touches keys c d l = false) :
    reading get keys draw (cc.apply d c) l = reading get keys draw c l := by
  simp only [reading]
  congr 1
  apply List.map_congr_left
  intro k hk
  apply h
  simp only [touched, List.any_eq_false] at hl
  simpa using hl k hk

/-! ### Looked up through what's looked up -/

/-- A context as a node sees it: what its keys look up, and nothing for
any other key. -/
def only (get : cc.Value → K → Option A) [BEq K] (keys : List K) (c : cc.Value) (k : K) : Option A :=
  if keys.contains k then get c k else none

/-- A node drawn from its label and a lookup that answers only for its
keys: the keys its label gives, and the keys those answers give. A node
that reads through a first answer to a second lists both; a key left out
looks up nothing, whatever the context holds. -/
def reading2 [BEq K] (get : cc.Value → K → Option A) (keys1 : L → List K)
    (keys2 : L → (K → Option A) → List K) (draw : L → (K → Option A) → D) : cc.Value → L → D :=
  fun c l => draw l (only get (keys1 l ++ keys2 l (only get (keys1 l) c)) c)

/-- Whether an edit touches one of a node's keys, first or second. -/
def touched2 [BEq K] (get : cc.Value → K → Option A) (touches : cc.Edit → K → Bool) (keys1 : L → List K)
    (keys2 : L → (K → Option A) → List K) : cc.Value → cc.Edit → L → Bool :=
  fun c d l => (keys1 l).any (touches d) || (keys2 l (only get (keys1 l) c)).any (touches d)

theorem only_untouched [BEq K] [LawfulBEq K] (get : cc.Value → K → Option A) (touches : cc.Edit → K → Bool)
    (h : ∀ c d k, touches d k = false → get (cc.apply d c) k = get c k) (keys : List K) (c : cc.Value)
    (d : cc.Edit) (hk : keys.any (touches d) = false) : only get keys (cc.apply d c) = only get keys c := by
  funext k
  simp only [only]
  split
  · next hc =>
    apply h
    simp only [List.any_eq_false] at hk
    simpa using hk k (by simpa using hc)
  · rfl

/-- A node none of whose keys an edit touches is drawn as it was. -/
theorem reading2_touched [BEq K] [LawfulBEq K] (get : cc.Value → K → Option A) (keys1 : L → List K)
    (keys2 : L → (K → Option A) → List K) (draw : L → (K → Option A) → D)
    (touches : cc.Edit → K → Bool) (h : ∀ c d k, touches d k = false → get (cc.apply d c) k = get c k)
    (c : cc.Value) (d : cc.Edit) (l : L) (hl : touched2 get touches keys1 keys2 c d l = false) :
    reading2 get keys1 keys2 draw (cc.apply d c) l = reading2 get keys1 keys2 draw c l := by
  simp only [touched2, Bool.or_eq_false_iff] at hl
  have first := only_untouched get touches h (keys1 l) c d hl.1
  simp only [reading2, first]
  rw [only_untouched get touches h _ c d (by simpa [List.any_append] using hl)]

/-! ## Frames

A tree of docs, as the frames the text layout takes (`Deui/Fit.lean`). -/

mutual
/-- A tree's frames: each node's doc from its label, its kids' frames in
the doc's slots. -/
def frame (own : L → Fit.Doc S) : Tree L → Fit.Frame S
  | .node l kids => .node (own l) (frames own kids)

def frames (own : L → Fit.Doc S) : List (Tree L) → List (Fit.Frame S)
  | [] => []
  | k :: ks => frame own k :: frames own ks
end

theorem frames_eq (own : L → Fit.Doc S) (ks : List (Tree L)) : frames own ks = ks.map (frame own) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [frames, ih]

theorem frame_node (own : L → Fit.Doc S) (l : L) (kids : List (Tree L)) :
    frame own (.node l kids) = .node (own l) (kids.map (frame own)) := by
  rw [frame, frames_eq]

/-- A source of a kid, as a source of its frame; none for a kid the node
never had. -/
def Source.frame (own : L → Fit.Doc S) (n : Nat) : Source L → Option (Fit.Source S)
  | .kept j => if j < n then some (.kept j) else none
  | .fresh t => some (.fresh (Tree.frame own t))

mutual
/-- An edit of a tree, as the edit of its frames: the same, node for node.
It takes the tree as it was for how many kids each node had. -/
def Edit.frame (own : L → Fit.Doc S) : Edit L → Tree L → Fit.Edit S
  | .replace t, _ => .replace (Tree.frame own t)
  | .kid i e, .node _ kids =>
    match kids[i]? with
    | some k => .kid i (Edit.frame own e k)
    | none => .kid i (.replace (.node (.row []) []))
  | .reshape l sources, .node _ kids => .reshape (own l) (sources.filterMap (Source.frame own kids.length))
  | .each runs, .node _ kids => .each (Edit.frameEach own runs kids)

/-- A run of edits, each as the edit of the frames of the tree it finds. -/
def Edit.frameRun (own : L → Fit.Doc S) : List (Edit L) → Tree L → List (Fit.Edit S)
  | [], _ => []
  | e :: es, t => Edit.frame own e t :: Edit.frameRun own es (Edit.apply e t)

def Edit.frameEach (own : L → Fit.Doc S) : List (List (Edit L)) → List (Tree L) → List (List (Fit.Edit S))
  | es :: runs, k :: ks => Edit.frameRun own es k :: Edit.frameEach own runs ks
  | _, _ => []
end

mutual
/-- An edit of the tree is the same edit of its frames. -/
theorem Edit.frame_ok (own : L → Fit.Doc S) : ∀ (e : Edit L) (t : Tree L),
    Fit.Edit.apply (e.frame own t) (Tree.frame own t) = Tree.frame own (e.apply t)
  | .replace _, _ => rfl
  | .kid i e, .node l kids => by
    simp only [Edit.apply, frame_node]
    cases hk : kids[i]? with
    | none =>
      simp only [Edit.frame, hk, Fit.Edit.apply]
      have out : kids.length ≤ i := by
        rcases Nat.lt_or_ge i kids.length with h | h
        · simp [List.getElem?_eq_getElem h] at hk
        · exact h
      rw [List.modify_eq_self (by simpa using out), List.modify_eq_self out]
    | some k =>
      simp only [Edit.frame, hk, Fit.Edit.apply]
      rw [modify_map (Tree.frame own) _ (Edit.apply e) kids i fun x hx => by
        rw [hk] at hx
        cases hx
        exact Edit.frame_ok own e k]
  | .reshape l sources, .node l0 kids => by
    simp only [Edit.apply, Edit.frame, frame_node, Fit.Edit.apply]
    congr 1
    induction sources with
    | nil => rfl
    | cons s rest ih =>
      cases s with
      | fresh t => simp [Source.frame, Source.tree?, Fit.Source.frame, ih]
      | kept j =>
        by_cases hj : j < kids.length
        · simp [Source.frame, Source.tree?, Fit.Source.frame, hj, ih]
        · simp [Source.frame, Source.tree?, hj, ih]
  | .each runs, .node l kids => by
    simp only [Edit.apply, Edit.frame, frame_node, Fit.Edit.apply]
    rw [Edit.frameEach_ok own runs kids]

theorem Edit.frameRun_ok (own : L → Fit.Doc S) : ∀ (es : List (Edit L)) (t : Tree L),
    Fit.Edit.applyRun (Edit.frameRun own es t) (Tree.frame own t) = Tree.frame own (Edit.applyRun es t)
  | [], _ => rfl
  | e :: es, t => by
    simp only [Edit.frameRun, Fit.Edit.applyRun, Edit.applyRun]
    rw [Edit.frame_ok own e t]
    exact Edit.frameRun_ok own es (Edit.apply e t)

theorem Edit.frameEach_ok (own : L → Fit.Doc S) : ∀ (runs : List (List (Edit L))) (ks : List (Tree L)),
    Fit.Edit.applyEach (Edit.frameEach own runs ks) (ks.map (Tree.frame own)) =
      (Edit.applyEach runs ks).map (Tree.frame own)
  | [], ks => by
    cases ks <;> simp [Edit.frameEach, Edit.applyEach, Fit.Edit.applyEach]
  | es :: runs, [] => by simp [Edit.frameEach, Edit.applyEach, Fit.Edit.applyEach]
  | es :: runs, k :: ks => by
    simp only [Edit.frameEach, Edit.applyEach, List.map_cons, Fit.Edit.applyEach]
    rw [Edit.frameRun_ok own es k, Edit.frameEach_ok own runs ks]
end

/-- A tree's frames, as an incremental function of the tree. -/
def framed (own : L → Fit.Doc S) : Inc (edits L) (runs (Fit.edits S)) :=
  ⟨frame own, fun t e => [e.frame own t]⟩

theorem framed_ok (own : L → Fit.Doc S) : (framed own).ok := fun t e => Edit.frame_ok own e t

theorem applyEach_nil (ks : List (Fit.Frame S)) : Fit.Edit.applyEach [] ks = ks := by
  cases ks <;> rfl

end Tree

end Deui
