import Progred.Derived.Own

/-!
A part of the document, drawn by derivative: an entry of the root
notebook, the end of its entries, or the whole root. A part's tree is of a
seed: where it starts, how the value there is drawn, and the value. A part
is drawn with what of the editor's state is its own: the selection if
it's in the part, and the values its evaluations' errors are about.
-/

open Deui

namespace Progred.Derived

open Display (Entry Hint)

/-- What a part's tree is of. An entry is held as a list of the one, so
its node is the list's element, and the part's own node draws the place to
add an entry before it. A root with no value is a hole. -/
def seed : Entry → Seed
  | .entry p v => ⟨Display.entriesPath, .entry p, .listOne p v⟩
  | .end_ .nil => ⟨Display.entriesPath, .end_, .list .nil⟩
  | .end_ fields =>
    -- The empty list owns only the insertion point. Its immediate parent
    -- can then render the other fields at their real document paths.
    ⟨[], .end_, .record (fields.set Kinds.entries trivial (.list .nil))⟩
  | .whole (some v) path => ⟨path, .value false, v⟩
  | .whole none path => ⟨path, .label, .blob []⟩

/-- A part's edit, as its seed's: a write within an entry is a write a
step further in, in the list that holds it; one that replaces the part's
whole value is another seed. -/
def seedEdits (e : Entry) : Entry.Edit → List Seed.Edit
  | .replace e' => [.replace (seed e')]
  | .write [] w => [.replace (seed (Entry.Edit.apply (.write [] w) e))]
  | .write (r :: rest) w =>
    match e with
    | .entry p _ => [.write (.element p :: r :: rest) w]
    | .whole (some _) _ => [.write (r :: rest) w]
    | _ => []

/-- A write within the one element of a list is the list of that element
written. -/
theorem written_within (p : Position) (v : Value) (r : TreeStep) (rest : TreePath) (w : Option Value) :
    (Value.listOne p v).written (.element p :: r :: rest) w = .listOne p (v.written (r :: rest) w) := by
  have hstep : (Value.listOne p v).step? (.element p) = some v := by simp [Value.listOne, Value.step?, Ordered.get?]
  have hset : ∀ c, (Value.listOne p v).setStep (.element p) c = some (.listOne p c) := fun c => by
    simp [Value.listOne, Value.setStep, Ordered.set_head]
  cases hp : v.put (r :: rest) w with
  | none =>
    have : (Value.listOne p v).put (.element p :: r :: rest) w = none := by
      cases w <;> simp_all [Value.put, Value.set, Value.without, bind, Option.bind]
    simp [Value.written, hp, this]
  | some c' =>
    have : (Value.listOne p v).put (.element p :: r :: rest) w = some (.listOne p c') := by
      cases w <;> simp_all [Value.put, Value.set, Value.without, bind, Option.bind]
    simp [Value.written, hp, this]

theorem seedEdits_ok (e : Entry) (d : Entry.Edit) : run Seeds (seedEdits e d) (seed e) = seed (d.apply e) := by
  cases d with
  | replace e' => rfl
  | write rel w =>
    cases rel with
    | nil => rfl
    | cons r rest =>
      cases e with
      | end_ => rfl
      | whole root _ => cases root <;> rfl
      | entry p v =>
        show ({ seed (.entry p v) with value := (Value.listOne p v).written (.element p :: r :: rest) w } : Seed) = _
        rw [written_within]
        rfl

/-- A run of a part's edits, as its seed's. -/
def seedRun : Entry → List Entry.Edit → List Seed.Edit
  | _, [] => []
  | e, d :: ds => seedEdits e d ++ seedRun (d.apply e) ds

theorem seedRun_ok : ∀ (ds : List Entry.Edit) (e : Entry),
    run Seeds (seedRun e ds) (seed e) = seed (run Entry.edits ds e)
  | [], _ => rfl
  | d :: ds, e => by
    show run Seeds (seedEdits e d ++ seedRun (d.apply e) ds) (seed e) = seed (run Entry.edits ds (d.apply e))
    rw [run_append, seedEdits_ok, seedRun_ok ds (d.apply e)]

/-! ## What a part is drawn with -/

/-- Whether a selection is in a part, or the part in it, or it's of an
entry being added that the part draws. -/
def within (e : Entry) (sel : Selection) : Bool := e.touches sel

/-- Resolve the diagnostic relative to this occurrence of the evaluation.
The same expression may be displayed in several places. -/
def diagnosticPath (evaluation relative : Path) : Path :=
  evaluation ++ [.key Kinds.expression] ++ relative

mutual
/-- The values the errors of a value's evaluations are about, by path. -/
def failingIn (results : List (Value × Outcome)) (path : Path) : Value → List Path
  | .record fields =>
    (if (Value.record fields).kind? == some Kinds.evaluation then
      match ((Value.record fields).field? Kinds.expression).bind fun e => (results.find? (·.1 == e)).map (·.2) with
      | some (.failed _ (some rel)) => [diagnosticPath path rel]
      | _ => []
    else []) ++ failingFields results path fields
  | .list items => failingItems results path items
  | _ => []

def failingFields (results : List (Value × Outcome)) (path : Path) {allows : CellId → Prop} :
    Fields allows → List Path
  | .nil => []
  | .cons l _ x rest => failingIn results (path ++ [.key l]) x ++ failingFields results path rest

def failingItems (results : List (Value × Outcome)) (path : Path) {allows : Position → Prop} :
    Items allows → List Path
  | .nil => []
  | .cons p _ x rest => failingIn results (path ++ [.element p]) x ++ failingItems results path rest
end

/-- The values a part's evaluations' errors are about: none, without
looking, when no error is about a value. -/
def failing (results : List (Value × Outcome)) (s : Seed) : List Path :=
  if results.any fun r => match r.2 with | .failed _ (some _) => true | _ => false then
    failingIn results s.path s.value
  else []

/-- Whether a path is in a part: at an entry or under it, or anywhere when
the part is the whole root. -/
def inside (e : Entry) (path : Path) : Bool :=
  match e with
  | .entry p _ => (Display.entryAt p).isPrefixOf path
  | .whole .. => true
  | .end_ _ => true

/-- The folds in a part. -/
def foldsIn (e : Entry) (folds : List (Path × Bool)) : List (Path × Bool) := folds.filter fun f => inside e f.1

/-- What of the editor's state a part is drawn with. -/
def narrow (e : Entry) (seen : Display.Seen) : Display.Seen :=
  { seen with selection := seen.selection.filter (within e), named := [], focus := none,
              failing := failing seen.results (seed e), folds := foldsIn e seen.folds }

/-- The fold at a path in a part is among the part's. -/
theorem find_inside (e : Entry) (path : Path) (h : inside e path = true) : ∀ folds : List (Path × Bool),
    (foldsIn e folds).find? (·.1 == path) = folds.find? (·.1 == path)
  | [] => rfl
  | f :: fs => by
    have ih := find_inside e path h fs
    simp only [foldsIn] at ih ⊢
    cases hf : f.1 == path with
    | true =>
      have hin : inside e f.1 = true := by rw [eq_of_beq hf]; exact h
      simp [hin, hf]
    | false =>
      cases hin : inside e f.1 with
      | true => simp [hin, hf, ih]
      | false => simp [hin, hf, ih]

/-- Only the synthetic list around an entry can be outside the part. -/
private theorem node_inside (e : Entry) (hang : Path → Hint → CellId → List (Tree Label))
    (hh : ∀ p h c, ∀ l ∈ Tree.labelsAll (hang p h c), p <+: l.path) :
    ∀ l ∈ Tree.labels ((seed e).tree hang), ((l.hint matches .entry _) = false ∨ ∀ items, l.value ≠ .list items) → inside e l.path = true := by
  intro l hl hv
  cases e with
  | whole root _ => rfl
  | end_ _ => rfl
  | entry p v =>
    simp only [seed, Seed.tree, Value.listOne] at hl
    rw [tree, Tree.labels_node] at hl
    rcases List.mem_cons.mp hl with rfl | hl
    · rcases hv with h | h
      · contradiction
      · exact absurd rfl (h _)
    · simp only [itemTrees, Tree.labelsAll_cons, Tree.labelsAll, List.append_nil] at hl
      exact List.isPrefixOf_iff_prefix.mpr (tree_under hang hh v _ _ l hl)

/-- Every cell of a part's tree is in the part. -/
theorem cells_inside (e : Entry) (hang : Path → Hint → CellId → List (Tree Label))
    (hh : ∀ p h c, ∀ l ∈ Tree.labelsAll (hang p h c), p <+: l.path) :
    ∀ l ∈ Tree.labels ((seed e).tree hang), ∀ c, l.value = .cell c → inside e l.path = true := by
  intro l hl c hv
  exact node_inside e hang hh l hl (Or.inr (by simp [hv]))

/-- A part's tree hangs the same by the folds in the part as by all the
folds: a fold elsewhere isn't one of its cells'. -/
theorem tree_inside (e : Entry) (cells : Cells) (folds : List (Path × Bool)) (extra : Library) :
    (seed e).tree (linked ⟨cells, foldsIn e folds, extra⟩ follows) = (seed e).tree (linked ⟨cells, folds, extra⟩ follows) := by
  refine linked_same ⟨cells, folds, extra⟩ ⟨cells, foldsIn e folds, extra⟩
    (fun l => ∀ c, l.value = .cell c → inside e l.path = true) ?_ follows _ _ _ ?_
  · intro l c hl hv
    exact target_same _ _ _ _ c (find_inside e l.path (hl c hv) folds) rfl rfl
  · exact cells_inside e _ (linked_under ⟨cells, folds, extra⟩ follows)

/-- A part's nodes' own are the same with the folds in it as with all the
folds. -/
theorem owned_inside {D : Type} (shape : (CellId → Option Value) → View → Label → D) (e : Entry)
    (seen : Display.Seen) (cells : Cells) :
    ((owned shape).f ((narrow e seen, cells), seed e)).1 =
      ((owned shape).f (({ narrow e seen with folds := seen.folds }, cells), seed e)).1 := by
  show Tree.map _ ((seed e).tree (linked ⟨cells, foldsIn e seen.folds, seen.extraLib.val⟩ follows)) =
    Tree.map _ ((seed e).tree (linked ⟨cells, seen.folds, seen.extraLib.val⟩ follows))
  rw [tree_inside]
  apply Tree.map_congr
  intro l hl
  have closed : closedFor (narrow e seen) l = closedFor { narrow e seen with folds := seen.folds } l := by
    by_cases h : (l.hint matches .entry _) = false
    · have hin := node_inside e _ (linked_under ⟨cells, seen.folds, seen.extraLib.val⟩ follows) l hl
        (Or.inl h)
      simp only [closedFor, Display.containerClosed, narrow, find_inside e _ hin]
    · simp only [Bool.not_eq_false] at h
      cases hh : l.hint <;> simp [closedFor, hh] at h ⊢
  simp only [own, ownBy, Tree.reading2, view, closed]
  rfl

/-- A part, as its seed under what it's drawn with. It keeps the part. -/
def seeded : Cached (prod Under (runs Entry.edits)) (prod Under (runs Seeds)) where
  Cache := Entry
  f a := (((narrow a.2 a.1.1, a.1.2), seed a.2), a.2)
  df e d := (((narrow (run Entry.edits d.2 e) d.1.1, d.1.2), seedRun e d.2), run Entry.edits d.2 e)

theorem seeded_ok : seeded.ok := by
  intro a d
  show (((narrow (run Entry.edits d.2 a.2) d.1.1, run cellsEdits d.1.2 a.1.2), run Seeds (seedRun a.2 d.2) (seed a.2)),
      run Entry.edits d.2 a.2) = _
  rw [seedRun_ok]
  rfl

/-- Whether a part is drawn with the same by `seen'` as by its previously
narrowed state `was`: most keystrokes are in another part, and this is all
that part does about them. -/
def sameNarrow (e : Entry) (was seen' : Display.Seen) : Bool :=
  ((seen'.folds.isEmpty && was.folds.isEmpty) || decide (foldsIn e seen'.folds = was.folds)) &&
    equal seen'.results was.results && equal seen'.layouts was.layouts &&
    decide (seen'.preset = was.preset) && equal seen'.projectionErrors was.projectionErrors &&
    equal seen'.extraLib was.extraLib &&
    decide (seen'.selection.filter (within e) = was.selection)

theorem narrow_sameNarrow (e : Entry) (seen seen' : Display.Seen)
    (h : sameNarrow e (narrow e seen) seen' = true) :
    narrow e seen' = narrow e seen := by
  simp only [sameNarrow, narrow, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨hf, hres⟩, hl⟩, hp⟩, hpe⟩, hel⟩, hs⟩ := h
  have hf' : foldsIn e seen'.folds = foldsIn e seen.folds := by
    rcases hf with ⟨h1, h2⟩ | hf
    · rw [h1, h2]; rfl
    · exact of_decide_eq_true hf
  simp only [hf', equal_sound _ _ hres, equal_sound _ _ hl, of_decide_eq_true hp,
    equal_sound _ _ hpe, equal_sound _ _ hel, of_decide_eq_true hs]

section
variable {cb : EditStructure}

/-- A part by `g`, which is given the part's seed under what the part is
drawn with: an incremental function of what parts are drawn under and the
part. It keeps the narrowed state it was last drawn with: an edit that writes
no definition, doesn't edit the part and leaves what the part is drawn with
as it was, gives no edit and returns its cache unchanged. Because the cache
stores only `narrow e seen`, both output and cache depend on `seen` solely
through `narrow e seen` (`partOf_narrow`), enabling targeted O(log N) dispatch
across parts. -/
def partOf (g : Cached (prod Under (runs Seeds)) (runs cb)) : Cached (prod Under (runs Entry.edits)) (runs cb) where
  Cache := Display.Seen × (compose seeded g).Cache
  f a := (((compose seeded g).f a).1, (narrow a.2 a.1.1, ((compose seeded g).f a).2))
  df k d :=
    if d.1.2.isEmpty && d.2.isEmpty && sameNarrow k.2.1 k.1 d.1.1 then ([], k)
    else
      let made := (compose seeded g).df k.2 d
      (made.1, (narrow made.2.1 d.1.1, made.2))

/-- A part by `g` depends on the state only by what the part is drawn
with. -/
theorem seeded_narrow (g : Cached (prod Under (runs Seeds)) (runs cb)) (seen seen' : Display.Seen) (cells : Cells)
    (e : Entry) (h : narrow e seen' = narrow e seen) :
    (compose seeded g).f ((seen', cells), e) = (compose seeded g).f ((seen, cells), e) := by
  simp only [compose, seeded, h]

/-- Both output and cache of `partOf g` depend on `seen` only through `narrow e seen`. -/
theorem partOf_narrow (g : Cached (prod Under (runs Seeds)) (runs cb)) (seen seen' : Display.Seen) (cells : Cells)
    (e : Entry) (h : narrow e seen' = narrow e seen) :
    (partOf g).f ((seen', cells), e) = (partOf g).f ((seen, cells), e) := by
  simp only [partOf, h, seeded_narrow g seen seen' cells e h]

theorem partOf_ok (g : Cached (prod Under (runs Seeds)) (runs cb)) (hg : g.ok) : (partOf g).ok := by
  intro a d
  obtain ⟨⟨seen, cells⟩, e⟩ := a
  obtain ⟨⟨seen', ces⟩, ds⟩ := d
  have law := compose_ok _ _ seeded_ok hg ((seen, cells), e) ((seen', ces), ds)
  show (run cb _ ((compose seeded g).f ((seen, cells), e)).1, _) =
    (((compose seeded g).f _).1, (narrow (run Entry.edits ds e) seen', ((compose seeded g).f _).2))
  simp only [partOf]
  cases hq : (ces.isEmpty && ds.isEmpty && sameNarrow ((compose seeded g).f ((seen, cells), e)).2.1 (narrow e seen) seen') with
  | true =>
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hq
    obtain ⟨⟨h1, h2⟩, h3⟩ := hq
    subst h1
    subst h2
    have hn : narrow e seen' = narrow e seen := narrow_sameNarrow e seen seen' h3
    have same : (compose seeded g).f ((seen', cells), e) = (compose seeded g).f ((seen, cells), e) :=
      seeded_narrow g seen seen' cells e hn
    simp only [ite_true]
    show (((compose seeded g).f ((seen, cells), e)).1, (narrow e seen, ((compose seeded g).f ((seen, cells), e)).2)) =
      (((compose seeded g).f ((seen', cells), e)).1, (narrow e seen', ((compose seeded g).f ((seen', cells), e)).2))
    rw [same, hn]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have l1 := congrArg Prod.fst law
    have l2 := congrArg Prod.snd law
    simp only at l1 l2
    have le : ((compose seeded g).df ((compose seeded g).f ((seen, cells), e)).2 ((seen', ces), ds)).2.1 =
        run Entry.edits ds e := congrArg Prod.fst l2
    exact Prod.ext l1 (Prod.ext (by rw [le]) l2)

/-- Context-passed counterpart of `partOf`: omits `Cells` from per-part cache,
allowing cell-definition writes that miss a part's bloom mask to skip the part
completely (`partOfU_miss`). -/
def partOfU (g : Lists.UnderCached Under (runs Seeds) (runs cb)) :
    Lists.UnderCached Under (runs Entry.edits) (runs cb) where
  Cache := Display.Seen × Entry × g.Cache
  f a :=
    let ns := narrow a.2 a.1.1
    let made := g.f ((ns, a.1.2), seed a.2)
    (made.1, (ns, a.2, made.2))
  df c k d :=
    if d.1.2.isEmpty && d.2.isEmpty && sameNarrow k.2.1 k.1 d.1.1 then ([], k)
    else
      let e' := run Entry.edits d.2 k.2.1
      let ns' := narrow e' d.1.1
      let made := g.df (k.1, c.2) k.2.2 ((ns', d.1.2), seedRun k.2.1 d.2)
      (made.1, (ns', e', made.2))

theorem partOfU_narrow (g : Lists.UnderCached Under (runs Seeds) (runs cb)) (seen seen' : Display.Seen)
    (cells : Cells) (e : Entry) (h : narrow e seen' = narrow e seen) :
    (partOfU g).f ((seen', cells), e) = (partOfU g).f ((seen, cells), e) := by
  simp only [partOfU, h]

theorem partOfU_ok (g : Lists.UnderCached Under (runs Seeds) (runs cb)) (hg : g.ok) : (partOfU g).ok := by
  intro c e d ds
  obtain ⟨seen, cells⟩ := c
  obtain ⟨seen', ces⟩ := d
  simp only [partOfU]
  cases hq : (ces.isEmpty && ds.isEmpty && sameNarrow e (narrow e seen) seen') with
  | true =>
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hq
    obtain ⟨⟨h1, h2⟩, h3⟩ := hq
    subst h1; subst h2
    have hn : narrow e seen' = narrow e seen := narrow_sameNarrow e seen seen' h3
    simp only [ite_true]
    show ((g.f ((narrow e seen, cells), seed e)).1, (narrow e seen, e, (g.f ((narrow e seen, cells), seed e)).2)) =
      ((g.f ((narrow e seen', cells), seed e)).1, (narrow e seen', e, (g.f ((narrow e seen', cells), seed e)).2))
    rw [hn]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have law := hg (narrow e seen, cells) (seed e) (narrow (run Entry.edits ds e) seen', ces) (seedRun e ds)
    dsimp only [runs] at law
    rw [seedRun_ok ds e] at law
    have h1 := congrArg Prod.fst law
    have h2 := congrArg Prod.snd law
    exact Prod.ext h1 (Prod.ext rfl (Prod.ext rfl h2))

end

end Progred.Derived
