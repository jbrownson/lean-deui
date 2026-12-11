import Progred.Derived.Forms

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
  | .end_ => ⟨Display.entriesPath, .end_, .list .nil⟩
  | .whole (some v) => ⟨[], .value false, v⟩
  | .whole none => ⟨[], .label, .blob []⟩

/-- A part's edit, as its seed's: a write within an entry is a write a
step further in, in the list that holds it; one that replaces the part's
whole value is another seed. -/
def seedEdits (e : Entry) : Entry.Edit → List Seed.Edit
  | .replace e' => [.replace (seed e')]
  | .write [] w => [.replace (seed (Entry.Edit.apply (.write [] w) e))]
  | .write (r :: rest) w =>
    match e with
    | .entry p _ => [.write (.element p :: r :: rest) w]
    | .whole (some _) => [.write (r :: rest) w]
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
      | whole root => cases root <;> rfl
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
def within (e : Entry) (sel : Selection) : Bool := (⟨e, ⟨[]⟩, [], false, []⟩ : Display.Item).touches sel

mutual
/-- The values the errors of a value's evaluations are about, by path. -/
def failingIn (results : List (Value × Outcome)) (path : Path) : Value → List Path
  | .record fields =>
    (if (Value.record fields).kind? == some Kinds.evaluation then
      match ((Value.record fields).field? Kinds.expression).bind fun e => (results.find? (·.1 == e)).map (·.2) with
      | some (.failed _ (some rel)) => [path ++ [.key Kinds.expression] ++ rel]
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
  | .whole _ => true
  | .end_ => false

/-- The folds in a part. -/
def foldsIn (e : Entry) (folds : List (Path × Bool)) : List (Path × Bool) := folds.filter fun f => inside e f.1

/-- What of the editor's state a part is drawn with. -/
def narrow (e : Entry) (seen : Display.Seen) : Display.Seen :=
  { seen with selection := seen.selection.filter (within e), named := [],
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

/-- Every cell of a part's tree is in the part. -/
theorem cells_inside (e : Entry) (hang : Path → Hint → CellId → List (Tree Label))
    (hh : ∀ p h c, ∀ l ∈ Tree.labelsAll (hang p h c), p <+: l.path) :
    ∀ l ∈ Tree.labels ((seed e).tree hang), ∀ c, l.value = .cell c → inside e l.path = true := by
  intro l hl c hv
  cases e with
  | whole root => rfl
  | end_ =>
    simp only [seed, Seed.tree] at hl
    rw [tree, Tree.labels_node] at hl
    simp only [itemTrees, Tree.labelsAll, List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl
    simp [label, labelOf, Display.shallow] at hv
  | entry p v =>
    simp only [seed, Seed.tree, Value.listOne] at hl
    rw [tree, Tree.labels_node] at hl
    rcases List.mem_cons.mp hl with rfl | hl
    · simp [label, labelOf, Display.shallow] at hv
    · simp only [itemTrees, Tree.labelsAll_cons, Tree.labelsAll, List.append_nil] at hl
      exact List.isPrefixOf_iff_prefix.mpr (tree_under hang hh v _ _ l hl)

/-- A part's tree hangs the same by the folds in the part as by all the
folds: a fold elsewhere isn't one of its cells'. -/
theorem tree_inside (e : Entry) (cells : Cells) (folds : List (Path × Bool)) :
    (seed e).tree (linked ⟨cells, foldsIn e folds⟩ follows) = (seed e).tree (linked ⟨cells, folds⟩ follows) := by
  refine linked_same ⟨cells, folds⟩ ⟨cells, foldsIn e folds⟩
    (fun l => ∀ c, l.value = .cell c → inside e l.path = true) ?_ follows _ _ _ ?_
  · intro l c hl hv
    exact target_same _ _ _ _ c (find_inside e l.path (hl c hv) folds) rfl
  · exact cells_inside e _ (linked_under ⟨cells, folds⟩ follows)

/-- A part's nodes' own are the same with the folds in it as with all the
folds. -/
theorem owned_inside {D : Type} (shape : (CellId → Option Value) → View → Label → D) (e : Entry)
    (seen : Display.Seen) (cells : Cells) :
    ((owned shape).f ((narrow e seen, cells), seed e)).1 =
      ((owned shape).f (({ narrow e seen with folds := seen.folds }, cells), seed e)).1 := by
  show Tree.map _ ((seed e).tree (linked ⟨cells, foldsIn e seen.folds⟩ follows)) =
    Tree.map _ ((seed e).tree (linked ⟨cells, seen.folds⟩ follows))
  rw [tree_inside]
  rfl

/-- A part is drawn the same with the folds in it as with all the folds. -/
theorem lines_inside (e : Entry) (seen : Display.Seen) (cells : Cells) :
    (lines.f ((narrow e seen, cells), seed e)).1 =
      (lines.f (({ narrow e seen with folds := seen.folds }, cells), seed e)).1 := by
  have same := owned_inside Derived.shape e seen cells
  simp only [lines, framed, Cached.carrying, compose, same]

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

/-- Whether a part is drawn with the same by two states: most keystrokes
are in another part, and this is all that part does about them. The folds
are looked through only when they're not the very same. -/
def sameFor (e : Entry) (seen seen' : Display.Seen) : Bool :=
  seen'.ribbon == seen.ribbon &&
    (equal seen'.folds seen.folds || decide (foldsIn e seen'.folds = foldsIn e seen.folds)) &&
    equal seen'.results seen.results && equal seen'.layouts seen.layouts &&
    decide (seen'.selection.filter (within e) = seen.selection.filter (within e))

theorem narrow_same (e : Entry) (seen seen' : Display.Seen) (h : sameFor e seen seen' = true) :
    narrow e seen' = narrow e seen := by
  simp only [sameFor, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hr, hf⟩, hres⟩, hl⟩, hs⟩ := h
  have hf' : foldsIn e seen'.folds = foldsIn e seen.folds := by
    rcases hf with hf | hf
    · rw [equal_sound _ _ hf]
    · exact hf
  simp only [narrow, hr, hf', equal_sound _ _ hres, equal_sound _ _ hl, hs]

section
variable {cb : EditStructure}

/-- A part by `g`, which is given the part's seed under what the part is
drawn with: an incremental function of what parts are drawn under and the
part. It keeps what it was last drawn with: an edit that writes no
definition, doesn't edit the part and leaves what the part is drawn with
as it was, gives no edit and asks nothing of `g`. Most keystrokes are in
another part, and this is all this part does about them. -/
def partOf (g : Cached (prod Under (runs Seeds)) (runs cb)) : Cached (prod Under (runs Entry.edits)) (runs cb) where
  Cache := Display.Seen × (compose seeded g).Cache
  f a := (((compose seeded g).f a).1, (a.1.1, ((compose seeded g).f a).2))
  df k d :=
    if d.1.2.isEmpty && d.2.isEmpty && sameFor k.2.1 k.1 d.1.1 then ([], (d.1.1, k.2))
    else
      let made := (compose seeded g).df k.2 d
      (made.1, (d.1.1, made.2))

/-- A part by `g` depends on the state only by what the part is drawn
with. -/
theorem seeded_narrow (g : Cached (prod Under (runs Seeds)) (runs cb)) (seen seen' : Display.Seen) (cells : Cells)
    (e : Entry) (h : narrow e seen' = narrow e seen) :
    (compose seeded g).f ((seen', cells), e) = (compose seeded g).f ((seen, cells), e) := by
  simp only [compose, seeded, h]

theorem partOf_ok (g : Cached (prod Under (runs Seeds)) (runs cb)) (hg : g.ok) : (partOf g).ok := by
  intro a d
  obtain ⟨⟨seen, cells⟩, e⟩ := a
  obtain ⟨⟨seen', ces⟩, ds⟩ := d
  have law := compose_ok _ _ seeded_ok hg ((seen, cells), e) ((seen', ces), ds)
  show (run cb _ ((compose seeded g).f ((seen, cells), e)).1, _) =
    (((compose seeded g).f _).1, (seen', ((compose seeded g).f _).2))
  simp only [partOf]
  cases hq : (ces.isEmpty && ds.isEmpty && sameFor ((compose seeded g).f ((seen, cells), e)).2.1 seen seen') with
  | true =>
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hq
    obtain ⟨⟨h1, h2⟩, h3⟩ := hq
    subst h1
    subst h2
    have same : (compose seeded g).f ((seen', cells), e) = (compose seeded g).f ((seen, cells), e) :=
      seeded_narrow g seen seen' cells e (narrow_same e seen seen' h3)
    simp only [ite_true]
    show (((compose seeded g).f ((seen, cells), e)).1, (seen', ((compose seeded g).f ((seen, cells), e)).2)) =
      (((compose seeded g).f ((seen', cells), e)).1, (seen', ((compose seeded g).f ((seen', cells), e)).2))
    rw [same]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have l1 := congrArg Prod.fst law
    have l2 := congrArg Prod.snd law
    simp only at l1 l2
    exact Prod.ext l1 (Prod.ext rfl l2)

end

/-- A part's lines. -/
def part : Cached (prod Under (runs Entry.edits)) Lines := partOf lines

theorem part_ok : part.ok := partOf_ok lines lines_ok

/-- A part's lines, from nothing. -/
def partLines (seen : Display.Seen) (cells : Cells) (e : Entry) : List Line :=
  (lines.f ((narrow e seen, cells), seed e)).1

theorem part_lines (seen : Display.Seen) (cells : Cells) (e : Entry) :
    (part.f ((seen, cells), e)).1 = partLines seen cells e := rfl

/-- The document's lines, part by part, from nothing. -/
def docLines (d : Document) (seen : Display.Seen) : List (List Line) :=
  (Display.entries d.root).map (partLines seen d.cells)

end Progred.Derived
