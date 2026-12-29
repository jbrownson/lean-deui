import Progred.Laid

/-!
# Drawing with the whole document

A node only gets answers for the cells in its keys. Here we let it ask
about any cell. The two drawings must agree, even for names reached
through the definition of a kind, a function, or another cell.
-/

namespace Progred.Boxed
open Deui Derived

/-- Draw each entry from scratch, letting every form consult the editor's
full lookup. This drawing needs neither dependency lists nor notes. -/
def projectedForms (m : Model) (e : Display.Entry) : Tree Form :=
  let seen := narrow e m.seen
  let labels := (seed e).tree (linked ⟨m.doc.cells, m.seen.folds, m.extraLib.val⟩ follows)
  Tree.map (fun l => shape (m.doc.lookup? m.library) (view seen l) l) labels

private abbrev Lookup := CellId → Option Value

/-- A definition can give a name to a field, a parameter or a projection. -/
private def ReadsThrough (a b : Lookup) (k : CellId) : Prop :=
  a k = b k ∧ ∀ d, b k = some d → ∀ i ∈ mentions d, a i = b i

private structure Agrees (a b : Lookup) (w : View) (l : Label) : Prop where
  first : ∀ i ∈ keys1 w.selection l, a i = b i
  further : ∀ k ∈ through l, ReadsThrough a b k

variable {a b : Lookup} {w : View} {l : Label}

private theorem mentioned (d : Value) (k : CellId) (v : Value) (h : d.field? k = some v) :
    ∀ i ∈ (match v with
      | .cell c => [c]
      | .list xs => cellsOf (some (.list xs))
      | _ => []), i ∈ mentions d := by
  cases d <;> simp only [Value.field?, Ordered.get?_eq] at h
  case record fs =>
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    intro i hi
    refine List.mem_flatMap.mpr ⟨p, List.mem_of_find?_eq_some hp, ?_⟩
    cases p with
    | mk k v => cases v <;> exact hi
  all_goals cases h

private theorem ReadsThrough.kind (h : ReadsThrough a b k) (d : Value) (hd : b k = some d)
    (i : CellId) (hi : d.kind? = some i) : a i = b i := by
  unfold Value.kind? at hi
  split at hi
  · next c hc =>
    cases hi
    exact h.2 d hd i (mentioned _ _ _ hc i (by simp))
  · contradiction

private theorem ReadsThrough.list (h : ReadsThrough a b k) (field : CellId)
    (i : CellId) (hi : i ∈ cellsOf ((b k).bind (·.field? field))) : a i = b i := by
  cases hd : b k with
  | none => simp [hd, cellsOf] at hi
  | some d =>
    simp only [hd, Option.bind_some] at hi
    cases hv : d.field? field with
    | none => simp [hv, cellsOf] at hi
    | some v =>
      rw [hv] at hi
      cases v with
      | list xs => exact h.2 d hd i (mentioned _ _ _ hv i hi)
      | _ => simp [cellsOf] at hi

private theorem projection_eq (h : ReadsThrough a b k) (layouts : List ProjectionAnswer) :
    projection a layouts k = projection b layouts k := by
  unfold projection declaredProjection
  rw [h.1]
  cases hd : b k with
  | none => rfl
  | some d =>
    by_cases hkind : (d.kind? == some Kinds.def_) = true
    · simp only [Option.bind_some, hkind, ite_true]
      cases hp : d.field? Kinds.projection with
      | none => rfl
      | some v =>
        cases v with
        | cell i => simp only [Option.bind_some, h.2 d hd i (mentioned _ _ _ hp i (by simp))]
        | _ => rfl
    · have hn : d.kind? ≠ some Kinds.def_ := fun eq => hkind (by simp [eq])
      simp [hn]

private theorem registeredActive_eq (h : a k = b k) (preset : Preset) :
    registeredActive a preset k = registeredActive b preset k := by
  simp only [registeredActive, declaredProjection, h]

private theorem Agrees.owner (h : Agrees a b w l) (k : CellId) (hk : l.hint.owner = some k) :
    a k = b k := by
  apply h.first
  apply List.mem_append_right
  unfold stored
  exact List.mem_append_left _ (by simp [hk])

private theorem Agrees.role (h : Agrees a b w l) :
    slotRole a w.preset l.hint.role = slotRole b w.preset l.hint.role := by
  cases hh : l.hint with
  | value _ role =>
    cases hr : role.owner with
    | none => simp [slotRole, Display.Hint.role, hr]
    | some k =>
      have eq := h.owner k (by simp [Display.Hint.owner, hh, hr])
      simp [slotRole, Display.Hint.role, hr, registeredActive_eq eq]
  | _ => simp [slotRole, Display.Hint.role, Display.ValueRole.owner]

private theorem cell_eq (h : ReadsThrough a b c) (w : View) (p : Path) (opened : Bool)
    (role : Display.ValueRole)
    (hr : slotRole a w.preset role = slotRole b w.preset role) :
    cell a w p opened c role = cell b w p opened c role := by
  simp only [cell, name?, h.1, hr]
  cases hd : b c with
  | none => rfl
  | some d =>
    cases hk : d.kind? with
    | none => simp [hk]
    | some i => simp [hk, shown, name?, h.kind d hd i hk]

private theorem fieldWithTone_eq (h : a i = b i) (w : View) (p : Path) (fs : List (CellId × Value))
    (tone : Face) :
    fieldWithTone a w p fs i tone = fieldWithTone b w p fs i tone := by simp only [fieldWithTone, shown, name?, h]

private theorem field_eq (h : a i = b i) (w : View) (p : Path) (fs : List (CellId × Value)) :
    field a w p fs i = field b w p fs i := fieldWithTone_eq h w p fs .label

private theorem ordered_mem (a : Lookup) (fs : List (CellId × Value)) (x : CellId × Value)
    (hx : x ∈ ordered a fs) : x ∈ fs := by
  exact (ordered_perm a fs).mem_iff.mp hx

private theorem ordered_eq (fs : List (CellId × Value)) (h : ∀ x ∈ fs, a x.1 = b x.1) :
    ordered a fs = ordered b fs := by
  have names : fs.map (fun f => (name? a f.1, f)) = fs.map (fun f => (name? b f.1, f)) :=
    List.map_congr_left fun f hf => by simp only [name?, h f hf]
  unfold ordered
  rw [names]

private theorem fields_eq (w : View) (p : Path) (fs xs : List (CellId × Value))
    (h : ∀ x ∈ xs, a x.1 = b x.1) :
    xs.map (fun x => field a w p fs x.1) = xs.map (fun x => field b w p fs x.1) :=
  List.map_congr_left fun x hx => field_eq (h x hx) _ _ _

private theorem Agrees.fields (h : Agrees a b w l) (hv : l.value = .record fs) :
    ∀ x ∈ fs.toList, a x.1 = b x.1 := by
  intro x hx
  apply h.first
  exact List.mem_append_right _ (by
    rw [stored, hv]
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩))))

private theorem Agrees.adding (h : Agrees a b w l) (hv : l.value = .record fs) :
    pendingField a w l.path fs.toList = pendingField b w l.path fs.toList := by
  unfold pendingField
  split
  · next i hi =>
    have eq : a i = b i := by
      apply h.first
      apply List.mem_append_left
      rw [pending, hv]
      change pendingIn { selection := w.selection } l.path = some (.key i) at hi
      simp [hi]
    rw [field_eq eq]
  · rfl

private theorem record_eq (h : Agrees a b w l) (hv : l.value = .record fs) :
    record a w l.path fs.toList = record b w l.path fs.toList := by
  have hf := h.fields hv
  simp only [record, h.adding hv, ordered_eq _ hf]
  have hm : ∀ x ∈ (if w.preset == .raw then fs.toList else ordered b fs.toList), a x.1 = b x.1 := by
    split
    · exact hf
    · exact fun x hx => hf x (ordered_mem _ _ x hx)
  simp only [fields_eq w l.path fs.toList _ hm]

private theorem withFields_eq (h : Agrees a b w l) (hv : l.value = .record fs)
    (covered : List CellId) (content : Form) :
    withFields a w l.path fs.toList covered content = withFields b w l.path fs.toList covered content := by
  have hf := h.fields hv
  have rest := fun (test : CellId × Value → Bool) =>
    fields_eq w l.path fs.toList ((ordered b fs.toList).filter test)
      (fun x hx => hf x (ordered_mem _ _ x (List.mem_filter.mp hx).1))
  simp only [withFields, ordered_eq _ hf, rest, h.adding hv]

private theorem kinded_eq (h : Agrees a b w l) (hv : l.value = .record fs) (hk : ReadsThrough a b k) :
    kinded a w l.path k fs.toList = kinded b w l.path k fs.toList := by
  have hf := h.fields hv
  let declared := (fieldsOf b k).filter (· != Kinds.name)
  have hd : declared.map (field a w l.path fs.toList) = declared.map (field b w l.path fs.toList) :=
    List.map_congr_left fun i hi => field_eq (hk.list _ i (List.mem_filter.mp hi).1) _ _ _
  have hr := fun (test : CellId × Value → Bool) =>
    fields_eq w l.path fs.toList ((ordered b fs.toList).filter test)
      (fun x hx => hf x (ordered_mem _ _ x (List.mem_filter.mp hx).1))
  have he : fieldsOf a k = fieldsOf b k := by rw [fieldsOf, hk.1]; rfl
  unfold declared at hd
  simp only [kinded, he, h.adding hv, ordered_eq _ hf, hd, hr, shown, name?, hk.1]

private theorem definitionField_eq (h : a i = b i) (w : View) (p : Path) (fs : List (CellId × Value)) :
    definitionField a w p fs i = definitionField b w p fs i := by
  simp only [definitionField, fieldWithTone_eq h]

private theorem kindDefinition_eq (h : Agrees a b w l) (hv : l.value = .record fs)
    (hk : ReadsThrough a b Kinds.def_) :
    kindDefinition a w l.path fs.toList = kindDefinition b w l.path fs.toList := by
  have hf := h.fields hv
  let declared := (fieldsOf b Kinds.def_).filter (· != Kinds.name)
  have hd : declared.map (definitionField a w l.path fs.toList) =
      declared.map (definitionField b w l.path fs.toList) :=
    List.map_congr_left fun i hi => definitionField_eq (hk.list _ i (List.mem_filter.mp hi).1) _ _ _
  have hr := fun (test : CellId × Value → Bool) =>
    List.map_congr_left (l := (ordered b fs.toList).filter test)
      (fun x hx => definitionField_eq (hf x (ordered_mem _ _ x (List.mem_filter.mp hx).1)) w l.path fs.toList)
  have he : fieldsOf a Kinds.def_ = fieldsOf b Kinds.def_ := by rw [fieldsOf, hk.1]; rfl
  unfold declared at hd
  simp only [kindDefinition, he, h.adding hv, ordered_eq _ hf, hd, hr, shown, name?, hk.1]

private theorem namedArg_eq (h : a i = b i) (w : View) (p : Path) (fs : List (CellId × Value)) :
    namedArg a w p fs i = namedArg b w p fs i := by
  simp only [namedArg, shown, name?, h]

private theorem application_eq (w : View) (path : Path) (fs syntaxFields : List (CellId × Value))
    (head : Form) (params : List CellId) (hp : ∀ i ∈ params, a i = b i) :
    application a w path fs syntaxFields head params = application b w path fs syntaxFields head params := by
  unfold application
  split
  · congr 1
    exact List.map_congr_left fun i hi => namedArg_eq (hp i hi) _ _ _
  · rfl

private theorem codeCall_eq (h : Agrees a b w l) (hv : l.value = .record fs)
    (syntaxFields : List (CellId × Value)) (fn : CellId) (params : List CellId)
    (hp : ∀ i ∈ params, a i = b i) :
    codeCall a w l.path fs.toList syntaxFields fn params = codeCall b w l.path fs.toList syntaxFields fn params := by
  simp only [codeCall, withFields_eq h hv, application_eq w l.path fs.toList syntaxFields _ _ hp]

private theorem classicCall_eq (h : Agrees a b w l) (hv : l.value = .record fs)
    (params : List CellId) (symbol : Option String) (hp : ∀ i ∈ params, a i = b i) :
    classicCall a w l.path fs.toList params symbol = classicCall b w l.path fs.toList params symbol := by
  have hf := h.fields hv
  have hr := fun (test : CellId × Value → Bool) =>
    fields_eq w l.path fs.toList ((ordered b fs.toList).filter test)
      (fun x hx => hf x (ordered_mem _ _ x (List.mem_filter.mp hx).1))
  have hd : params.map (field a w l.path fs.toList) = params.map (field b w l.path fs.toList) :=
    List.map_congr_left fun i hi => field_eq (hp i hi) _ _ _
  unfold classicCall
  split
  · exact withFields_eq h hv _ _
  · simp only [hd, ordered_eq _ hf, hr, h.adding hv]

private theorem call_eq (h : Agrees a b w l) (hv : l.value = .record fs)
    (syntaxFields : List (CellId × Value)) :
    call a w l.path fs.toList syntaxFields = call b w l.path fs.toList syntaxFields := by
  unfold call
  cases he : valueOf fs.toList Kinds.function with
  | none => simp only [classicCall_eq h hv [] none (by simp)]
  | some f =>
    cases f with
    | cell c =>
      have hc : ReadsThrough a b c := by
        apply h.further
        rw [through, hv]
        apply List.mem_append_right
        have eq : (Value.record fs).field? Kinds.function = some (.cell c) := by
          rw [Value.field?, Ordered.get?_eq]
          exact he
        simp [eq, cellOf]
      have hp : ∀ i ∈ cellsOf ((b c).bind (·.field? Kinds.params)), a i = b i := hc.list _
      simp only [hc.1, classicCall_eq h hv _ _ hp, codeCall_eq h hv _ _ _ hp]
    | _ => simp only [classicCall_eq h hv [] none (by simp)]

private theorem Agrees.cell (h : Agrees a b w l) (hv : l.value = .cell c) : ReadsThrough a b c :=
  h.further c (by simp [through, hv])

private theorem Agrees.rest (h : Agrees a b w l) (hv : l.value = .record fs)
    (test : CellId × Value → Bool) :
    let xs := (ordered b fs.toList).filter test
    xs.map (fun x => field a w l.path fs.toList x.1) = xs.map (fun x => field b w l.path fs.toList x.1) :=
  fields_eq _ _ _ _ (fun x hx => h.fields hv x (ordered_mem _ _ x (List.mem_filter.mp hx).1))

private theorem layout_eq (h : Agrees a b w l) (hv : l.value = .record fs) (node : Node) :
    layout a w l.path fs.toList node = layout b w l.path fs.toList node := by
  induction node using Node.rec (motive_2 := fun ns => ∀ n ∈ ns,
      layout a w l.path fs.toList n = layout b w l.path fs.toList n) with
  | nil => contradiction
  | cons n ns ih rest x hx =>
    rcases List.mem_cons.mp hx with rfl | mem
    · exact ih
    · exact rest x mem
  | row ns ih | column ns ih => simp only [layout, List.map_congr_left ih]
  | either ns ih =>
    rw [layout, layout]
    apply congrArg alternatives
    apply List.map_congr_left
    intro child mem
    simp only [completeBranch, ih child mem, ordered_eq _ (h.fields hv), h.adding hv, h.rest hv]
  | panes x y hx hy => simp only [layout, hx, hy]
  | indent _ ih | center _ ih | pad _ _ ih | border _ ih | disclose _ _ ih => simp only [layout, ih]
  | words | heading | faint | mono | linkedMono | rule | part | drawing => simp only [layout]

private theorem evaluation_eq (h : Agrees a b w l) (hv : l.value = .record fs) :
    evaluationWithFields a w l.path fs.toList w.outcome =
      evaluationWithFields b w l.path fs.toList w.outcome := by
  simp only [evaluationWithFields, funext (layout_eq h hv)]

private theorem registeredRecord_eq (h : Agrees a b w l) (hv : l.value = .record fs)
    (hk : (Value.record fs).kind? = some k) (ht : ReadsThrough a b k) :
    registeredRecord a w l fs none = registeredRecord b w l fs none := by
  have hn : (k == Kinds.notebook) = true →
      notebook a w l.path fs.toList = notebook b w l.path fs.toList := by
    intro he
    have eq : a Kinds.entries = b Kinds.entries := by
      apply h.first
      simp [keys1, stored, hv, hk, eq_of_beq he]
    simp only [notebook, field_eq eq]
  cases he : k == Kinds.notebook with
  | true => simp only [registeredRecord, hv, hk, h.role, he,
      kinded_eq h hv ht, withFields_eq h hv, hn he, ite_true]
  | false =>
    cases hd : k == Kinds.def_ with
    | true =>
      have eq : k = Kinds.def_ := eq_of_beq hd
      subst k
      simp only [registeredRecord, hv, hk, h.role, he,
        kinded_eq h hv ht, withFields_eq h hv, call_eq h hv, evaluation_eq h hv,
        kindDefinition_eq h hv ht, Bool.false_eq_true, ite_false]
    | false =>
      simp only [registeredRecord, hv, hk, h.role, he, hd,
        kinded_eq h hv ht, withFields_eq h hv, call_eq h hv, evaluation_eq h hv,
        Bool.false_eq_true, ite_false, Bool.false_and]

private theorem drawn_eq (h : Agrees a b w l) : drawn a w l = drawn b w l := by
  unfold drawn
  cases hv : l.value with
  | cell c => exact cell_eq (h.cell hv) _ _ _ _ h.role
  | list _ => simp only [h.role]
  | record fs =>
    cases hk : (Value.record fs).kind? with
    | none => simp only [record_eq h hv]
    | some k =>
      have ht : ReadsThrough a b k := by
        apply h.further
        rw [through, hv]
        apply List.mem_append_left
        unfold Value.kind? at hk
        split at hk
        · next c hc => cases hk; simp [hc, cellOf]
        · contradiction
      simp only [record_eq h hv, kinded_eq h hv ht, withFields_eq h hv,
        projection_eq ht, declaredProjection, ht.1, layout_eq h hv, registeredRecord_eq h hv hk ht] <;> rfl
  | _ => rfl

private theorem value_eq (h : Agrees a b w l) : value a w l = value b w l := by
  simp only [value, drawn_eq h, h.role]

private theorem shape_eq (h : Agrees a b w l) : shape a w l = shape b w l := by
  have active (k) (hk : l.hint.owner = some k) :=
    registeredActive_eq (h.owner k hk) w.preset
  cases hh : l.hint with
  | value _ _ => simp only [shape, hh, value_eq h]
  | name missing owner =>
    have he : owner.any (fun k => k != LeanData.block && k != Kinds.def_ && registeredActive a w.preset k) =
        owner.any (fun k => k != LeanData.block && k != Kinds.def_ && registeredActive b w.preset k) := by
      cases owner with
      | none => rfl
      | some k => simp only [Option.any_some, active k (by simp [Display.Hint.owner, hh])]
    have hn : owner.any (fun k => k == Kinds.def_ && registeredActive a w.preset k) =
        owner.any (fun k => k == Kinds.def_ && registeredActive b w.preset k) := by
      cases owner with
      | none => rfl
      | some k => simp only [Option.any_some, active k (by simp [Display.Hint.owner, hh])]
    have hs : owner.any (fun k => k == LeanData.block && declaredProjection a k == some (.cell LeanData.sourceProjection)) =
        owner.any (fun k => k == LeanData.block && declaredProjection b k == some (.cell LeanData.sourceProjection)) := by
      cases owner with
      | none => rfl
      | some k =>
        have eq := h.owner k (by simp [Display.Hint.owner, hh])
        simp only [Option.any_some, declaredProjection, eq]
    simp only [shape, hh, he, hn, hs, value_eq h]
  | param k =>
    simp only [shape, hh, active k (by simp [Display.Hint.owner, hh]), value_eq h]
    cases hv : l.value with
    | cell c => cases editingAt w l.path .edge <;> simp only [shown, name?, (h.cell hv).1]
    | _ => rfl
  | params =>
    simp only [shape, hh, active Kinds.lambda (by simp [Display.Hint.owner, hh]), value_eq h]
  | paramType k =>
    simp only [shape, hh, active k (by simp [Display.Hint.owner, hh]), value_eq h]
  | entries =>
    simp only [shape, hh, active Kinds.notebook (by simp [Display.Hint.owner, hh]), value_eq h]
  | body =>
    simp only [shape, hh, active Kinds.section_ (by simp [Display.Hint.owner, hh]), value_eq h]
  | entry _ | label => simp only [shape, hh]
  | end_ =>
    simp only [shape, hh]
    cases hv : l.value with
    | record fs => simp only [ordered_eq _ (h.fields hv), h.adding hv, h.rest hv]
    | _ => rfl

/-- The keys of a node suffice for its actual form. Giving the form unrestricted
access to the document and library produces exactly the same result. -/
theorem own_shape (doc : Document) (seen : Display.Seen) (l : Label) :
    own shape (seen, doc.cells) l =
      shape (doc.lookup? (Library.merge seen.extraLib.val Builtin.library)) (view seen l) l := by
  let u : Under.Value := (seen, doc.cells)
  let full := get seen.extraLib.val
  let first := keys1 (seenBy l seen.selection) l
  let look := Tree.only full first u
  have same : doc.lookup? (Library.merge seen.extraLib.val Builtin.library) = full u :=
    funext fun c => (lookup_eq doc seen.extraLib.val c).symm
  rw [same]
  change shape (Tree.only full (first ++ keys2 l look) u) (view seen l) l = _
  apply shape_eq
  have known : ∀ c ∈ first, Tree.only full (first ++ keys2 l look) u c = full u c :=
    fun c hc => by simp [Tree.only, hc]
  refine ⟨known, ?_⟩
  intro k hk
  have hk1 : k ∈ first := List.mem_append_right _ (through_stored l k hk)
  refine ⟨known k hk1, ?_⟩
  intro d hd i hi
  have at_k : look k = some d := by simp [look, Tree.only, hk1, hd]
  have hi2 : i ∈ keys2 l look := List.mem_flatMap.mpr ⟨k, hk, by simpa only [at_k] using hi⟩
  simp [Tree.only, hi2]

/-- The forms from which a part is fitted are its forms drawn with the
editor's full lookup, including definitions opened by a fold. -/
theorem partForms_eq (m : Model) (e : Display.Entry) :
    partForms m.seen m.doc.cells e = projectedForms m e := by
  let seen := narrow e m.seen
  change Tree.map (own shape (seen, m.doc.cells))
    ((seed e).tree (linked ⟨m.doc.cells, foldsIn e m.seen.folds, m.extraLib.val⟩ follows)) = _
  rw [tree_inside, funext (own_shape m.doc seen)]
  rfl

/-- Lay out every entry independently, using unrestricted lookup for each form. -/
def projectedPieces (s : Setting) (m : Model) : List Piece :=
  m.viewEntries.map fun e =>
    Piece.of (Fitted.of s (projectedForms m e)) (m.selection.filter (within e))

/-- What the window keeps is the page drawn from the full document. -/
theorem Kept.projected {s : Setting} {m : Model} (k : Kept s m) :
    k.pieces = projectedPieces s m := by
  rw [k.pieces_eq]
  apply List.map_congr_left
  intro e _
  rw [partForms_eq]

end Progred.Boxed
