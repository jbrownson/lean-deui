import Progred.ActionLaws

/-!
# Where an edit can reach

Paths on the screen may follow the same cell. Compare locations in
storage, after following those references. Within one definition a
write can change its ancestors and descendants, but no sibling subtree.
-/

namespace Progred

/-- Two stored places are separate when they start in different values
or their steps diverge before either place is reached. -/
def Location.apart (a b : Location) : Prop :=
  a.start ≠ b.start ∨ (¬ a.steps <+: b.steps) ∧ (¬ b.steps <+: a.steps)

private theorem erased {κ : Type} [Ord κ] [Std.TransCmp (compare : κ → κ → Ordering)]
    [BEq κ] [LawfulBEq κ] {allows : κ → Prop} (xs : Ordered κ Value allows)
    (onward : ∀ a b, allows a → After a b → allows b) (k : κ) :
    (xs.erase onward k).get? k = none := by
  rw [Ordered.get?_eq, Ordered.toList_erase, Option.map_eq_none_iff, List.find?_eq_none]
  intro x hx he
  have h := (List.mem_filter.mp hx).2
  simp [eq_of_beq he] at h

private theorem put_here (path : TreePath) (v v' : Value) (w : Option Value)
    (h : v.put path w = some v') : v'.at? path = w := by
  induction path generalizing v v' with
  | nil => cases w <;> simp [Value.put, Value.set, Value.without] at h; subst h; rfl
  | cons s more ih =>
    cases more with
    | nil =>
      cases w with
      | some x => simp [Value.at?, Value.step_setStep_same v s x v' h]
      | none =>
        change v.withoutStep s = some v' at h
        cases v <;> cases s <;> simp only [Value.withoutStep, Option.some.injEq, reduceCtorEq] at h <;>
          subst h <;> simp [Value.at?, Value.step?, Value.field?, erased]
    | cons r rest =>
      obtain ⟨c, c', _, hc, hs⟩ := Value.put_deep v s r rest w v' h
      rw [Value.at?, Value.step_setStep_same _ _ _ _ hs, Option.bind_some]
      exact ih c c' hc

private theorem put_apart (path other : TreePath) (v v' : Value) (w : Option Value)
    (h : v.put path w = some v') (hp : ¬ path <+: other) (hq : ¬ other <+: path) :
    v'.at? other = v.at? other := by
  induction path generalizing v v' other with
  | nil => exact absurd List.nil_prefix hp
  | cons s more ih =>
    cases other with
    | nil => exact absurd List.nil_prefix hq
    | cons t rest =>
      simp only [Value.at?]
      by_cases he : t = s
      · subst t
        simp only [List.prefix_cons_inj] at hp hq
        cases more with
        | nil => exact absurd List.nil_prefix hp
        | cons r rs =>
          obtain ⟨c, c', hv, hc, hs⟩ := Value.put_deep v s r rs w v' h
          rw [Value.step_setStep_same _ _ _ _ hs, hv, Option.bind_some, Option.bind_some]
          exact ih rest c c' hc hp hq
      · rw [(Value.put_other _ _ _ _ _ h).1 _ he]

namespace Document

private theorem written_start (d : Document) (l : Location) (w : Option Value) :
    (d.written l w).startValue? l.start =
      if l.steps = [] then w else (d.startValue? l.start).map (·.written l.steps w) := by
  obtain ⟨start, steps⟩ := l
  cases start <;> cases steps <;>
    simp [written, startValue_cell, Model.defined_self, Model.definedWithin_self] <;> rfl

/-- Reading a successful write at the same location gives the value
written, or absence for a deletion. -/
theorem written_here (d : Document) (l : Location) (w : Option Value) (h : d.lands l = true) :
    (d.written l w).valueAt l = w := by
  unfold valueAt
  rw [written_start]
  obtain ⟨start, steps⟩ := l
  cases steps with
  | nil => cases w <;> rfl
  | cons s rest =>
    simp only [lands] at h
    obtain ⟨v, hv, hl⟩ := (Option.any_eq_true _ _).mp h
    have ok := (Value.put_lands (s :: rest) (by simp) v w).trans hl
    obtain ⟨v', hp⟩ := Option.isSome_iff_exists.mp ok
    simpa [hv, Value.written, hp] using put_here _ _ _ _ hp

/-- No write changes a separate stored location, even within the same
record, list or definition. -/
theorem written_apart (d : Document) (l : Location) (w : Option Value) (other : Location)
    (h : l.apart other) : (d.written l w).valueAt other = d.valueAt other := by
  obtain ⟨a, path⟩ := l
  obtain ⟨b, steps⟩ := other
  unfold valueAt
  by_cases hab : a = b
  · subst b
    obtain ⟨hp, hq⟩ := h.resolve_left (by simp)
    rw [written_start (l := ⟨a, path⟩)]
    cases path with
    | nil => exact absurd List.nil_prefix hp
    | cons s rest =>
      cases hv : d.startValue? a with
      | none => simp
      | some v =>
        cases hw : v.put (s :: rest) w with
        | none => simp [Value.written, hw]
        | some v' => simpa [hv, Value.written, hw] using put_apart _ steps _ _ _ hw hp hq
  · have same : (d.written ⟨a, path⟩ w).startValue? b = d.startValue? b := by
      cases a <;> cases b <;> cases path <;> try rfl
      all_goals simp at hab
      · simp only [written, startValue_cell, Model.defined_other _ _ _ _ (Ne.symm hab)]
      · simp only [written, startValue_cell, Model.definedWithin_other _ _ _ _ _ (Ne.symm hab)]
    simp only [same]

end Document

namespace Model

/-- A step preserves every stored place separate from all its writes.
Each path is resolved in the document left by the preceding writes. -/
theorem write_apart (m made : Model) (ws : List Write) (typing : Bool)
    (places : List (Location × Option Value)) (other : Location)
    (h : m.write ws typing = some made) (hp : Write.places? m.doc ws = some places)
    (ha : ∀ p ∈ places, p.1.apart other) : made.doc.valueAt other = m.doc.valueAt other := by
  simp only [write, hp, Option.map_some, Option.some.injEq] at h
  subst made
  rw [enact_doc]
  clear hp
  generalize m.doc = d
  induction places generalizing d with
  | nil => rfl
  | cons p rest ih =>
    rw [List.foldl_cons, ih (fun x hx => ha x (List.mem_cons_of_mem _ hx))]
    exact Document.written_apart _ _ _ _ (ha p (by simp))

/-- A single accepted write puts precisely its requested value at its
resolved location, including deletion and defining a cell. -/
theorem write_here (m made : Model) (w : Write) (typing : Bool) (l : Location) (v : Option Value)
    (h : m.write [w] typing = some made) (hp : w.place? m.doc = some (l, v)) :
    made.doc.valueAt l = v := by
  have lands : m.doc.lands l = true := by
    cases w <;> simp only [Write.place?, Write.along, Option.bind_eq_some_iff] at hp
    · obtain ⟨_, _, h⟩ := hp; split at h <;> cases h; assumption
    · obtain ⟨_, _, h⟩ := hp; split at h <;> cases h; assumption
    · cases hp; rfl
  simp only [write, Write.places?, hp, Option.map_some, Option.some.injEq] at h
  subst made
  rw [enact_doc]
  exact Document.written_here m.doc l v lands

end Model

namespace Laws
open Deui Boxed

private theorem typed_line (w : Window) (sel : Selection) (e : Editing) (c : Char)
    (hq : quiet w) (hs : w.m.selection = some sel) (he : sel.editing = some e) (line : e.picker = false) :
    (w.step (.text c.toString)).m.doc =
      (Model.retype w.m sel ((w.m.typedIn sel e).put c.toString)).doc := by
  let f := (w.m.typedIn sel e).put c.toString
  let made := Model.retype w.m sel f
  have typed : w.m.typed c = made := by
    simp only [Model.typed, hs, he, line, Bool.false_and, Bool.false_eq_true, ite_false]
    rfl
  have placed : Model.placed w.reading w.m made = made := by
    have sel' : made.selection = some { sel with editing := made.selection.bind (·.editing) } := by
      unfold made Model.retype
      simp only [Bool.false_eq_true, ite_false]
      rfl
    unfold Model.placed
    rw [sel']
    simp [hs]
  have step : w.step (.text c.toString) = (w.edited { made with reveal := true }.emitted).settled := by
    simp only [Window.step, Window.respond, hq.2, Window.unasked, hq.1, String.foldl_eq_foldl_toList, Char.toString,
      String.toList_singleton, List.foldl_cons, List.foldl_nil, typed, placed]
  rw [step, settled_doc, Window.edited_m, Editor.emitted_all w.m { made with reveal := true }
    ((retype_valid w.m sel f false).base.trans w.takenUp)]
  rfl

private theorem writeLine_effects (m : Model) (p : Path) (text : String)
    (ht : ((m.doc.at? p).bind Value.text?).isSome = true) :
    let out := Model.writeLine m p text
    out.library = m.library ∧ ∀ here other,
      m.doc.location? (p ++ [.key Kinds.bytes]) = some here → here.apart other →
      out.doc.valueAt other = m.doc.valueAt other := by
  let path := p ++ [.key Kinds.bytes]
  have any : ∀ bytes : Option (List UInt8),
      let out := (bytes.bind fun bs => m.write [.set path (.blob bs)] true).getD m
      out.library = m.library ∧ ∀ here other, m.doc.location? path = some here →
        here.apart other → out.doc.valueAt other = m.doc.valueAt other := by
    intro bytes
    cases bytes with
    | none => exact ⟨rfl, fun _ _ _ _ => rfl⟩
    | some bs =>
      simp only [Option.bind_some]
      cases hw : m.write [.set path (.blob bs)] true with
      | none => exact ⟨rfl, fun _ _ _ _ => rfl⟩
      | some made =>
        constructor
        · simp only [Model.write, Option.map_eq_some_iff] at hw
          obtain ⟨_, _, rfl⟩ := hw
          exact Model.changing_library _ m
        intro here other loc apart
        have hp : Model.Write.place? m.doc (.set path (.blob bs)) = some (here, some (.blob bs)) := by
          simp only [Model.Write.place?, Model.Write.along, loc, Option.bind_some]
          split
          · rfl
          · next hbad => simp [Model.write, Model.Write.places?, Model.Write.place?, Model.Write.along, loc, hbad] at hw
        exact Model.write_apart m made _ true [(here, some (.blob bs))] other hw
          (by simp [Model.Write.places?, hp]) (by simpa using apart)
  obtain ⟨_, ht⟩ := Option.isSome_iff_exists.mp ht
  obtain ⟨v, hv, ht⟩ := Option.bind_eq_some_iff.mp ht
  have hf : m.at? p = some v := Document.find?_of_at? m.doc m.library p v hv
  simp only [Model.writeLine, hf, Option.bind_some, Model.lineWrites, ht, Option.isSome_some, ite_true]
  split
  · exact any none
  · exact any (some text.toUTF8.toList)

/-- Typing in an existing text edits the selected line and leaves every
stored place separate from its bytes untouched. The location can be in
a definition reached by any number of references. -/
theorem typed_text (w : Window) (sel : Selection) (e : Editing) (c : Char)
    (hq : quiet w) (hs : w.m.selection = some sel) (he : sel.editing = some e) (line : e.picker = false)
    (ht : ((w.m.doc.at? sel.path).bind (·.text?)).isSome = true) :
    let doc := (w.step (.text c.toString)).m.doc
    let f := (w.m.typedIn sel e).put c.toString
    (doc.find? w.m.library sel.path).bind (·.text?) = some f.text ∧
      ∀ here other, w.m.doc.location? (sel.path ++ [.key Kinds.bytes]) = some here →
        here.apart other → doc.valueAt other = w.m.doc.valueAt other := by
  dsimp only
  rw [typed_line w sel e c hq hs he line]
  let f := (w.m.typedIn sel e).put c.toString
  let m := w.m
  have written := text_written m sel f ht
  have h := writeLine_effects m sel.path f.text ht
  have lib : (Model.retype m sel f).library = m.library := h.1
  unfold Model.at? at written
  rw [lib] at written
  exact ⟨written, h.2⟩

end Laws
end Progred
