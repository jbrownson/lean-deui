import Deui.Combine
import Deui.Scroll

/-!
A list mapped under a context by a function that keeps what it needs: each
element's result is a function of the context and the element, and each
element has its own kept state. A context edit is given to every element,
and each says what it makes of it; one it doesn't touch says nothing, and
nothing is made for it. An element's own edit goes to that element alone.
What makes it right is the function's own law, for each element.
-/

namespace Deui.Lists

open Deui

section
variable {cc ca cb : EditStructure}

/-- A context edit given to each element: what each makes of it, at its
position counted from `i`, and what each keeps. An element that makes
nothing of it makes no edit. -/
def under.refresh (g : Cached (prod cc (runs ca)) (runs cb)) (d : cc.Edit) :
    Nat → List g.Cache → List (Edit.of (runs cb)) × List g.Cache
  | _, [] => ([], [])
  | i, k :: ks =>
    let made := g.df k (d, [])
    let rest := under.refresh g d (i + 1) ks
    (if made.1.isEmpty then rest.1 else .update i made.1 :: rest.1, made.2 :: rest.2)

/-- One edit of the list, under a context: an element put in is worked out
from nothing, and one edited is given its edit with a context edit that
changes nothing. -/
def under.edit (g : Cached (prod cc (runs ca)) (runs cb)) (c : cc.Value) (idle : cc.Edit) (ks : List g.Cache) :
    Edit.of (runs ca) → List (Edit.of (runs cb)) × List g.Cache
  | .insert i x => ([.insert i (g.f (c, x)).1], insert ks i (g.f (c, x)).2)
  | .delete i => ([.delete i], remove ks i)
  | .update i es =>
    match ks[i]? with
    | .none => ([], ks)
    | .some k =>
      let made := g.df k (idle, es)
      ([.update i made.1], update (latest g.Cache) ks i made.2)

/-- A run of edits of the list. -/
def under.edits (g : Cached (prod cc (runs ca)) (runs cb)) (c : cc.Value) (idle : cc.Edit) :
    List (Edit.of (runs ca)) → List g.Cache → List (Edit.of (runs cb)) × List g.Cache
  | [], ks => ([], ks)
  | e :: es, ks =>
    let made := under.edit g c idle ks e
    let rest := under.edits g c idle es made.2
    (made.1 ++ rest.1, rest.2)

/-- A list mapped under a context by `g`, which keeps what it needs for
each element. `idle c` is a context edit that leaves `c` as it is, and
`quiet c d` says the context edit `d` changes nothing any element reads:
then none is asked. It keeps the context and each element's kept state. -/
def mapUnder (g : Cached (prod cc (runs ca)) (runs cb)) (idle : cc.Value → cc.Edit)
    (quiet : cc.Value → cc.Edit → Bool) :
    Cached (prod cc (runs (editStructure (runs ca)))) (runs (editStructure (runs cb))) where
  Cache := cc.Value × List g.Cache
  f a := (a.2.map fun x => (g.f (a.1, x)).1, (a.1, a.2.map fun x => (g.f (a.1, x)).2))
  df k d :=
    let r := if quiet k.1 d.1 then ([], k.2) else under.refresh g d.1 0 k.2
    let l := under.edits g (cc.apply d.1 k.1) (idle (cc.apply d.1 k.1)) d.2 r.2
    (r.1 ++ l.1, (cc.apply d.1 k.1, l.2))

theorem update_cons_append {ce : EditStructure} (pre : List ce.Value) (x : ce.Value) (xs : List ce.Value)
    (d : ce.Edit) : update ce (pre ++ x :: xs) pre.length d = pre ++ ce.apply d x :: xs := by
  have h := Scrolled.update_append_add ce pre (x :: xs) d 0
  simp only [Nat.add_zero, update] at h
  exact h

/-- An element of a mapped list updated, when the update takes its image
to another element's. -/
theorem update_map_at {ce : EditStructure} {A : Type} (f : A → ce.Value) (xs : List A) (i : Nat) (x x' : A)
    (d : ce.Edit) (hx : xs[i]? = some x) (h : ce.apply d (f x) = f x') :
    update ce (xs.map f) i d = (xs.take i ++ x' :: xs.drop (i + 1)).map f := by
  induction xs generalizing i with
  | nil => simp at hx
  | cons y t ih =>
    cases i with
    | zero =>
      simp at hx
      subst hx
      simp [update, h]
    | succ p =>
      simp at hx
      simp [update, ih p hx]

theorem under_refresh_ok (g : Cached (prod cc (runs ca)) (runs cb)) (hg : g.ok) (c : cc.Value) (d : cc.Edit)
    (ys : List ca.Value) (pre : List cb.Value) :
    (under.refresh g d pre.length (ys.map fun x => (g.f (c, x)).2)).2 =
        ys.map (fun x => (g.f (cc.apply d c, x)).2) ∧
      patch (runs cb) (under.refresh g d pre.length (ys.map fun x => (g.f (c, x)).2)).1
          (pre ++ ys.map fun x => (g.f (c, x)).1) =
        pre ++ ys.map fun x => (g.f (cc.apply d c, x)).1 := by
  induction ys generalizing pre with
  | nil => exact ⟨rfl, rfl⟩
  | cons y ys ih =>
    have e := hg (c, y) (d, [])
    have e1 : run cb (g.df (g.f (c, y)).2 (d, [])).1 (g.f (c, y)).1 = (g.f (cc.apply d c, y)).1 :=
      congrArg Prod.fst e
    have e2 : (g.df (g.f (c, y)).2 (d, [])).2 = (g.f (cc.apply d c, y)).2 := congrArg Prod.snd e
    have hi := ih (pre ++ [(g.f (cc.apply d c, y)).1])
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, List.append_assoc,
      List.cons_append, List.nil_append] at hi
    simp only [List.map_cons, under.refresh]
    refine ⟨by rw [e2, hi.1], ?_⟩
    by_cases hem : (g.df (g.f (c, y)).2 (d, [])).1.isEmpty = true
    · have hn : (g.df (g.f (c, y)).2 (d, [])).1 = [] := List.isEmpty_iff.mp hem
      rw [hn] at e1
      have same : (g.f (c, y)).1 = (g.f (cc.apply d c, y)).1 := e1
      simp only [hem, ite_true]
      rw [same]
      exact hi.2
    · simp only [hem]
      show patch (runs cb) _ (update (runs cb) (pre ++ (g.f (c, y)).1 :: ys.map fun x => (g.f (c, x)).1)
        pre.length (g.df (g.f (c, y)).2 (d, [])).1) = _
      rw [update_cons_append]
      show patch (runs cb) _ (pre ++ run cb (g.df (g.f (c, y)).2 (d, [])).1 (g.f (c, y)).1 :: _) = _
      rw [e1]
      exact hi.2

theorem under_edit_ok (g : Cached (prod cc (runs ca)) (runs cb)) (hg : g.ok) (c : cc.Value) (idle : cc.Edit)
    (hidle : cc.apply idle c = c) (xs : List ca.Value) (e : Edit.of (runs ca)) :
    (under.edit g c idle (xs.map fun x => (g.f (c, x)).2) e).2 =
        (edit (runs ca) e xs).map (fun x => (g.f (c, x)).2) ∧
      patch (runs cb) (under.edit g c idle (xs.map fun x => (g.f (c, x)).2) e).1
          (xs.map fun x => (g.f (c, x)).1) =
        (edit (runs ca) e xs).map fun x => (g.f (c, x)).1 := by
  cases e with
  | insert i x =>
    exact ⟨(map_insert _ xs i x).symm, (map_insert (fun x => (g.f (c, x)).1) xs i x).symm⟩
  | delete i =>
    exact ⟨(map_remove _ xs i).symm, (map_remove (fun x => (g.f (c, x)).1) xs i).symm⟩
  | update i es =>
    cases hx : xs[i]? with
    | none =>
      have hk : (xs.map fun x => (g.f (c, x)).2)[i]? = none := by simp [hx]
      have hp := update_past (ca := runs ca) xs i (length_le_of_getElem?_none (cb := runs ca) xs i hx) es
      simp only [under.edit, hk]
      show _ = (update (runs ca) xs i es).map _ ∧ _ = (update (runs ca) xs i es).map _
      rw [hp]
      exact ⟨rfl, rfl⟩
    | some x =>
      have hk : (xs.map fun x => (g.f (c, x)).2)[i]? = some (g.f (c, x)).2 := by simp [hx]
      have e := hg (c, x) (idle, es)
      have e1 : run cb (g.df (g.f (c, x)).2 (idle, es)).1 (g.f (c, x)).1 = (g.f (c, run ca es x)).1 := by
        have := congrArg Prod.fst e
        simpa [prod, hidle] using this
      have e2 : (g.df (g.f (c, x)).2 (idle, es)).2 = (g.f (c, run ca es x)).2 := by
        have := congrArg Prod.snd e
        simpa [prod, hidle] using this
      have hu := update_take_drop (cb := runs ca) xs i x es hx
      simp only [under.edit, hk]
      show update (latest g.Cache) (xs.map fun x => (g.f (c, x)).2) i _ = (update (runs ca) xs i es).map _ ∧
        update (runs cb) (xs.map fun x => (g.f (c, x)).1) i _ = (update (runs ca) xs i es).map _
      rw [hu]
      exact ⟨update_map_at (ce := latest g.Cache) (fun x => (g.f (c, x)).2) xs i x (run ca es x) _ hx e2,
        update_map_at (ce := runs cb) (fun x => (g.f (c, x)).1) xs i x (run ca es x) _ hx e1⟩

theorem under_edits_ok (g : Cached (prod cc (runs ca)) (runs cb)) (hg : g.ok) (c : cc.Value) (idle : cc.Edit)
    (hidle : cc.apply idle c = c) (es : List (Edit.of (runs ca))) (xs : List ca.Value) :
    (under.edits g c idle es (xs.map fun x => (g.f (c, x)).2)).2 =
        (patch (runs ca) es xs).map (fun x => (g.f (c, x)).2) ∧
      patch (runs cb) (under.edits g c idle es (xs.map fun x => (g.f (c, x)).2)).1
          (xs.map fun x => (g.f (c, x)).1) =
        (patch (runs ca) es xs).map fun x => (g.f (c, x)).1 := by
  induction es generalizing xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons e es ih =>
    obtain ⟨h1, h2⟩ := under_edit_ok g hg c idle hidle xs e
    simp only [under.edits, h1]
    obtain ⟨i1, i2⟩ := ih (edit (runs ca) e xs)
    refine ⟨i1, ?_⟩
    show run (editStructure (runs cb)) (_ ++ _) _ = _
    rw [run_append]
    exact (congrArg (patch (runs cb) _) h2).trans i2

/-- Mapping under a context is right, if the function is, `idle` leaves the
context as it is, and a quiet context edit changes nothing of any element. -/
theorem mapUnder_ok (g : Cached (prod cc (runs ca)) (runs cb)) (idle : cc.Value → cc.Edit)
    (quiet : cc.Value → cc.Edit → Bool) (hg : g.ok) (hidle : ∀ c, cc.apply (idle c) c = c)
    (hquiet : ∀ c d, quiet c d = true → ∀ x, g.f (cc.apply d c, x) = g.f (c, x)) :
    (mapUnder g idle quiet).ok := by
  intro a d
  obtain ⟨c, xs⟩ := a
  obtain ⟨dc, es⟩ := d
  -- What the context edit makes of the elements, asked or not.
  have hr : ∃ r : List (Edit.of (runs cb)) × List g.Cache,
      (if quiet c dc then ([], xs.map fun x => (g.f (c, x)).2)
        else under.refresh g dc 0 (xs.map fun x => (g.f (c, x)).2)) = r ∧
      r.2 = xs.map (fun x => (g.f (cc.apply dc c, x)).2) ∧
      patch (runs cb) r.1 (xs.map fun x => (g.f (c, x)).1) = xs.map fun x => (g.f (cc.apply dc c, x)).1 := by
    by_cases hq : quiet c dc = true
    · have same : ∀ x, g.f (cc.apply dc c, x) = g.f (c, x) := hquiet c dc hq
      refine ⟨([], xs.map fun x => (g.f (c, x)).2), by simp [hq], ?_, ?_⟩
      · exact List.map_congr_left fun x _ => by rw [same x]
      · exact List.map_congr_left fun x _ => by rw [same x]
    · obtain ⟨h2, h1⟩ := under_refresh_ok g hg c dc xs []
      simp only [List.length_nil, List.nil_append] at h1 h2
      exact ⟨_, by simp [hq], h2, h1⟩
  obtain ⟨r, er, h2, h1⟩ := hr
  obtain ⟨l2, l1⟩ := under_edits_ok g hg (cc.apply dc c) (idle (cc.apply dc c)) (hidle _) es xs
  show (run (editStructure (runs cb))
      ((if quiet c dc then ([], xs.map fun x => (g.f (c, x)).2)
          else under.refresh g dc 0 (xs.map fun x => (g.f (c, x)).2)).1 ++
        (under.edits g (cc.apply dc c) (idle (cc.apply dc c)) es
          (if quiet c dc then ([], xs.map fun x => (g.f (c, x)).2)
            else under.refresh g dc 0 (xs.map fun x => (g.f (c, x)).2)).2).1)
      (xs.map fun x => (g.f (c, x)).1),
    (cc.apply dc c, (under.edits g (cc.apply dc c) (idle (cc.apply dc c)) es
      (if quiet c dc then ([], xs.map fun x => (g.f (c, x)).2)
        else under.refresh g dc 0 (xs.map fun x => (g.f (c, x)).2)).2).2)) = _
  rw [er, h2, run_append]
  refine Prod.ext ?_ (Prod.ext rfl l2)
  exact (congrArg (patch (runs cb) _) h1).trans l1

/-! ## Array-backed targeted mapping under a context -/

/-- Deduplicate a list of indices, preserving membership. -/
def dedup : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ xs then dedup xs else x :: dedup xs

theorem mem_dedup {x : Nat} {xs : List Nat} : x ∈ dedup xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedup]
  | cons y ys ih =>
    simp only [dedup]
    split
    · rename_i hy
      rw [ih]
      constructor
      · intro hx; exact List.mem_cons_of_mem y hx
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hy
        · exact hx
    · simp only [List.mem_cons, ih]

theorem nodup_dedup (xs : List Nat) : (dedup xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons y ys ih =>
    simp only [dedup]
    split
    · exact ih
    · rename_i hy
      exact List.nodup_cons.mpr ⟨fun h => hy (mem_dedup.mp h), ih⟩

/-- 0 if two adjacent keys satisfy `adj`, 1 otherwise. -/
def badPair {K : Type} (adj : K → K → Bool) (a b : K) : Nat := if adj a b then 0 else 1

/-- Count of adjacent pairs in a list of keys that fail `adj`. -/
def countBad {K : Type} (adj : K → K → Bool) : List K → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest => badPair adj a b + countBad adj (b :: rest)

theorem countBad_append {K : Type} (adj : K → K → Bool) (as bs : List K) :
    countBad adj (as ++ bs) =
      countBad adj as + countBad adj bs +
        match as.getLast?, bs.head? with
        | some a, some b => badPair adj a b
        | _, _ => 0 := by
  induction as with
  | nil => simp [countBad]
  | cons a as ih =>
    cases as with
    | nil =>
      cases bs with
      | nil => simp [countBad]
      | cons b bs => simp [countBad]; omega
    | cons a2 rest =>
      simp only [List.cons_append, countBad, List.getLast?_cons_cons]
      rw [← List.cons_append, ih]
      omega

/-- O(1) update of `countBad` when inserting `x` at index `i` (clamped to `ks.size`). -/
def badInsert {α K : Type} (key : α → K) (adj : K → K → Bool)
    (ks : Array α) (bad : Nat) (i : Nat) (x : α) : Nat :=
  let idx := min i ks.size
  let left := if idx = 0 then none else ks[idx - 1]?
  let right := ks[idx]?
  let sub := match left, right with
    | some l, some r => badPair adj (key l) (key r)
    | _, _ => 0
  let addL := match left with
    | some l => badPair adj (key l) (key x)
    | none => 0
  let addR := match right with
    | some r => badPair adj (key x) (key r)
    | none => 0
  bad - sub + addL + addR

/-- O(1) update of `countBad` when removing the element at index `i`. -/
def badRemove {α K : Type} (key : α → K) (adj : K → K → Bool)
    (ks : Array α) (bad : Nat) (i : Nat) : Nat :=
  if h : i < ks.size then
    let cur := ks[i]
    let left := if i = 0 then none else ks[i - 1]?
    let right := ks[i + 1]?
    let subL := match left with
      | some l => badPair adj (key l) (key cur)
      | none => 0
    let subR := match right with
      | some r => badPair adj (key cur) (key r)
      | none => 0
    let addLR := match left, right with
      | some l, some r => badPair adj (key l) (key r)
      | _, _ => 0
    bad - subL - subR + addLR
  else bad

/-- O(1) update of `countBad` when replacing the element at index `i` with `x`. -/
def badSet {α K : Type} (key : α → K) (adj : K → K → Bool)
    (ks : Array α) (bad : Nat) (i : Nat) (x : α) : Nat :=
  if h : i < ks.size then
    let cur := ks[i]
    let left := if i = 0 then none else ks[i - 1]?
    let right := ks[i + 1]?
    let subL := match left with
      | some l => badPair adj (key l) (key cur)
      | none => 0
    let subR := match right with
      | some r => badPair adj (key cur) (key r)
      | none => 0
    let addL := match left with
      | some l => badPair adj (key l) (key x)
      | none => 0
    let addR := match right with
      | some r => badPair adj (key x) (key r)
      | none => 0
    bad - subL - subR + addL + addR
  else bad

private theorem getLast?_take_map {α K : Type} (key : α → K) (xs : List α) (idx : Nat) (h : idx ≤ xs.length) :
    ((xs.take idx).map key).getLast? = (if idx = 0 then none else xs[idx - 1]?).map key := by
  cases idx with
  | zero => simp
  | succ k =>
    have hk : k < xs.length := Nat.lt_of_succ_le h
    have htake : (xs.take (k + 1)).length = k + 1 := by simp [Nat.min_eq_left h]
    rw [List.getLast?_eq_getElem?, List.length_map, htake, Nat.add_sub_cancel]
    simp [hk]

private theorem head?_drop_map {α K : Type} (key : α → K) (xs : List α) (idx : Nat) :
    ((xs.drop idx).map key).head? = xs[idx]?.map key := by
  rw [List.head?_eq_getElem?]
  by_cases h : idx < xs.length
  · simp [h]
  · have hge : xs.length ≤ idx := Nat.le_of_not_lt h
    simp [List.drop_eq_nil_of_le hge, List.getElem?_eq_none hge]

theorem badInsert_ok {α K : Type} (key : α → K) (adj : K → K → Bool)
    (ks : Array α) (i : Nat) (x : α) :
    badInsert key adj ks (countBad adj (ks.toList.map key)) i x =
      countBad adj ((insert ks.toList i x).map key) := by
  let xs := ks.toList
  let idx := min i xs.length
  have hle : idx ≤ xs.length := Nat.min_le_right i xs.length
  have hins : insert xs i x = xs.take idx ++ x :: xs.drop idx := by
    have := insert_take_drop xs i x
    rw [this]
    by_cases h : i ≤ xs.length
    · have : idx = i := Nat.min_eq_left h
      rw [this]
    · have hgt : xs.length < i := Nat.lt_of_not_le h
      have hge : xs.length ≤ i := Nat.le_of_lt hgt
      have : idx = xs.length := Nat.min_eq_right hge
      rw [this, List.take_of_length_le hge, List.take_of_length_le (Nat.le_refl _),
        List.drop_of_length_le hge, List.drop_of_length_le (Nat.le_refl _)]
  have hsplit : xs = xs.take idx ++ xs.drop idx := (List.take_append_drop idx xs).symm
  have hbefore := countBad_append adj ((xs.take idx).map key) ((xs.drop idx).map key)
  rw [← List.map_append, ← hsplit] at hbefore
  have hafter := countBad_append adj ((xs.take idx).map key) (key x :: (xs.drop idx).map key)
  have hcons := countBad_append adj [key x] ((xs.drop idx).map key)
  simp only [List.singleton_append, countBad, List.getLast?_singleton, Nat.zero_add] at hcons
  change badInsert key adj ks (countBad adj (xs.map key)) i x = countBad adj ((insert xs i x).map key)
  rw [hins, List.map_append, List.map_cons, hafter, hcons]
  have hL : ((xs.take idx).map key).getLast? = (if idx = 0 then none else ks[idx - 1]?).map key := by
    rw [getLast?_take_map key xs idx hle]; split <;> simp [xs]
  have hR : ((xs.drop idx).map key).head? = ks[idx]?.map key := by
    rw [head?_drop_map key xs idx]; simp [xs]
  simp only [badInsert, List.head?_cons]
  have hmin : min i ks.size = idx := rfl
  rw [hmin, hbefore, hL, hR]
  cases (if idx = 0 then none else ks[idx - 1]?) <;> cases ks[idx]? <;> simp <;> omega

theorem badRemove_ok {α K : Type} (key : α → K) (adj : K → K → Bool)
    (ks : Array α) (i : Nat) :
    badRemove key adj ks (countBad adj (ks.toList.map key)) i =
      countBad adj ((remove ks.toList i).map key) := by
  let xs := ks.toList
  change badRemove key adj ks (countBad adj (xs.map key)) i = countBad adj ((remove xs i).map key)
  simp only [badRemove]
  by_cases hi : i < ks.size
  · simp only [hi, dite_true]
    have hlt : i < xs.length := hi
    have hle : i ≤ xs.length := Nat.le_of_lt hlt
    have hdrop : xs.drop i = xs[i] :: xs.drop (i + 1) := List.drop_eq_getElem_cons hlt
    have hsplit : xs = xs.take i ++ xs[i] :: xs.drop (i + 1) := by
      rw [← hdrop]; exact (List.take_append_drop i xs).symm
    have hrem : remove xs i = xs.take i ++ xs.drop (i + 1) := by
      have : ∀ (ys : List α) (n : Nat), remove ys n = ys.take n ++ (ys.drop n).drop 1 := by
        intro ys; induction ys with
        | nil => intro n; simp [remove]
        | cons y ys ih => intro n; cases n with | zero => rfl | succ n => simp [remove, ih]
      rw [this, hdrop]; rfl
    have hbefore := countBad_append adj ((xs.take i).map key) (key xs[i] :: (xs.drop (i + 1)).map key)
    have hcons := countBad_append adj [key xs[i]] ((xs.drop (i + 1)).map key)
    simp only [List.singleton_append, countBad, List.getLast?_singleton, Nat.zero_add] at hcons
    rw [hcons, List.head?_cons] at hbefore
    have hbefore' : countBad adj (xs.map key) =
        countBad adj ((xs.take i).map key) +
        (countBad adj ((xs.drop (i + 1)).map key) +
          match some (key xs[i]), ((xs.drop (i + 1)).map key).head? with
          | some a, some b => badPair adj a b
          | _, _ => 0) +
        match ((xs.take i).map key).getLast?, some (key xs[i]) with
        | some a, some b => badPair adj a b
        | _, _ => 0 := by
      conv => lhs; rw [hsplit, List.map_append, List.map_cons]
      exact hbefore
    have hafter := countBad_append adj ((xs.take i).map key) ((xs.drop (i + 1)).map key)
    rw [hrem, List.map_append, hafter]
    have hL : ((xs.take i).map key).getLast? = (if i = 0 then none else ks[i - 1]?).map key := by
      rw [getLast?_take_map key xs i hle]; split <;> simp [xs]
    have hR : ((xs.drop (i + 1)).map key).head? = ks[i + 1]?.map key := by
      rw [head?_drop_map key xs (i + 1)]; simp [xs]
    have hcur : ks[i] = xs[i] := rfl
    rw [hbefore', hL, hR, hcur]
    cases (if i = 0 then none else ks[i - 1]?) <;> cases ks[i + 1]? <;> simp <;> omega
  · simp only [hi, dite_false]
    have hge : xs.length ≤ i := Nat.le_of_not_lt hi
    have hrem : remove xs i = xs := by
      have : ∀ (ys : List α) (n : Nat), ys.length ≤ n → remove ys n = ys := by
        intro ys; induction ys with
        | nil => intro n _; rfl
        | cons y ys ih =>
          intro n h
          cases n with
          | zero => simp at h
          | succ n => simp only [remove]; rw [ih n (Nat.le_of_succ_le_succ h)]
      exact this xs i hge
    rw [hrem]

theorem badSet_ok {α K : Type} (key : α → K) (adj : K → K → Bool)
    (ks : Array α) (i : Nat) (x : α) :
    badSet key adj ks (countBad adj (ks.toList.map key)) i x =
      countBad adj ((update (latest α) ks.toList i x).map key) := by
  let xs := ks.toList
  change badSet key adj ks (countBad adj (xs.map key)) i x =
    countBad adj ((update (latest α) xs i x).map key)
  simp only [badSet]
  by_cases hi : i < ks.size
  · simp only [hi, dite_true]
    have hlt : i < xs.length := hi
    have hle : i ≤ xs.length := Nat.le_of_lt hlt
    have hdrop : xs.drop i = xs[i] :: xs.drop (i + 1) := List.drop_eq_getElem_cons hlt
    have hsplit : xs = xs.take i ++ xs[i] :: xs.drop (i + 1) := by
      rw [← hdrop]; exact (List.take_append_drop i xs).symm
    have hupd : update (latest α) xs i x = xs.take i ++ x :: xs.drop (i + 1) := by
      have hx : xs[i]? = some xs[i] := List.getElem?_eq_getElem hlt
      exact update_take_drop (cb := latest α) xs i xs[i] x hx
    have hbefore := countBad_append adj ((xs.take i).map key) (key xs[i] :: (xs.drop (i + 1)).map key)
    have hconsB := countBad_append adj [key xs[i]] ((xs.drop (i + 1)).map key)
    simp only [List.singleton_append, countBad, List.getLast?_singleton, Nat.zero_add] at hconsB
    rw [hconsB, List.head?_cons] at hbefore
    have hbefore' : countBad adj (xs.map key) =
        countBad adj ((xs.take i).map key) +
        (countBad adj ((xs.drop (i + 1)).map key) +
          match some (key xs[i]), ((xs.drop (i + 1)).map key).head? with
          | some a, some b => badPair adj a b
          | _, _ => 0) +
        match ((xs.take i).map key).getLast?, some (key xs[i]) with
        | some a, some b => badPair adj a b
        | _, _ => 0 := by
      conv => lhs; rw [hsplit, List.map_append, List.map_cons]
      exact hbefore
    have hafter := countBad_append adj ((xs.take i).map key) (key x :: (xs.drop (i + 1)).map key)
    have hconsA := countBad_append adj [key x] ((xs.drop (i + 1)).map key)
    simp only [List.singleton_append, countBad, List.getLast?_singleton, Nat.zero_add] at hconsA
    rw [hconsA, List.head?_cons] at hafter
    rw [hupd, List.map_append, List.map_cons, hafter]
    have hL : ((xs.take i).map key).getLast? = (if i = 0 then none else ks[i - 1]?).map key := by
      rw [getLast?_take_map key xs i hle]; split <;> simp [xs]
    have hR : ((xs.drop (i + 1)).map key).head? = ks[i + 1]?.map key := by
      rw [head?_drop_map key xs (i + 1)]; simp [xs]
    have hcur : ks[i] = xs[i] := rfl
    rw [hbefore', hL, hR, hcur]
    cases (if i = 0 then none else ks[i - 1]?) <;> cases ks[i + 1]? <;> simp <;> omega
  · simp only [hi, dite_false]
    have hge : xs.length ≤ i := Nat.le_of_not_lt hi
    rw [update_past (ca := latest α) xs i hge x]

theorem length_update {ce : EditStructure} (xs : List ce.Value) (i : Nat) (d : ce.Edit) :
    (update ce xs i d).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => simp [update, ih]

theorem getElem_update {ce : EditStructure} (xs : List ce.Value) (i : Nat) (d : ce.Edit)
    (j : Nat) (hj : j < (update ce xs i d).length) :
    (update ce xs i d)[j] =
      if j = i then ce.apply d (xs[j]'(by rw [← length_update xs i d]; exact hj))
      else xs[j]'(by rw [← length_update xs i d]; exact hj) := by
  induction xs generalizing i j with
  | nil => simp [update] at hj
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => simp [update]
      | succ j => simp [update]
    | succ i =>
      cases j with
      | zero => simp [update]
      | succ j =>
        simp only [update, List.getElem_cons_succ, Nat.succ.injEq]
        exact ih i j (by simpa [update] using hj)

/-- Refresh only the deduplicated list of indices in `ks`, mutating `ks` in place. -/
def under.refreshAt (g : Cached (prod cc (runs ca)) (runs cb)) (d : cc.Edit) :
    List Nat → Array g.Cache → List (Edit.of (runs cb)) × Array g.Cache
  | [], ks => ([], ks)
  | i :: rest, ks =>
    if h : i < ks.size then
      let made := g.df ks[i] (d, [])
      let ks' := ks.set i made.2 h
      let more := under.refreshAt g d rest ks'
      (if made.1.isEmpty then more.1 else .update i made.1 :: more.1, more.2)
    else
      under.refreshAt g d rest ks

/-- Refresh all elements of `ks` in a single O(N) tail-recursive loop with O(1) stack. -/
def under.refreshAllLoop (g : Cached (prod cc (runs ca)) (runs cb)) (d : cc.Edit)
    (i : Nat) (ks : Array g.Cache) (acc : List (Edit.of (runs cb))) :
    List (Edit.of (runs cb)) × Array g.Cache :=
  if h : i < ks.size then
    let made := g.df ks[i] (d, [])
    let acc' := if made.1.isEmpty then acc else .update i made.1 :: acc
    under.refreshAllLoop g d (i + 1) (ks.set i made.2 h) acc'
  else (acc.reverse, ks)
termination_by ks.size - i

/-- One list edit on an array of caches, maintaining `countBad` in O(1). -/
def under.editArr {K : Type} (g : Cached (prod cc (runs ca)) (runs cb))
    (key : g.Cache → K) (adj : K → K → Bool)
    (c : cc.Value) (idle : cc.Edit) (ks : Array g.Cache) (bad : Nat) :
    Edit.of (runs ca) → List (Edit.of (runs cb)) × Array g.Cache × Nat
  | .insert i x =>
    let made := g.f (c, x)
    let bad' := badInsert key adj ks bad i made.2
    let ks' := if h : i ≤ ks.size then ks.insertIdx i made.2 h else ks.push made.2
    ([.insert i made.1], ks', bad')
  | .delete i =>
    let bad' := badRemove key adj ks bad i
    let ks' := if h : i < ks.size then ks.eraseIdx i h else ks
    ([.delete i], ks', bad')
  | .update i es =>
    if h : i < ks.size then
      let made := g.df ks[i] (idle, es)
      let bad' := badSet key adj ks bad i made.2
      ([.update i made.1], ks.set i made.2 h, bad')
    else ([], ks, bad)

/-- A run of list edits on an array of caches. -/
def under.editsArr {K : Type} (g : Cached (prod cc (runs ca)) (runs cb))
    (key : g.Cache → K) (adj : K → K → Bool)
    (c : cc.Value) (idle : cc.Edit) :
    List (Edit.of (runs ca)) → Array g.Cache → Nat → List (Edit.of (runs cb)) × Array g.Cache × Nat
  | [], ks, bad => ([], ks, bad)
  | e :: es, ks, bad =>
    let made := under.editArr g key adj c idle ks bad e
    let rest := under.editsArr g key adj c idle es made.2.1 made.2.2
    (made.1 ++ rest.1, rest.2)

/-- Array-backed mapping under a context with targeted context refresh:
`targets c dc ks bad` may return `some idxs` containing every index whose
element could be affected by `dc`, refreshing only those indices in O(|idxs|).
`bad` tracks `countBad adj (ks.toList.map key)` in O(1) per list edit so
`targets` can safely rely on structural ordering (e.g., binary search). -/
def mapUnderAt {K : Type} (g : Cached (prod cc (runs ca)) (runs cb))
    (idle : cc.Value → cc.Edit) (quiet : cc.Value → cc.Edit → Bool)
    (key : g.Cache → K) (adj : K → K → Bool)
    (targets : cc.Value → cc.Edit → Array g.Cache → Nat → Option (List Nat)) :
    Cached (prod cc (runs (editStructure (runs ca)))) (runs (editStructure (runs cb))) where
  Cache := cc.Value × Array g.Cache × Nat
  f a :=
    let ks := (a.2.map fun x => (g.f (a.1, x)).2).toArray
    (a.2.map fun x => (g.f (a.1, x)).1, (a.1, ks, countBad adj (ks.toList.map key)))
  df k d :=
    let r :=
      if quiet k.1 d.1 then ([], k.2.1)
      else
        match targets k.1 d.1 k.2.1 k.2.2 with
        | some idxs => under.refreshAt g d.1 (dedup idxs) k.2.1
        | none => under.refreshAllLoop g d.1 0 k.2.1 []
    let c' := cc.apply d.1 k.1
    let l := under.editsArr g key adj c' (idle c') d.2 r.2 k.2.2
    (r.1 ++ l.1, (c', l.2))

private theorem under_refreshAt_ok (g : Cached (prod cc (runs ca)) (runs cb)) (hg : g.ok)
    (c : cc.Value) (d : cc.Edit) (xs : List ca.Value)
    (idxs done : List Nat) (hnd : idxs.Nodup) (hdisj : ∀ i ∈ idxs, i ∉ done)
    (hmiss : ∀ (j : Nat) (hj : j < xs.length), j ∉ done → j ∉ idxs → g.f (cc.apply d c, xs[j]) = g.f (c, xs[j]))
    (ks : Array g.Cache) (hks_len : ks.size = xs.length)
    (hks : ∀ (j : Nat) (hj : j < xs.length),
      ks[j]'(hks_len ▸ hj) = if j ∈ done then (g.f (cc.apply d c, xs[j])).2 else (g.f (c, xs[j])).2)
    (out : List cb.Value) (hout_len : out.length = xs.length)
    (hout : ∀ (j : Nat) (hj : j < xs.length),
      out[j]'(hout_len ▸ hj) = if j ∈ done then (g.f (cc.apply d c, xs[j])).1 else (g.f (c, xs[j])).1) :
    (under.refreshAt g d idxs ks).2.toList = xs.map (fun x => (g.f (cc.apply d c, x)).2) ∧
      patch (runs cb) (under.refreshAt g d idxs ks).1 out = xs.map (fun x => (g.f (cc.apply d c, x)).1) := by
  induction idxs generalizing done ks out with
  | nil =>
    simp only [under.refreshAt]
    constructor
    · refine List.ext_getElem (by simp [hks_len]) fun j hj1 hj2 => ?_
      have hj : j < xs.length := by simpa using hj2
      have h1 := hks j hj
      simp only [Array.getElem_toList, List.getElem_map]
      rw [h1]
      split
      · rfl
      · rename_i hnot
        exact congrArg Prod.snd (hmiss j hj hnot (by simp)).symm
    · refine List.ext_getElem (by change out.length = _; simp [hout_len]) fun j hj1 hj2 => ?_
      have hj : j < xs.length := by simpa using hj2
      have h1 := hout j hj
      simp only [List.getElem_map]
      change out[j]'(hout_len ▸ hj) = _
      rw [h1]
      split
      · rfl
      · rename_i hnot
        exact congrArg Prod.fst (hmiss j hj hnot (by simp)).symm
  | cons i rest ih =>
    obtain ⟨hni, hnd_rest⟩ := List.nodup_cons.mp hnd
    simp only [under.refreshAt]
    by_cases hi : i < ks.size
    · simp only [hi, dite_true]
      have hi_xs : i < xs.length := hks_len ▸ hi
      have hnot_done : i ∉ done := hdisj i (List.mem_cons_self ..)
      have hki : ks[i]'hi = (g.f (c, xs[i])).2 := by
        simpa [hnot_done] using hks i hi_xs
      have hoi : out[i]'(hout_len ▸ hi_xs) = (g.f (c, xs[i])).1 := by
        simpa [hnot_done] using hout i hi_xs
      have law := hg (c, xs[i]) (d, [])
      have e1 : run cb (g.df (g.f (c, xs[i])).2 (d, [])).1 (g.f (c, xs[i])).1 = (g.f (cc.apply d c, xs[i])).1 :=
        congrArg Prod.fst law
      have e2 : (g.df (g.f (c, xs[i])).2 (d, [])).2 = (g.f (cc.apply d c, xs[i])).2 :=
        congrArg Prod.snd law
      let made := g.df ks[i] (d, [])
      have hmade1 : run cb made.1 (g.f (c, xs[i])).1 = (g.f (cc.apply d c, xs[i])).1 := by
        simpa [made, hki] using e1
      have hmade2 : made.2 = (g.f (cc.apply d c, xs[i])).2 := by
        simpa [made, hki] using e2
      let ks' := ks.set i made.2 hi
      have hks'_len : ks'.size = xs.length := by simp [ks', hks_len]
      have hks' : ∀ (j : Nat) (hj : j < xs.length),
          ks'[j]'(hks'_len ▸ hj) = if j ∈ i :: done then (g.f (cc.apply d c, xs[j])).2 else (g.f (c, xs[j])).2 := by
        intro j hj
        by_cases hji : j = i
        · subst hji
          simp [ks', hmade2]
        · have hj1 : ks'[j]'(hks'_len ▸ hj) = ks[j]'(hks_len ▸ hj) :=
            Array.getElem_set_ne hi (hks_len ▸ hj) (Ne.symm hji)
          rw [hj1, hks j hj]
          simp [hji]
      let out' := update (runs cb) out i made.1
      have hout'_len : out'.length = xs.length := by simp [out', length_update, hout_len]
      have hout' : ∀ (j : Nat) (hj : j < xs.length),
          out'[j]'(hout'_len ▸ hj) = if j ∈ i :: done then (g.f (cc.apply d c, xs[j])).1 else (g.f (c, xs[j])).1 := by
        intro j hj
        change (update (runs cb) out i made.1)[j]'(hout'_len ▸ hj) = _
        rw [getElem_update]
        by_cases hji : j = i
        · subst hji
          simp only [ite_true, List.mem_cons_self]
          exact (congrArg (run cb made.1) hoi).trans hmade1
        · simp only [hji, ite_false, List.mem_cons, false_or]
          exact hout j hj
      have hdisj' : ∀ j ∈ rest, j ∉ i :: done := fun j hj hmem => by
        rcases List.mem_cons.mp hmem with rfl | hd
        · exact hni hj
        · exact hdisj j (List.mem_cons_of_mem i hj) hd
      have hmiss' : ∀ (j : Nat) (hj : j < xs.length), j ∉ i :: done → j ∉ rest →
          g.f (cc.apply d c, xs[j]) = g.f (c, xs[j]) := fun j hj hd hr =>
        hmiss j hj (fun h => hd (List.mem_cons_of_mem i h))
          (fun h => by rcases List.mem_cons.mp h with rfl | hr'; exact hd (List.mem_cons_self ..); exact hr hr')
      obtain ⟨ih_ks, ih_out⟩ := ih (i :: done) hnd_rest hdisj' hmiss' ks' hks'_len hks' out' hout'_len hout'
      refine ⟨ih_ks, ?_⟩
      by_cases hem : made.1.isEmpty = true
      · have hnil : made.1 = [] := List.isEmpty_iff.mp hem
        have hout_eq : out' = out := by
          refine List.ext_getElem (by rw [hout'_len, hout_len]) fun j hj1 hj2 => ?_
          change (update (runs cb) out i made.1)[j]'hj1 = _
          rw [getElem_update]
          split
          · change run cb made.1 out[j] = out[j]
            rw [hnil]; rfl
          · rfl
        show patch (runs cb) (if made.1.isEmpty then _ else _) out = _
        rw [ite_eq_left hem, ← hout_eq]
        exact ih_out
      · show patch (runs cb) (if made.1.isEmpty then _ else _) out = _
        rw [ite_eq_right hem]
        exact ih_out
    · simp only [hi, dite_false]
      have hi_ge : xs.length ≤ i := hks_len ▸ Nat.le_of_not_lt hi
      exact ih done hnd_rest (fun j hj => hdisj j (List.mem_cons_of_mem i hj))
        (fun j hj hd hr => hmiss j hj hd (fun h => by
          rcases List.mem_cons.mp h with rfl | hr'
          · exact Nat.not_lt_of_ge hi_ge hj
          · exact hr hr'))
        ks hks_len hks out hout_len hout

private theorem under_refreshAllLoop_ok (g : Cached (prod cc (runs ca)) (runs cb)) (hg : g.ok)
    (c : cc.Value) (d : cc.Edit) (xs : List ca.Value)
    (i : Nat) (hi_le : i ≤ xs.length)
    (ks : Array g.Cache) (hks_len : ks.size = xs.length)
    (hks : ∀ (j : Nat) (hj : j < xs.length),
      ks[j]'(hks_len ▸ hj) = if j < i then (g.f (cc.apply d c, xs[j])).2 else (g.f (c, xs[j])).2)
    (acc : List (Edit.of (runs cb)))
    (hacc_len : (patch (runs cb) acc.reverse (xs.map fun x => (g.f (c, x)).1)).length = xs.length)
    (hacc : ∀ (j : Nat) (hj : j < xs.length),
      (patch (runs cb) acc.reverse (xs.map fun x => (g.f (c, x)).1))[j]'(hacc_len ▸ hj) =
        if j < i then (g.f (cc.apply d c, xs[j])).1 else (g.f (c, xs[j])).1) :
    (under.refreshAllLoop g d i ks acc).2.toList = xs.map (fun x => (g.f (cc.apply d c, x)).2) ∧
      patch (runs cb) (under.refreshAllLoop g d i ks acc).1 (xs.map fun x => (g.f (c, x)).1) =
        xs.map (fun x => (g.f (cc.apply d c, x)).1) := by
  unfold under.refreshAllLoop
  by_cases hi : i < ks.size
  · simp only [hi, dite_true]
    have hi_xs : i < xs.length := hks_len ▸ hi
    have hki : ks[i]'hi = (g.f (c, xs[i])).2 := by
      simpa [Nat.lt_irrefl] using hks i hi_xs
    have law := hg (c, xs[i]) (d, [])
    have e1 : run cb (g.df (g.f (c, xs[i])).2 (d, [])).1 (g.f (c, xs[i])).1 = (g.f (cc.apply d c, xs[i])).1 :=
      congrArg Prod.fst law
    have e2 : (g.df (g.f (c, xs[i])).2 (d, [])).2 = (g.f (cc.apply d c, xs[i])).2 :=
      congrArg Prod.snd law
    let made := g.df ks[i] (d, [])
    have hmade1 : run cb made.1 (g.f (c, xs[i])).1 = (g.f (cc.apply d c, xs[i])).1 := by
      simpa [made, hki] using e1
    have hmade2 : made.2 = (g.f (cc.apply d c, xs[i])).2 := by
      simpa [made, hki] using e2
    let ks' := ks.set i made.2 hi
    have hks'_len : ks'.size = xs.length := by simp [ks', hks_len]
    have hks' : ∀ (j : Nat) (hj : j < xs.length),
        ks'[j]'(hks'_len ▸ hj) = if j < i + 1 then (g.f (cc.apply d c, xs[j])).2 else (g.f (c, xs[j])).2 := by
      intro j hj
      by_cases hji : j = i
      · subst hji; simp [ks', hmade2]
      · have hj1 : ks'[j]'(hks'_len ▸ hj) = ks[j]'(hks_len ▸ hj) :=
          Array.getElem_set_ne hi (hks_len ▸ hj) (Ne.symm hji)
        rw [hj1, hks j hj]
        have : (j < i + 1) ↔ (j < i) := by omega
        simp [this]
    let acc' := if made.1.isEmpty then acc else .update i made.1 :: acc
    let out0 := patch (runs cb) acc.reverse (xs.map fun x => (g.f (c, x)).1)
    have hout' : patch (runs cb) acc'.reverse (xs.map fun x => (g.f (c, x)).1) =
        update (runs cb) out0 i made.1 := by
      by_cases hem : made.1.isEmpty = true
      · have hnil : made.1 = [] := List.isEmpty_iff.mp hem
        have hacc'_eq : acc' = acc := ite_eq_left hem
        rw [hacc'_eq]
        refine List.ext_getElem (by rw [length_update]) fun j hj1 hj2 => ?_
        rw [getElem_update]
        split
        · change out0[j] = run cb made.1 out0[j]
          rw [hnil]; rfl
        · rfl
      · have hacc'_eq : acc' = .update i made.1 :: acc := ite_eq_right hem
        rw [hacc'_eq, List.reverse_cons]
        show run (editStructure (runs cb)) (acc.reverse ++ [.update i made.1]) _ = _
        rw [run_append]
        rfl
    have hacc'_len : (patch (runs cb) acc'.reverse (xs.map fun x => (g.f (c, x)).1)).length = xs.length := by
      rw [hout', length_update, hacc_len]
    have hacc' : ∀ (j : Nat) (hj : j < xs.length),
        (patch (runs cb) acc'.reverse (xs.map fun x => (g.f (c, x)).1))[j]'(hacc'_len ▸ hj) =
          if j < i + 1 then (g.f (cc.apply d c, xs[j])).1 else (g.f (c, xs[j])).1 := by
      intro j hj
      have hj' : j < (update (runs cb) out0 i made.1).length := by rw [length_update, hacc_len]; exact hj
      have heq : (patch (runs cb) acc'.reverse (xs.map fun x => (g.f (c, x)).1))[j]'(hacc'_len ▸ hj) =
          (update (runs cb) out0 i made.1)[j]'hj' := by congr 1
      rw [heq, getElem_update]
      by_cases hji : j = i
      · subst hji
        simp only [ite_true, Nat.lt_succ_self]
        have hi0 : out0[j]'(hacc_len ▸ hj) = (g.f (c, xs[j])).1 := by simpa [Nat.lt_irrefl] using hacc j hj
        exact (congrArg (run cb made.1) hi0).trans hmade1
      · simp only [hji, ite_false]
        have : (j < i + 1) ↔ (j < i) := by omega
        simpa [this] using hacc j hj
    exact under_refreshAllLoop_ok g hg c d xs (i + 1) hi_xs ks' hks'_len hks' acc' hacc'_len hacc'
  · simp only [hi, dite_false]
    have hi_eq : i = xs.length := Nat.le_antisymm hi_le (hks_len ▸ Nat.le_of_not_lt hi)
    constructor
    · refine List.ext_getElem (by simp [hks_len]) fun j hj1 hj2 => ?_
      have hj : j < xs.length := by simpa using hj2
      simp only [Array.getElem_toList, List.getElem_map]
      simpa [hi_eq, hj] using hks j hj
    · refine List.ext_getElem (by simp [hacc_len]) fun j hj1 hj2 => ?_
      have hj : j < xs.length := by simpa using hj2
      simp only [List.getElem_map]
      simpa [hi_eq, hj] using hacc j hj
termination_by xs.length - i

private theorem list_insertIdx_eq_insert {α : Type} (ys : List α) (i : Nat) (x : α) (h : i ≤ ys.length) :
    ys.insertIdx i x = insert ys i x := by
  induction ys generalizing i with
  | nil =>
    cases i with
    | zero => rfl
    | succ i => simp at h
  | cons y ys ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.insertIdx_succ_cons]
      exact congrArg (y :: ·) (ih i (Nat.le_of_succ_le_succ h))

private theorem list_set_eq_update_latest {α : Type} (ys : List α) (i : Nat) (x : α) :
    ys.set i x = update (latest α) ys i x := by
  induction ys generalizing i with
  | nil => rfl
  | cons y ys ih =>
    cases i with
    | zero => rfl
    | succ i => exact congrArg (y :: ·) (ih i)

private theorem under_editArr_ok {K : Type} (g : Cached (prod cc (runs ca)) (runs cb)) (hg : g.ok)
    (key : g.Cache → K) (adj : K → K → Bool)
    (c : cc.Value) (idle : cc.Edit) (hidle : cc.apply idle c = c)
    (xs : List ca.Value) (e : Edit.of (runs ca)) :
    let ks := (xs.map fun x => (g.f (c, x)).2).toArray
    let res := under.editArr g key adj c idle ks (countBad adj (ks.toList.map key)) e
    res.2.1.toList = (edit (runs ca) e xs).map (fun x => (g.f (c, x)).2) ∧
      res.2.2 = countBad adj (res.2.1.toList.map key) ∧
      patch (runs cb) res.1 (xs.map fun x => (g.f (c, x)).1) =
        (edit (runs ca) e xs).map fun x => (g.f (c, x)).1 := by
  intro ks
  have hks_list : ks.toList = xs.map fun x => (g.f (c, x)).2 := by simp [ks]
  cases e with
  | insert i x =>
    simp only [under.editArr]
    have hlist : (if h : i ≤ ks.size then ks.insertIdx i (g.f (c, x)).2 h else ks.push (g.f (c, x)).2).toList =
        insert ks.toList i (g.f (c, x)).2 := by
      by_cases h : i ≤ ks.size
      · simp only [h, dite_true, Array.toList_insertIdx]
        exact list_insertIdx_eq_insert ks.toList i _ h
      · simp only [h, dite_false, Array.toList_push, insert_take_drop]
        have hge : ks.toList.length ≤ i := Nat.le_of_lt (Nat.lt_of_not_le h)
        rw [List.take_of_length_le hge, List.drop_of_length_le hge]
    refine ⟨?_, ?_, (map_insert (fun x => (g.f (c, x)).1) xs i x).symm⟩
    · rw [hlist, hks_list]
      exact (map_insert (fun x => (g.f (c, x)).2) xs i x).symm
    · rw [hlist]
      exact badInsert_ok key adj ks i (g.f (c, x)).2
  | delete i =>
    simp only [under.editArr]
    have hlist : (if h : i < ks.size then ks.eraseIdx i h else ks).toList = remove ks.toList i := by
      have hrem : ∀ (ys : List g.Cache) (n : Nat), remove ys n = ys.eraseIdx n := by
        intro ys; induction ys with
        | nil => intro n; rfl
        | cons y ys ih => intro n; cases n with | zero => rfl | succ n => simp [remove, ih]
      by_cases h : i < ks.size
      · simp only [h, dite_true, Array.toList_eraseIdx, hrem]
      · simp only [h, dite_false, hrem]
        exact (List.eraseIdx_of_length_le (Nat.le_of_not_lt h)).symm
    refine ⟨?_, ?_, (map_remove (fun x => (g.f (c, x)).1) xs i).symm⟩
    · rw [hlist, hks_list]
      exact (map_remove (fun x => (g.f (c, x)).2) xs i).symm
    · rw [hlist]
      exact badRemove_ok key adj ks i
  | update i es =>
    simp only [under.editArr]
    by_cases h : i < ks.size
    · simp only [h, dite_true]
      have hi : i < xs.length := by simpa [ks] using h
      have hx : xs[i]? = some xs[i] := List.getElem?_eq_getElem hi
      have hki : ks[i]'h = (g.f (c, xs[i])).2 := by simp [ks]
      have law := hg (c, xs[i]) (idle, es)
      have e1 : run cb (g.df (g.f (c, xs[i])).2 (idle, es)).1 (g.f (c, xs[i])).1 = (g.f (c, run ca es xs[i])).1 := by
        have := congrArg Prod.fst law; simpa [prod, hidle] using this
      have e2 : (g.df (g.f (c, xs[i])).2 (idle, es)).2 = (g.f (c, run ca es xs[i])).2 := by
        have := congrArg Prod.snd law; simpa [prod, hidle] using this
      have hset : (ks.set i (g.df ks[i] (idle, es)).2 h).toList =
          update (latest g.Cache) ks.toList i (g.df ks[i] (idle, es)).2 := by
        rw [Array.toList_set]
        exact list_set_eq_update_latest ks.toList i _
      have hu := update_take_drop (cb := runs ca) xs i xs[i] es hx
      refine ⟨?_, ?_, ?_⟩
      · rw [hset, hks_list]
        show update (latest g.Cache) (xs.map fun x => (g.f (c, x)).2) i _ = (update (runs ca) xs i es).map _
        rw [hu, hki]
        exact update_map_at (ce := latest g.Cache) (fun x => (g.f (c, x)).2) xs i xs[i] (run ca es xs[i]) _ hx e2
      · rw [hset]
        exact badSet_ok key adj ks i (g.df ks[i] (idle, es)).2
      · show update (runs cb) (xs.map fun x => (g.f (c, x)).1) i _ = (update (runs ca) xs i es).map _
        rw [hu, hki]
        exact update_map_at (ce := runs cb) (fun x => (g.f (c, x)).1) xs i xs[i] (run ca es xs[i]) _ hx e1
    · simp only [h, dite_false]
      have hge : xs.length ≤ i := by simpa [ks] using Nat.le_of_not_lt h
      have hp := update_past (ca := runs ca) xs i hge es
      show ks.toList = (update (runs ca) xs i es).map _ ∧ _ ∧ _ = (update (runs ca) xs i es).map _
      rw [hp]
      exact ⟨hks_list, trivial, rfl⟩

private theorem under_editsArr_ok {K : Type} (g : Cached (prod cc (runs ca)) (runs cb)) (hg : g.ok)
    (key : g.Cache → K) (adj : K → K → Bool)
    (c : cc.Value) (idle : cc.Edit) (hidle : cc.apply idle c = c)
    (es : List (Edit.of (runs ca))) (xs : List ca.Value) :
    let ks := (xs.map fun x => (g.f (c, x)).2).toArray
    let res := under.editsArr g key adj c idle es ks (countBad adj (ks.toList.map key))
    res.2.1.toList = (patch (runs ca) es xs).map (fun x => (g.f (c, x)).2) ∧
      res.2.2 = countBad adj (res.2.1.toList.map key) ∧
      patch (runs cb) res.1 (xs.map fun x => (g.f (c, x)).1) =
        (patch (runs ca) es xs).map fun x => (g.f (c, x)).1 := by
  induction es generalizing xs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons e es ih =>
    dsimp only
    obtain ⟨h1, h2, h3⟩ := under_editArr_ok g hg key adj c idle hidle xs e
    simp only [under.editsArr]
    have hks' : (under.editArr g key adj c idle (xs.map fun x => (g.f (c, x)).2).toArray
        (countBad adj ((xs.map fun x => (g.f (c, x)).2).toArray.toList.map key)) e).2.1 =
        ((edit (runs ca) e xs).map fun x => (g.f (c, x)).2).toArray := by
      exact Array.ext' (by simpa using h1)
    have hbad' : (under.editArr g key adj c idle (xs.map fun x => (g.f (c, x)).2).toArray
        (countBad adj ((xs.map fun x => (g.f (c, x)).2).toArray.toList.map key)) e).2.2 =
        countBad adj (((edit (runs ca) e xs).map fun x => (g.f (c, x)).2).toArray.toList.map key) := by
      rw [h2, hks']
    rw [hks', hbad']
    obtain ⟨i1, i2, i3⟩ := ih (edit (runs ca) e xs)
    refine ⟨i1, i2, ?_⟩
    show run (editStructure (runs cb)) (_ ++ _) _ = _
    rw [run_append]
    exact (congrArg (patch (runs cb) _) h3).trans i3

/-- `mapUnderAt` is sound if `g` is sound, `idle` is a no-op, `quiet` implies
no element changes, `key` depends only on the element (not the context), and
whenever `targets` returns `some idxs`, every index not in `idxs` is unaffected
by the context edit. -/
theorem mapUnderAt_ok {K : Type} (g : Cached (prod cc (runs ca)) (runs cb))
    (idle : cc.Value → cc.Edit) (quiet : cc.Value → cc.Edit → Bool)
    (key : g.Cache → K) (adj : K → K → Bool)
    (targets : cc.Value → cc.Edit → Array g.Cache → Nat → Option (List Nat))
    (hg : g.ok) (hidle : ∀ c, cc.apply (idle c) c = c)
    (hquiet : ∀ c d, quiet c d = true → ∀ x, g.f (cc.apply d c, x) = g.f (c, x))
    (hkey : ∀ c c' x, key (g.f (c', x)).2 = key (g.f (c, x)).2)
    (htargets : ∀ c d (xs : List ca.Value) (idxs : List Nat),
      let ks := (xs.map fun x => (g.f (c, x)).2).toArray
      targets c d ks (countBad adj (ks.toList.map key)) = some idxs →
      ∀ (i : Nat) (hi : i < xs.length), i ∉ idxs → g.f (cc.apply d c, xs[i]) = g.f (c, xs[i])) :
    (mapUnderAt g idle quiet key adj targets).ok := by
  intro a d
  obtain ⟨c, xs⟩ := a
  obtain ⟨dc, es⟩ := d
  let ks0 := (xs.map fun x => (g.f (c, x)).2).toArray
  let bad0 := countBad adj (ks0.toList.map key)
  let ks1 := (xs.map fun x => (g.f (cc.apply dc c, x)).2).toArray
  have hbad_eq : bad0 = countBad adj (ks1.toList.map key) := by
    change countBad adj ((xs.map fun x => (g.f (c, x)).2).map key) =
      countBad adj ((xs.map fun x => (g.f (cc.apply dc c, x)).2).map key)
    rw [List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun x _ => (hkey c (cc.apply dc c) x).symm
  let r :=
    if quiet c dc then ([], ks0)
    else
      match targets c dc ks0 bad0 with
      | some idxs => under.refreshAt g dc (dedup idxs) ks0
      | none => under.refreshAllLoop g dc 0 ks0 []
  have hr : r.2 = ks1 ∧
      patch (runs cb) r.1 (xs.map fun x => (g.f (c, x)).1) = xs.map fun x => (g.f (cc.apply dc c, x)).1 := by
    simp only [r]
    by_cases hq : quiet c dc = true
    · simp only [hq, ite_true]
      have same := hquiet c dc hq
      refine ⟨Array.ext' (by simp [ks0, ks1]; exact fun x _ => congrArg Prod.snd (same x).symm),
        List.map_congr_left fun x _ => by rw [same x]⟩
    · simp only [hq]
      cases ht : targets c dc ks0 bad0 with
      | some idxs =>
        obtain ⟨h1, h2⟩ := under_refreshAt_ok g hg c dc xs (dedup idxs) [] (nodup_dedup idxs)
          (fun _ _ => List.not_mem_nil)
          (fun j hj _ hni => htargets c dc xs idxs ht j hj (fun h => hni (mem_dedup.mpr h)))
          ks0 (by simp [ks0]) (fun j hj => by simp [ks0])
          (xs.map fun x => (g.f (c, x)).1) (by simp) (fun j hj => by simp)
        exact ⟨Array.ext' (by simpa [ks1] using h1), h2⟩
      | none =>
        obtain ⟨h1, h2⟩ := under_refreshAllLoop_ok g hg c dc xs 0 (Nat.zero_le _)
          ks0 (by simp [ks0]) (fun j hj => by simp [ks0])
          [] (by change (xs.map fun x => (g.f (c, x)).1).length = _; simp)
          (fun j hj => by change (xs.map fun x => (g.f (c, x)).1)[j]'(by simp [hj]) = _; simp)
        exact ⟨Array.ext' (by simpa [ks1] using h1), h2⟩
  obtain ⟨hr_ks, hr_out⟩ := hr
  obtain ⟨l1, l2, l3⟩ := under_editsArr_ok g hg key adj (cc.apply dc c) (idle (cc.apply dc c)) (hidle _) es xs
  show (run (editStructure (runs cb)) (r.1 ++ (under.editsArr g key adj (cc.apply dc c) (idle (cc.apply dc c)) es r.2 bad0).1)
      (xs.map fun x => (g.f (c, x)).1),
    (cc.apply dc c, (under.editsArr g key adj (cc.apply dc c) (idle (cc.apply dc c)) es r.2 bad0).2)) = _
  rw [hr_ks, hbad_eq, run_append]
  have hks_final : (under.editsArr g key adj (cc.apply dc c) (idle (cc.apply dc c)) es ks1
      (countBad adj (ks1.toList.map key))).2.1 =
      ((patch (runs ca) es xs).map fun x => (g.f (cc.apply dc c, x)).2).toArray :=
    Array.ext' (by simpa [ks1] using l1)
  have hbad_final : (under.editsArr g key adj (cc.apply dc c) (idle (cc.apply dc c)) es ks1
      (countBad adj (ks1.toList.map key))).2.2 =
      countBad adj (((patch (runs ca) es xs).map fun x => (g.f (cc.apply dc c, x)).2).toArray.toList.map key) := by
    rw [← hks_final]
    simpa [ks1] using l2
  refine Prod.ext ((congrArg (patch (runs cb) _) hr_out).trans l3)
    (Prod.ext rfl (Prod.ext hks_final hbad_final))

/-! ## Context-passed `UnderCached` with 64-entry chunked bloom masks -/

/-- An incremental function of `(c : cc.Value, x : ca.Value)` whose derivative
receives the current context `c` from its caller, so per-element caches do not
need to duplicate shared context (such as a global definition table). -/
structure UnderCached (cc ca cb : EditStructure) where
  Cache : Type
  f : cc.Value × ca.Value → cb.Value × Cache
  df : cc.Value → Cache → cc.Edit × ca.Edit → cb.Edit × Cache

def UnderCached.ok (g : UnderCached cc ca cb) : Prop :=
  ∀ (c : cc.Value) (x : ca.Value) (dc : cc.Edit) (dx : ca.Edit),
    let made := g.df c (g.f (c, x)).2 (dc, dx)
    (cb.apply made.1 (g.f (c, x)).1, made.2) = g.f (cc.apply dc c, ca.apply dx x)

/-- Bitwise OR of `mask ks[j]` over `j ∈ [lo, min hi ks.size)`. -/
def blockOrRange {α : Type} (mask : α → Nat) (ks : Array α) (lo hi : Nat) (acc : Nat) : Nat :=
  if h : lo < hi ∧ lo < ks.size then
    blockOrRange mask ks (lo + 1) hi (acc ||| mask ks[lo])
  else acc
termination_by hi - lo

/-- Bitwise OR of `mask ks[j]` for the 64-entry block `b`. -/
def blockMask {α : Type} (mask : α → Nat) (ks : Array α) (b : Nat) : Nat :=
  blockOrRange mask ks (b * 64) ((b + 1) * 64) 0

/-- Array of 64-entry block OR-masks covering `ks`. -/
def allBlocks {α : Type} (mask : α → Nat) (ks : Array α) : Array Nat :=
  Array.ofFn fun (b : Fin ((ks.size + 63) / 64)) => blockMask mask ks b.val

/-- O(1) block-mask update after setting index `i` of `ks` (0 work when mask is unchanged). -/
def updateBlock {α : Type} (mask : α → Nat) (ks : Array α) (blocks : Array Nat)
    (i : Nat) (oldM newM : Nat) : Array Nat :=
  if oldM == newM then blocks
  else
    let b := i / 64
    if hb : b < blocks.size then blocks.set b (blockMask mask ks b) hb else blocks

theorem blockOrRange_congr {α : Type} (mask : α → Nat) (ks1 ks2 : Array α) (hsz : ks1.size = ks2.size)
    (lo hi : Nat) (acc : Nat)
    (heq : ∀ (j : Nat) (h1 : j < ks1.size), lo ≤ j → j < hi → mask ks1[j] = mask (ks2[j]'(hsz ▸ h1))) :
    blockOrRange mask ks1 lo hi acc = blockOrRange mask ks2 lo hi acc := by
  unfold blockOrRange
  by_cases h : lo < hi ∧ lo < ks1.size
  · have h2 : lo < hi ∧ lo < ks2.size := ⟨h.1, hsz ▸ h.2⟩
    rw [dite_eq_left h, dite_eq_left h2, heq lo h.2 (Nat.le_refl _) h.1]
    exact blockOrRange_congr mask ks1 ks2 hsz (lo + 1) hi _ fun j hj hlo hhi =>
      heq j hj (Nat.le_of_succ_le hlo) hhi
  · have h2 : ¬(lo < hi ∧ lo < ks2.size) := fun ⟨h1, h2⟩ => h ⟨h1, hsz ▸ h2⟩
    rw [dite_eq_right h, dite_eq_right h2]
termination_by hi - lo

theorem blockOrRange_miss {α : Type} (mask : α → Nat) (ks : Array α) (lo hi acc w : Nat)
    (h : (blockOrRange mask ks lo hi acc &&& w) = 0) :
    (acc &&& w) = 0 ∧ ∀ (j : Nat) (hj : j < ks.size), lo ≤ j → j < hi → (mask ks[j] &&& w) = 0 := by
  unfold blockOrRange at h
  by_cases hlt : lo < hi ∧ lo < ks.size
  · rw [dite_eq_left hlt] at h
    obtain ⟨hacc, hrest⟩ := blockOrRange_miss mask ks (lo + 1) hi (acc ||| mask ks[lo]) w h
    rw [Nat.and_or_distrib_right, Nat.or_eq_zero_iff] at hacc
    refine ⟨hacc.1, fun j hj hlo hhi => ?_⟩
    by_cases heq : j = lo
    · subst heq; exact hacc.2
    · exact hrest j hj (by omega) hhi
  · rw [dite_eq_right hlt] at h
    refine ⟨h, fun j hj hlo hhi => ?_⟩
    exfalso; exact hlt ⟨by omega, by omega⟩
termination_by hi - lo

/-- If block `i / 64` has no overlap with `w`, then `mask ks[i]` has no overlap with `w`. -/
theorem allBlocks_miss {α : Type} (mask : α → Nat) (ks : Array α) (i w : Nat) (hi : i < ks.size)
    (hb : ((allBlocks mask ks)[i / 64]'(by simp [allBlocks]; omega) &&& w) = 0) :
    (mask ks[i] &&& w) = 0 := by
  simp only [allBlocks, Array.getElem_ofFn, blockMask] at hb
  exact (blockOrRange_miss mask ks ((i / 64) * 64) ((i / 64 + 1) * 64) 0 w hb).2 i hi (by omega) (by omega)

theorem updateBlock_ok {α : Type} (mask : α → Nat) (ks : Array α) (i : Nat) (x : α) (hi : i < ks.size) :
    updateBlock mask (ks.set i x hi) (allBlocks mask ks) i (mask ks[i]) (mask x) =
      allBlocks mask (ks.set i x hi) := by
  let ks' := ks.set i x hi
  have hsz : ks'.size = ks.size := by simp [ks']
  unfold updateBlock
  by_cases hsame : (mask ks[i] == mask x) = true
  · rw [ite_eq_left hsame]
    have hmeq : mask ks[i] = mask x := eq_of_beq hsame
    refine Array.ext (by simp [allBlocks]) fun b hb1 hb2 => ?_
    simp only [allBlocks, Array.getElem_ofFn, blockMask]
    refine blockOrRange_congr mask ks ks' hsz.symm _ _ 0 fun j hj _ _ => ?_
    by_cases hji : j = i
    · subst hji; simp [ks', hmeq]
    · have : ks'[j]'(hsz.symm ▸ hj) = ks[j]'hj := Array.getElem_set_ne hi hj (Ne.symm hji)
      rw [this]
  · rw [ite_eq_right hsame]
    have hb : i / 64 < (allBlocks mask ks).size := by simp [allBlocks]; omega
    rw [dite_eq_left hb]
    refine Array.ext (by simp [allBlocks]) fun b hb1 hb2 => ?_
    by_cases hbi : b = i / 64
    · subst hbi
      simp [allBlocks]
    · have hget : ((allBlocks mask ks).set (i / 64) (blockMask mask ks' (i / 64)) hb)[b]'hb1 =
          (allBlocks mask ks)[b]'(by simpa using hb1) :=
        Array.getElem_set_ne hb (by simpa using hb1) (Ne.symm hbi)
      rw [hget]
      simp only [allBlocks, Array.getElem_ofFn, blockMask]
      refine blockOrRange_congr mask ks ks' hsz.symm _ _ 0 fun j hj hlo hhi => ?_
      have hji : j ≠ i := by intro heq; subst heq; omega
      have : ks'[j]'(hsz.symm ▸ hj) = ks[j]'hj := Array.getElem_set_ne hi hj (Ne.symm hji)
      rw [this]

/-- Refresh only the deduplicated list of indices in `ks`, maintaining `blocks` in O(1) per index. -/
def underU.refreshAt (g : UnderCached cc (runs ca) (runs cb)) (mask : g.Cache → Nat)
    (c : cc.Value) (d : cc.Edit) :
    List Nat → Array g.Cache → Array Nat → List (Edit.of (runs cb)) × Array g.Cache × Array Nat
  | [], ks, blocks => ([], ks, blocks)
  | i :: rest, ks, blocks =>
    if h : i < ks.size then
      let oldM := mask ks[i]
      let made := g.df c ks[i] (d, [])
      let ks' := ks.set i made.2 h
      let blocks' := updateBlock mask ks' blocks i oldM (mask made.2)
      let more := underU.refreshAt g mask c d rest ks' blocks'
      (if made.1.isEmpty then more.1 else .update i made.1 :: more.1, more.2)
    else
      underU.refreshAt g mask c d rest ks blocks

/-- Refresh all elements of `ks` in a single O(N) tail-recursive loop with O(1) stack. -/
def underU.refreshAllLoop (g : UnderCached cc (runs ca) (runs cb)) (c : cc.Value) (d : cc.Edit)
    (i : Nat) (ks : Array g.Cache) (acc : List (Edit.of (runs cb))) :
    List (Edit.of (runs cb)) × Array g.Cache :=
  if h : i < ks.size then
    let made := g.df c ks[i] (d, [])
    let acc' := if made.1.isEmpty then acc else .update i made.1 :: acc
    underU.refreshAllLoop g c d (i + 1) (ks.set i made.2 h) acc'
  else (acc.reverse, ks)
termination_by ks.size - i

/-- One list edit on an array of caches, maintaining `countBad` and lazily
marking `blocks` dirty on structural insert/delete so bulk document replaces
rebuild `blocks` only once at the end of the edit run. -/
def underU.editArr {K : Type} (g : UnderCached cc (runs ca) (runs cb))
    (key : g.Cache → K) (adj : K → K → Bool) (mask : g.Cache → Nat)
    (c : cc.Value) (idle : cc.Edit) (ks : Array g.Cache) (bad : Nat) (blocks : Array Nat) (dirty : Bool) :
    Edit.of (runs ca) → List (Edit.of (runs cb)) × Array g.Cache × Nat × Array Nat × Bool
  | .insert i x =>
    let made := g.f (c, x)
    let bad' := badInsert key adj ks bad i made.2
    let ks' := if h : i ≤ ks.size then ks.insertIdx i made.2 h else ks.push made.2
    ([.insert i made.1], ks', bad', blocks, true)
  | .delete i =>
    let bad' := badRemove key adj ks bad i
    let ks' := if h : i < ks.size then ks.eraseIdx i h else ks
    ([.delete i], ks', bad', blocks, true)
  | .update i es =>
    if h : i < ks.size then
      let oldM := mask ks[i]
      let made := g.df c ks[i] (idle, es)
      let bad' := badSet key adj ks bad i made.2
      let ks' := ks.set i made.2 h
      let blocks' := if dirty then blocks else updateBlock mask ks' blocks i oldM (mask made.2)
      ([.update i made.1], ks', bad', blocks', dirty)
    else ([], ks, bad, blocks, dirty)

/-- A run of list edits on an array of caches, rebuilding `blocks` once at the
end if any insert/delete occurred. -/
def underU.editsArrLoop {K : Type} (g : UnderCached cc (runs ca) (runs cb))
    (key : g.Cache → K) (adj : K → K → Bool) (mask : g.Cache → Nat)
    (c : cc.Value) (idle : cc.Edit) :
    List (Edit.of (runs ca)) → Array g.Cache → Nat → Array Nat → Bool →
      List (Edit.of (runs cb)) × Array g.Cache × Nat × Array Nat
  | [], ks, bad, blocks, dirty => ([], ks, bad, if dirty then allBlocks mask ks else blocks)
  | e :: es, ks, bad, blocks, dirty =>
    let made := underU.editArr g key adj mask c idle ks bad blocks dirty e
    let rest := underU.editsArrLoop g key adj mask c idle es made.2.1 made.2.2.1 made.2.2.2.1 made.2.2.2.2
    (made.1 ++ rest.1, rest.2)

/-- A run of list edits on an array of caches. -/
def underU.editsArr {K : Type} (g : UnderCached cc (runs ca) (runs cb))
    (key : g.Cache → K) (adj : K → K → Bool) (mask : g.Cache → Nat)
    (c : cc.Value) (idle : cc.Edit) (es : List (Edit.of (runs ca)))
    (ks : Array g.Cache) (bad : Nat) (blocks : Array Nat) :
    List (Edit.of (runs cb)) × Array g.Cache × Nat × Array Nat :=
  underU.editsArrLoop g key adj mask c idle es ks bad blocks false

/-- Context-passed, array-backed mapping under a context with both O(1)
structural-order tracking (`bad`) and 64-entry chunked bloom masks (`blocks`).
`targets c dc ks bad blocks` can skip untouched parts in O(log N) for selection/fold
edits and O(N/64) for sparse cell-definition edits. -/
def mapUnderAtU {K : Type} (g : UnderCached cc (runs ca) (runs cb))
    (idle : cc.Value → cc.Edit) (quiet : cc.Value → cc.Edit → Bool)
    (key : g.Cache → K) (adj : K → K → Bool) (mask : g.Cache → Nat)
    (targets : cc.Value → cc.Edit → Array g.Cache → Nat → Array Nat → Option (List Nat)) :
    Cached (prod cc (runs (editStructure (runs ca)))) (runs (editStructure (runs cb))) where
  Cache := cc.Value × Array g.Cache × Nat × Array Nat
  f a :=
    -- Keep each answer and its cache together. Separate maps of g.f's
    -- projections repeated the entire element computation in native code.
    let made := a.2.map fun x => g.f (a.1, x)
    let ks := (made.map Prod.snd).toArray
    (made.map Prod.fst, (a.1, ks, countBad adj (ks.toList.map key), allBlocks mask ks))
  df k d :=
    let r : List (Edit.of (runs cb)) × Array g.Cache × Array Nat :=
      if quiet k.1 d.1 then ([], k.2.1, k.2.2.2)
      else
        match targets k.1 d.1 k.2.1 k.2.2.1 k.2.2.2 with
        | some idxs => underU.refreshAt g mask k.1 d.1 (dedup idxs) k.2.1 k.2.2.2
        | none =>
          let all := underU.refreshAllLoop g k.1 d.1 0 k.2.1 []
          (all.1, all.2, allBlocks mask all.2)
    let c' := cc.apply d.1 k.1
    let l := underU.editsArr g key adj mask c' (idle c') d.2 r.2.1 k.2.2.1 r.2.2
    (r.1 ++ l.1, (c', l.2))

/-- Sharing the element computation changes neither answer nor any cache
field, including order, adjacency count, or the block masks. This is the
unfused mathematical specification used by the derivative law. -/
theorem mapUnderAtU_f {K : Type} (g : UnderCached cc (runs ca) (runs cb))
    (idle : cc.Value → cc.Edit) (quiet : cc.Value → cc.Edit → Bool)
    (key : g.Cache → K) (adj : K → K → Bool) (mask : g.Cache → Nat)
    (targets : cc.Value → cc.Edit → Array g.Cache → Nat → Array Nat → Option (List Nat))
    (a : cc.Value × List ca.Value) :
    (mapUnderAtU g idle quiet key adj mask targets).f a =
      let ks := (a.2.map fun x => (g.f (a.1, x)).2).toArray
      (a.2.map fun x => (g.f (a.1, x)).1,
        (a.1, ks, countBad adj (ks.toList.map key), allBlocks mask ks)) := by
  simp only [mapUnderAtU, List.map_map, Function.comp_def]

private theorem underU_refreshAt_ok (g : UnderCached cc (runs ca) (runs cb)) (hg : g.ok)
    (mask : g.Cache → Nat) (c : cc.Value) (d : cc.Edit) (xs : List ca.Value)
    (idxs done : List Nat) (hnd : idxs.Nodup) (hdisj : ∀ i ∈ idxs, i ∉ done)
    (hmiss : ∀ (j : Nat) (hj : j < xs.length), j ∉ done → j ∉ idxs → g.f (cc.apply d c, xs[j]) = g.f (c, xs[j]))
    (ks : Array g.Cache) (hks_len : ks.size = xs.length)
    (hks : ∀ (j : Nat) (hj : j < xs.length),
      ks[j]'(hks_len ▸ hj) = if j ∈ done then (g.f (cc.apply d c, xs[j])).2 else (g.f (c, xs[j])).2)
    (out : List cb.Value) (hout_len : out.length = xs.length)
    (hout : ∀ (j : Nat) (hj : j < xs.length),
      out[j]'(hout_len ▸ hj) = if j ∈ done then (g.f (cc.apply d c, xs[j])).1 else (g.f (c, xs[j])).1) :
    let res := underU.refreshAt g mask c d idxs ks (allBlocks mask ks)
    res.2.1.toList = xs.map (fun x => (g.f (cc.apply d c, x)).2) ∧
      res.2.2 = allBlocks mask res.2.1 ∧
      patch (runs cb) res.1 out = xs.map (fun x => (g.f (cc.apply d c, x)).1) := by
  induction idxs generalizing done ks out with
  | nil =>
    simp only [underU.refreshAt]
    refine ⟨?_, trivial, ?_⟩
    · refine List.ext_getElem (by simp [hks_len]) fun j hj1 hj2 => ?_
      have hj : j < xs.length := by simpa using hj2
      simp only [Array.getElem_toList, List.getElem_map]
      rw [hks j hj]
      split
      · rfl
      · rename_i hnot
        exact congrArg Prod.snd (hmiss j hj hnot (by simp)).symm
    · refine List.ext_getElem (by change out.length = _; simp [hout_len]) fun j hj1 hj2 => ?_
      have hj : j < xs.length := by simpa using hj2
      simp only [List.getElem_map]
      change out[j]'(hout_len ▸ hj) = _
      rw [hout j hj]
      split
      · rfl
      · rename_i hnot
        exact congrArg Prod.fst (hmiss j hj hnot (by simp)).symm
  | cons i rest ih =>
    obtain ⟨hni, hnd_rest⟩ := List.nodup_cons.mp hnd
    simp only [underU.refreshAt]
    by_cases hi : i < ks.size
    · simp only [hi, dite_true]
      have hi_xs : i < xs.length := hks_len ▸ hi
      have hnot_done : i ∉ done := hdisj i (List.mem_cons_self ..)
      have hki : ks[i]'hi = (g.f (c, xs[i])).2 := by
        simpa [hnot_done] using hks i hi_xs
      have hoi : out[i]'(hout_len ▸ hi_xs) = (g.f (c, xs[i])).1 := by
        simpa [hnot_done] using hout i hi_xs
      have law := hg c xs[i] d []
      have e1 : run cb (g.df c (g.f (c, xs[i])).2 (d, [])).1 (g.f (c, xs[i])).1 = (g.f (cc.apply d c, xs[i])).1 :=
        congrArg Prod.fst law
      have e2 : (g.df c (g.f (c, xs[i])).2 (d, [])).2 = (g.f (cc.apply d c, xs[i])).2 :=
        congrArg Prod.snd law
      let made := g.df c ks[i] (d, [])
      have hmade1 : run cb made.1 (g.f (c, xs[i])).1 = (g.f (cc.apply d c, xs[i])).1 := by
        simpa [made, hki] using e1
      have hmade2 : made.2 = (g.f (cc.apply d c, xs[i])).2 := by
        simpa [made, hki] using e2
      let ks' := ks.set i made.2 hi
      have hks'_len : ks'.size = xs.length := by simp [ks', hks_len]
      have hks' : ∀ (j : Nat) (hj : j < xs.length),
          ks'[j]'(hks'_len ▸ hj) = if j ∈ i :: done then (g.f (cc.apply d c, xs[j])).2 else (g.f (c, xs[j])).2 := by
        intro j hj
        by_cases hji : j = i
        · subst hji; simp [ks', hmade2]
        · have hj1 : ks'[j]'(hks'_len ▸ hj) = ks[j]'(hks_len ▸ hj) :=
            Array.getElem_set_ne hi (hks_len ▸ hj) (Ne.symm hji)
          rw [hj1, hks j hj]; simp [hji]
      let out' := update (runs cb) out i made.1
      have hout'_len : out'.length = xs.length := by simp [out', length_update, hout_len]
      have hout' : ∀ (j : Nat) (hj : j < xs.length),
          out'[j]'(hout'_len ▸ hj) = if j ∈ i :: done then (g.f (cc.apply d c, xs[j])).1 else (g.f (c, xs[j])).1 := by
        intro j hj
        change (update (runs cb) out i made.1)[j]'(hout'_len ▸ hj) = _
        rw [getElem_update]
        by_cases hji : j = i
        · subst hji
          simp only [ite_true, List.mem_cons_self]
          exact (congrArg (run cb made.1) hoi).trans hmade1
        · simp only [hji, ite_false, List.mem_cons, false_or]
          exact hout j hj
      have hdisj' : ∀ j ∈ rest, j ∉ i :: done := fun j hj hmem => by
        rcases List.mem_cons.mp hmem with rfl | hd
        · exact hni hj
        · exact hdisj j (List.mem_cons_of_mem i hj) hd
      have hmiss' : ∀ (j : Nat) (hj : j < xs.length), j ∉ i :: done → j ∉ rest →
          g.f (cc.apply d c, xs[j]) = g.f (c, xs[j]) := fun j hj hd hr =>
        hmiss j hj (fun h => hd (List.mem_cons_of_mem i h))
          (fun h => by rcases List.mem_cons.mp h with rfl | hr'; exact hd (List.mem_cons_self ..); exact hr hr')
      have hblk : updateBlock mask ks' (allBlocks mask ks) i (mask ks[i]) (mask made.2) = allBlocks mask ks' :=
        updateBlock_ok mask ks i made.2 hi
      rw [hblk]
      obtain ⟨ih_ks, ih_blk, ih_out⟩ := ih (i :: done) hnd_rest hdisj' hmiss' ks' hks'_len hks' out' hout'_len hout'
      refine ⟨ih_ks, ih_blk, ?_⟩
      by_cases hem : made.1.isEmpty = true
      · have hnil : made.1 = [] := List.isEmpty_iff.mp hem
        have hout_eq : out' = out := by
          refine List.ext_getElem (by rw [hout'_len, hout_len]) fun j hj1 hj2 => ?_
          change (update (runs cb) out i made.1)[j]'hj1 = _
          rw [getElem_update]
          split
          · change run cb made.1 out[j] = out[j]; rw [hnil]; rfl
          · rfl
        show patch (runs cb) (if made.1.isEmpty then _ else _) out = _
        rw [ite_eq_left hem, ← hout_eq]
        exact ih_out
      · show patch (runs cb) (if made.1.isEmpty then _ else _) out = _
        rw [ite_eq_right hem]
        exact ih_out
    · simp only [hi, dite_false]
      have hi_ge : xs.length ≤ i := hks_len ▸ Nat.le_of_not_lt hi
      exact ih done hnd_rest (fun j hj => hdisj j (List.mem_cons_of_mem i hj))
        (fun j hj hd hr => hmiss j hj hd (fun h => by
          rcases List.mem_cons.mp h with rfl | hr'
          · exact Nat.not_lt_of_ge hi_ge hj
          · exact hr hr'))
        ks hks_len hks out hout_len hout

private theorem underU_refreshAllLoop_ok (g : UnderCached cc (runs ca) (runs cb)) (hg : g.ok)
    (c : cc.Value) (d : cc.Edit) (xs : List ca.Value)
    (i : Nat) (hi_le : i ≤ xs.length)
    (ks : Array g.Cache) (hks_len : ks.size = xs.length)
    (hks : ∀ (j : Nat) (hj : j < xs.length),
      ks[j]'(hks_len ▸ hj) = if j < i then (g.f (cc.apply d c, xs[j])).2 else (g.f (c, xs[j])).2)
    (acc : List (Edit.of (runs cb)))
    (hacc_len : (patch (runs cb) acc.reverse (xs.map fun x => (g.f (c, x)).1)).length = xs.length)
    (hacc : ∀ (j : Nat) (hj : j < xs.length),
      (patch (runs cb) acc.reverse (xs.map fun x => (g.f (c, x)).1))[j]'(hacc_len ▸ hj) =
        if j < i then (g.f (cc.apply d c, xs[j])).1 else (g.f (c, xs[j])).1) :
    (underU.refreshAllLoop g c d i ks acc).2.toList = xs.map (fun x => (g.f (cc.apply d c, x)).2) ∧
      patch (runs cb) (underU.refreshAllLoop g c d i ks acc).1 (xs.map fun x => (g.f (c, x)).1) =
        xs.map (fun x => (g.f (cc.apply d c, x)).1) := by
  unfold underU.refreshAllLoop
  by_cases hi : i < ks.size
  · simp only [hi, dite_true]
    have hi_xs : i < xs.length := hks_len ▸ hi
    have hki : ks[i]'hi = (g.f (c, xs[i])).2 := by simpa [Nat.lt_irrefl] using hks i hi_xs
    have law := hg c xs[i] d []
    have e1 : run cb (g.df c (g.f (c, xs[i])).2 (d, [])).1 (g.f (c, xs[i])).1 = (g.f (cc.apply d c, xs[i])).1 :=
      congrArg Prod.fst law
    have e2 : (g.df c (g.f (c, xs[i])).2 (d, [])).2 = (g.f (cc.apply d c, xs[i])).2 :=
      congrArg Prod.snd law
    let made := g.df c ks[i] (d, [])
    have hmade1 : run cb made.1 (g.f (c, xs[i])).1 = (g.f (cc.apply d c, xs[i])).1 := by
      simpa [made, hki] using e1
    have hmade2 : made.2 = (g.f (cc.apply d c, xs[i])).2 := by
      simpa [made, hki] using e2
    let ks' := ks.set i made.2 hi
    have hks'_len : ks'.size = xs.length := by simp [ks', hks_len]
    have hks' : ∀ (j : Nat) (hj : j < xs.length),
        ks'[j]'(hks'_len ▸ hj) = if j < i + 1 then (g.f (cc.apply d c, xs[j])).2 else (g.f (c, xs[j])).2 := by
      intro j hj
      by_cases hji : j = i
      · subst hji; simp [ks', hmade2]
      · have hj1 : ks'[j]'(hks'_len ▸ hj) = ks[j]'(hks_len ▸ hj) :=
          Array.getElem_set_ne hi (hks_len ▸ hj) (Ne.symm hji)
        rw [hj1, hks j hj]
        have : (j < i + 1) ↔ (j < i) := by omega
        simp [this]
    let acc' := if made.1.isEmpty then acc else .update i made.1 :: acc
    let out0 := patch (runs cb) acc.reverse (xs.map fun x => (g.f (c, x)).1)
    have hout' : patch (runs cb) acc'.reverse (xs.map fun x => (g.f (c, x)).1) =
        update (runs cb) out0 i made.1 := by
      by_cases hem : made.1.isEmpty = true
      · have hnil : made.1 = [] := List.isEmpty_iff.mp hem
        have hacc'_eq : acc' = acc := ite_eq_left hem
        rw [hacc'_eq]
        refine List.ext_getElem (by rw [length_update]) fun j hj1 hj2 => ?_
        rw [getElem_update]
        split
        · change out0[j] = run cb made.1 out0[j]; rw [hnil]; rfl
        · rfl
      · have hacc'_eq : acc' = .update i made.1 :: acc := ite_eq_right hem
        rw [hacc'_eq, List.reverse_cons]
        show run (editStructure (runs cb)) (acc.reverse ++ [.update i made.1]) _ = _
        rw [run_append]; rfl
    have hacc'_len : (patch (runs cb) acc'.reverse (xs.map fun x => (g.f (c, x)).1)).length = xs.length := by
      rw [hout', length_update, hacc_len]
    have hacc' : ∀ (j : Nat) (hj : j < xs.length),
        (patch (runs cb) acc'.reverse (xs.map fun x => (g.f (c, x)).1))[j]'(hacc'_len ▸ hj) =
          if j < i + 1 then (g.f (cc.apply d c, xs[j])).1 else (g.f (c, xs[j])).1 := by
      intro j hj
      have hj' : j < (update (runs cb) out0 i made.1).length := by rw [length_update, hacc_len]; exact hj
      have heq : (patch (runs cb) acc'.reverse (xs.map fun x => (g.f (c, x)).1))[j]'(hacc'_len ▸ hj) =
          (update (runs cb) out0 i made.1)[j]'hj' := by congr 1
      rw [heq, getElem_update]
      by_cases hji : j = i
      · subst hji
        simp only [ite_true, Nat.lt_succ_self]
        have hi0 : out0[j]'(hacc_len ▸ hj) = (g.f (c, xs[j])).1 := by simpa [Nat.lt_irrefl] using hacc j hj
        exact (congrArg (run cb made.1) hi0).trans hmade1
      · simp only [hji, ite_false]
        have : (j < i + 1) ↔ (j < i) := by omega
        simpa [this] using hacc j hj
    exact underU_refreshAllLoop_ok g hg c d xs (i + 1) hi_xs ks' hks'_len hks' acc' hacc'_len hacc'
  · simp only [hi, dite_false]
    have hi_eq : i = xs.length := Nat.le_antisymm hi_le (hks_len ▸ Nat.le_of_not_lt hi)
    constructor
    · refine List.ext_getElem (by simp [hks_len]) fun j hj1 hj2 => ?_
      have hj : j < xs.length := by simpa using hj2
      simp only [Array.getElem_toList, List.getElem_map]
      simpa [hi_eq, hj] using hks j hj
    · refine List.ext_getElem (by simp [hacc_len]) fun j hj1 hj2 => ?_
      have hj : j < xs.length := by simpa using hj2
      simp only [List.getElem_map]
      simpa [hi_eq, hj] using hacc j hj
termination_by xs.length - i

private theorem underU_editArr_ok {K : Type} (g : UnderCached cc (runs ca) (runs cb)) (hg : g.ok)
    (key : g.Cache → K) (adj : K → K → Bool) (mask : g.Cache → Nat)
    (c : cc.Value) (idle : cc.Edit) (hidle : cc.apply idle c = c)
    (xs : List ca.Value) (blocks : Array Nat) (dirty : Bool)
    (hblk : dirty = false → blocks = allBlocks mask (xs.map fun x => (g.f (c, x)).2).toArray)
    (e : Edit.of (runs ca)) :
    let ks := (xs.map fun x => (g.f (c, x)).2).toArray
    let res := underU.editArr g key adj mask c idle ks (countBad adj (ks.toList.map key)) blocks dirty e
    res.2.1.toList = (edit (runs ca) e xs).map (fun x => (g.f (c, x)).2) ∧
      res.2.2.1 = countBad adj (res.2.1.toList.map key) ∧
      (res.2.2.2.2 = false → res.2.2.2.1 = allBlocks mask res.2.1) ∧
      patch (runs cb) res.1 (xs.map fun x => (g.f (c, x)).1) =
        (edit (runs ca) e xs).map fun x => (g.f (c, x)).1 := by
  intro ks
  have hks_list : ks.toList = xs.map fun x => (g.f (c, x)).2 := by simp [ks]
  cases e with
  | insert i x =>
    simp only [underU.editArr]
    have hlist : (if h : i ≤ ks.size then ks.insertIdx i (g.f (c, x)).2 h else ks.push (g.f (c, x)).2).toList =
        insert ks.toList i (g.f (c, x)).2 := by
      by_cases h : i ≤ ks.size
      · simp only [h, dite_true, Array.toList_insertIdx]
        exact list_insertIdx_eq_insert ks.toList i _ h
      · simp only [h, dite_false, Array.toList_push, insert_take_drop]
        have hge : ks.toList.length ≤ i := Nat.le_of_lt (Nat.lt_of_not_le h)
        rw [List.take_of_length_le hge, List.drop_of_length_le hge]
    refine ⟨?_, ?_, (fun hf => by cases hf), (map_insert (fun x => (g.f (c, x)).1) xs i x).symm⟩
    · rw [hlist, hks_list]
      exact (map_insert (fun x => (g.f (c, x)).2) xs i x).symm
    · rw [hlist]
      exact badInsert_ok key adj ks i (g.f (c, x)).2
  | delete i =>
    simp only [underU.editArr]
    have hlist : (if h : i < ks.size then ks.eraseIdx i h else ks).toList = remove ks.toList i := by
      have hrem : ∀ (ys : List g.Cache) (n : Nat), remove ys n = ys.eraseIdx n := by
        intro ys; induction ys with
        | nil => intro n; rfl
        | cons y ys ih => intro n; cases n with | zero => rfl | succ n => simp [remove, ih]
      by_cases h : i < ks.size
      · simp only [h, dite_true, Array.toList_eraseIdx, hrem]
      · simp only [h, dite_false, hrem]
        exact (List.eraseIdx_of_length_le (Nat.le_of_not_lt h)).symm
    refine ⟨?_, ?_, (fun hf => by cases hf), (map_remove (fun x => (g.f (c, x)).1) xs i).symm⟩
    · rw [hlist, hks_list]
      exact (map_remove (fun x => (g.f (c, x)).2) xs i).symm
    · rw [hlist]
      exact badRemove_ok key adj ks i
  | update i es =>
    simp only [underU.editArr]
    by_cases h : i < ks.size
    · simp only [h, dite_true]
      have hi : i < xs.length := by simpa [ks] using h
      have hx : xs[i]? = some xs[i] := List.getElem?_eq_getElem hi
      have hki : ks[i]'h = (g.f (c, xs[i])).2 := by simp [ks]
      have law := hg c xs[i] idle es
      have e1 : run cb (g.df c (g.f (c, xs[i])).2 (idle, es)).1 (g.f (c, xs[i])).1 = (g.f (c, run ca es xs[i])).1 := by
        have := congrArg Prod.fst law; simpa [hidle] using this
      have e2 : (g.df c (g.f (c, xs[i])).2 (idle, es)).2 = (g.f (c, run ca es xs[i])).2 := by
        have := congrArg Prod.snd law; simpa [hidle] using this
      have hset : (ks.set i (g.df c ks[i] (idle, es)).2 h).toList =
          update (latest g.Cache) ks.toList i (g.df c ks[i] (idle, es)).2 := by
        rw [Array.toList_set]
        exact list_set_eq_update_latest ks.toList i _
      have hu := update_take_drop (cb := runs ca) xs i xs[i] es hx
      refine ⟨?_, ?_, fun hd => ?_, ?_⟩
      · rw [hset, hks_list]
        show update (latest g.Cache) (xs.map fun x => (g.f (c, x)).2) i _ = (update (runs ca) xs i es).map _
        rw [hu, hki]
        exact update_map_at (ce := latest g.Cache) (fun x => (g.f (c, x)).2) xs i xs[i] (run ca es xs[i]) _ hx e2
      · rw [hset]
        exact badSet_ok key adj ks i (g.df c ks[i] (idle, es)).2
      · simp only [hd, Bool.false_eq_true, ite_false]
        rw [hblk hd]
        exact updateBlock_ok mask ks i _ h
      · show update (runs cb) (xs.map fun x => (g.f (c, x)).1) i _ = (update (runs ca) xs i es).map _
        rw [hu, hki]
        exact update_map_at (ce := runs cb) (fun x => (g.f (c, x)).1) xs i xs[i] (run ca es xs[i]) _ hx e1
    · simp only [h, dite_false]
      have hge : xs.length ≤ i := by simpa [ks] using Nat.le_of_not_lt h
      have hp := update_past (ca := runs ca) xs i hge es
      show ks.toList = (update (runs ca) xs i es).map _ ∧ _ ∧ _ ∧ _ = (update (runs ca) xs i es).map _
      rw [hp]
      exact ⟨hks_list, trivial, hblk, rfl⟩

private theorem underU_editsArrLoop_ok {K : Type} (g : UnderCached cc (runs ca) (runs cb)) (hg : g.ok)
    (key : g.Cache → K) (adj : K → K → Bool) (mask : g.Cache → Nat)
    (c : cc.Value) (idle : cc.Edit) (hidle : cc.apply idle c = c)
    (es : List (Edit.of (runs ca))) (xs : List ca.Value) (blocks : Array Nat) (dirty : Bool)
    (hblk : dirty = false → blocks = allBlocks mask (xs.map fun x => (g.f (c, x)).2).toArray) :
    let ks := (xs.map fun x => (g.f (c, x)).2).toArray
    let res := underU.editsArrLoop g key adj mask c idle es ks (countBad adj (ks.toList.map key)) blocks dirty
    res.2.1.toList = (patch (runs ca) es xs).map (fun x => (g.f (c, x)).2) ∧
      res.2.2.1 = countBad adj (res.2.1.toList.map key) ∧
      res.2.2.2 = allBlocks mask res.2.1 ∧
      patch (runs cb) res.1 (xs.map fun x => (g.f (c, x)).1) =
        (patch (runs ca) es xs).map fun x => (g.f (c, x)).1 := by
  induction es generalizing xs blocks dirty with
  | nil =>
    refine ⟨rfl, rfl, ?_, rfl⟩
    cases dirty with
    | true => rfl
    | false => exact hblk rfl
  | cons e es ih =>
    dsimp only
    obtain ⟨h1, h2, h3, h4⟩ := underU_editArr_ok g hg key adj mask c idle hidle xs blocks dirty hblk e
    simp only [underU.editsArrLoop]
    let ks0 := (xs.map fun x => (g.f (c, x)).2).toArray
    let made := underU.editArr g key adj mask c idle ks0 (countBad adj (ks0.toList.map key)) blocks dirty e
    have hks' : made.2.1 = ((edit (runs ca) e xs).map fun x => (g.f (c, x)).2).toArray :=
      Array.ext' (by simpa [made, ks0] using h1)
    have hbad' : made.2.2.1 = countBad adj (made.2.1.toList.map key) := h2
    have hblk' : made.2.2.2.2 = false →
        made.2.2.2.1 = allBlocks mask ((edit (runs ca) e xs).map fun x => (g.f (c, x)).2).toArray := fun hd =>
      (h3 hd).trans (congrArg (allBlocks mask) hks')
    change (made.1 ++ (underU.editsArrLoop g key adj mask c idle es made.2.1 made.2.2.1 made.2.2.2.1 made.2.2.2.2).1,
        (underU.editsArrLoop g key adj mask c idle es made.2.1 made.2.2.1 made.2.2.2.1 made.2.2.2.2).2).2.1.toList = _ ∧ _
    rw [hbad', hks']
    obtain ⟨i1, i2, i3, i4⟩ := ih (edit (runs ca) e xs) made.2.2.2.1 made.2.2.2.2 hblk'
    refine ⟨i1, i2, i3, ?_⟩
    show run (editStructure (runs cb)) (made.1 ++ _) _ = _
    rw [run_append]
    exact (congrArg (patch (runs cb) _) h4).trans i4

private theorem underU_editsArr_ok {K : Type} (g : UnderCached cc (runs ca) (runs cb)) (hg : g.ok)
    (key : g.Cache → K) (adj : K → K → Bool) (mask : g.Cache → Nat)
    (c : cc.Value) (idle : cc.Edit) (hidle : cc.apply idle c = c)
    (es : List (Edit.of (runs ca))) (xs : List ca.Value) :
    let ks := (xs.map fun x => (g.f (c, x)).2).toArray
    let res := underU.editsArr g key adj mask c idle es ks (countBad adj (ks.toList.map key)) (allBlocks mask ks)
    res.2.1.toList = (patch (runs ca) es xs).map (fun x => (g.f (c, x)).2) ∧
      res.2.2.1 = countBad adj (res.2.1.toList.map key) ∧
      res.2.2.2 = allBlocks mask res.2.1 ∧
      patch (runs cb) res.1 (xs.map fun x => (g.f (c, x)).1) =
        (patch (runs ca) es xs).map fun x => (g.f (c, x)).1 :=
  underU_editsArrLoop_ok g hg key adj mask c idle hidle es xs _ false (fun _ => rfl)

theorem mapUnderAtU_ok {K : Type} (g : UnderCached cc (runs ca) (runs cb))
    (idle : cc.Value → cc.Edit) (quiet : cc.Value → cc.Edit → Bool)
    (key : g.Cache → K) (adj : K → K → Bool) (mask : g.Cache → Nat)
    (targets : cc.Value → cc.Edit → Array g.Cache → Nat → Array Nat → Option (List Nat))
    (hg : g.ok) (hidle : ∀ c, cc.apply (idle c) c = c)
    (hquiet : ∀ c d, quiet c d = true → ∀ x, g.f (cc.apply d c, x) = g.f (c, x))
    (hkey : ∀ c c' x, key (g.f (c', x)).2 = key (g.f (c, x)).2)
    (htargets : ∀ c d (xs : List ca.Value) (idxs : List Nat),
      let ks := (xs.map fun x => (g.f (c, x)).2).toArray
      targets c d ks (countBad adj (ks.toList.map key)) (allBlocks mask ks) = some idxs →
      ∀ (i : Nat) (hi : i < xs.length), i ∉ idxs → g.f (cc.apply d c, xs[i]) = g.f (c, xs[i])) :
    (mapUnderAtU g idle quiet key adj mask targets).ok := by
  intro a d
  obtain ⟨c, xs⟩ := a
  obtain ⟨dc, es⟩ := d
  simp only [mapUnderAtU_f]
  let ks0 := (xs.map fun x => (g.f (c, x)).2).toArray
  let bad0 := countBad adj (ks0.toList.map key)
  let blk0 := allBlocks mask ks0
  let ks1 := (xs.map fun x => (g.f (cc.apply dc c, x)).2).toArray
  have hbad_eq : bad0 = countBad adj (ks1.toList.map key) := by
    change countBad adj ((xs.map fun x => (g.f (c, x)).2).map key) =
      countBad adj ((xs.map fun x => (g.f (cc.apply dc c, x)).2).map key)
    rw [List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun x _ => (hkey c (cc.apply dc c) x).symm
  let r : List (Edit.of (runs cb)) × Array g.Cache × Array Nat :=
    if quiet c dc then ([], ks0, blk0)
    else
      match targets c dc ks0 bad0 blk0 with
      | some idxs => underU.refreshAt g mask c dc (dedup idxs) ks0 blk0
      | none =>
        let all := underU.refreshAllLoop g c dc 0 ks0 []
        (all.1, all.2, allBlocks mask all.2)
  have hr : r.2.1 = ks1 ∧ r.2.2 = allBlocks mask ks1 ∧
      patch (runs cb) r.1 (xs.map fun x => (g.f (c, x)).1) = xs.map fun x => (g.f (cc.apply dc c, x)).1 := by
    simp only [r]
    by_cases hq : quiet c dc = true
    · simp only [hq, ite_true]
      have same := hquiet c dc hq
      have hks_eq : ks0 = ks1 :=
        Array.ext' (by simp [ks0, ks1]; exact fun x _ => congrArg Prod.snd (same x).symm)
      refine ⟨hks_eq, by simp [blk0, hks_eq], List.map_congr_left fun x _ => by rw [same x]⟩
    · simp only [hq, Bool.false_eq_true, ite_false]
      cases ht : targets c dc ks0 bad0 blk0 with
      | some idxs =>
        obtain ⟨h1, h2, h3⟩ := underU_refreshAt_ok g hg mask c dc xs (dedup idxs) [] (nodup_dedup idxs)
          (fun _ _ => List.not_mem_nil)
          (fun j hj _ hni => htargets c dc xs idxs ht j hj (fun h => hni (mem_dedup.mpr h)))
          ks0 (by simp [ks0]) (fun j hj => by simp [ks0])
          (xs.map fun x => (g.f (c, x)).1) (by simp) (fun j hj => by simp)
        have hks_eq : (underU.refreshAt g mask c dc (dedup idxs) ks0 blk0).2.1 = ks1 :=
          Array.ext' (by simpa [ks1] using h1)
        exact ⟨hks_eq, by rw [← hks_eq]; exact h2, h3⟩
      | none =>
        obtain ⟨h1, h2⟩ := underU_refreshAllLoop_ok g hg c dc xs 0 (Nat.zero_le _)
          ks0 (by simp [ks0]) (fun j hj => by simp [ks0])
          [] (by change (xs.map fun x => (g.f (c, x)).1).length = _; simp)
          (fun j hj => by change (xs.map fun x => (g.f (c, x)).1)[j]'(by simp [hj]) = _; simp)
        have hks_eq : (underU.refreshAllLoop g c dc 0 ks0 []).2 = ks1 :=
          Array.ext' (by simpa [ks1] using h1)
        exact ⟨hks_eq, by dsimp only; rw [hks_eq], h2⟩
  obtain ⟨hr_ks, hr_blk, hr_out⟩ := hr
  obtain ⟨l1, l2, l3, l4⟩ := underU_editsArr_ok g hg key adj mask (cc.apply dc c) (idle (cc.apply dc c)) (hidle _) es xs
  show (run (editStructure (runs cb)) (r.1 ++ (underU.editsArr g key adj mask (cc.apply dc c) (idle (cc.apply dc c)) es r.2.1 bad0 r.2.2).1)
      (xs.map fun x => (g.f (c, x)).1),
    (cc.apply dc c, (underU.editsArr g key adj mask (cc.apply dc c) (idle (cc.apply dc c)) es r.2.1 bad0 r.2.2).2)) = _
  rw [hr_ks, hr_blk, hbad_eq, run_append]
  have hks_final : (underU.editsArr g key adj mask (cc.apply dc c) (idle (cc.apply dc c)) es ks1
      (countBad adj (ks1.toList.map key)) (allBlocks mask ks1)).2.1 =
      ((patch (runs ca) es xs).map fun x => (g.f (cc.apply dc c, x)).2).toArray :=
    Array.ext' (by simpa [ks1] using l1)
  have hbad_final : (underU.editsArr g key adj mask (cc.apply dc c) (idle (cc.apply dc c)) es ks1
      (countBad adj (ks1.toList.map key)) (allBlocks mask ks1)).2.2.1 =
      countBad adj (((patch (runs ca) es xs).map fun x => (g.f (cc.apply dc c, x)).2).toArray.toList.map key) := by
    rw [← hks_final]
    simpa [ks1] using l2
  have hblk_final : (underU.editsArr g key adj mask (cc.apply dc c) (idle (cc.apply dc c)) es ks1
      (countBad adj (ks1.toList.map key)) (allBlocks mask ks1)).2.2.2 =
      allBlocks mask ((patch (runs ca) es xs).map fun x => (g.f (cc.apply dc c, x)).2).toArray := by
    rw [← hks_final]
    simpa [ks1] using l3
  change _ = (mapUnderAtU g idle quiet key adj mask targets).f (cc.apply dc c, patch (runs ca) es xs)
  rw [mapUnderAtU_f]
  refine Prod.ext ((congrArg (patch (runs cb) _) hr_out).trans l4)
    (Prod.ext rfl (Prod.ext hks_final (Prod.ext hbad_final hblk_final)))

end

end Deui.Lists
