import Progred.Gid

/-! An ordinary structural append, independent of any projection domain.
Persisted list positions are addresses: never rebuild them via listOf.
A successful result adds exactly one fresh position after the old list. -/
namespace Progred.ListAction

def append? (value item : Value) : Option Value :=
  match value with
  | .list entries =>
    let old := entries.toList
    let p := Position.between (old.getLast?.map Prod.fst) none
    let next := entries.set p trivial item
    -- Check the actual structural postcondition rather than depending on
    -- an implicit assumption about allocation or the insert implementation.
    if next.toList == old ++ [(p,item)] then some (.list next) else none
  | _ => none

theorem append_prefix (value item result : Value) (h : append? value item = some result) :
    ∃ old next : Elements, ∃ p : Position,
      value = .list old ∧ result = .list next ∧ next.toList = old.toList ++ [(p,item)] := by
  cases value with
  | cell c => simp [append?] at h
  | blob bs => simp [append?] at h
  | record fields => simp [append?] at h
  | list entries =>
    let p := Position.between (entries.toList.getLast?.map Prod.fst) none
    let next := entries.set p trivial item
    change (if next.toList == entries.toList ++ [(p,item)] then some (.list next) else none) =
      some result at h
    split at h
    · rename_i hprefix
      have hr : .list next = result := Option.some.inj h
      exact ⟨entries,next,p,rfl,hr.symm,beq_iff_eq.mp hprefix⟩
    · contradiction

theorem append_fresh (value item result : Value) (h : append? value item = some result) :
    ∃ old next : Elements, ∃ p : Position,
      value = .list old ∧ result = .list next ∧
      next.toList = old.toList ++ [(p,item)] ∧ ∀ x ∈ old.toList, compare x.1 p = .lt := by
  obtain ⟨old,next,p,rfl,rfl,hlist⟩ := append_prefix value item result h
  have hsorted := Ordered.ascending next
  rw [hlist] at hsorted
  rw [List.pairwise_append] at hsorted
  exact ⟨old,next,p,rfl,rfl,hlist,fun x hx => hsorted.2.2 x hx (p,item) (by simp)⟩

theorem append_grows (value item result : Value) (h : append? value item = some result) :
    result ≠ value := by
  obtain ⟨old,next,p,rfl,rfl,hlist⟩ := append_prefix value item result h
  intro eq
  have hs := congrArg List.length hlist
  simp only [List.length_append, List.length_cons, List.length_nil] at hs
  have same := Value.list.inj eq
  rw [same] at hs
  omega

end Progred.ListAction
