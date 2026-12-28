import Progred.GidText

/-! Stable-ID local dependency closure, shared by clipboard, protected
source ownership checks and standalone library export. No editor state
or projection is needed by the walk. -/
namespace Progred.Model

open Progred

/-- Collect definitions reachable from `todo`, removing each visited cell from
`remaining` so termination is structural on `(remaining.size, todo.length)`. -/
def reachGo (remaining : Std.ExtTreeMap CellId Value) (todo : List CellId)
    (seen : Std.ExtTreeMap CellId Value) : Std.ExtTreeMap CellId Value :=
  match todo with
  | [] => seen
  | c :: rest =>
    if seen.contains c then reachGo remaining rest seen
    else match h : remaining.get? c with
      | some v =>
        have : (remaining.erase c).size < remaining.size := by
          have hmem : c ∈ remaining := by
            cases hc : remaining.contains c with
            | true => exact Std.ExtTreeMap.mem_iff_contains.mpr hc
            | false =>
              have hnone : remaining[c]? = none :=
                Std.ExtTreeMap.getElem?_eq_none (by rw [Std.ExtTreeMap.mem_iff_contains, hc]; decide)
              rw [Std.ExtTreeMap.get?_eq_getElem?, hnone] at h; cases h
          have hcont : remaining.contains c = true := Std.ExtTreeMap.mem_iff_contains.mp hmem
          rw [Std.ExtTreeMap.size_erase]
          simp only [hcont, ↓reduceIte]
          have hpos : 0 < remaining.size := by
            rw [← Std.ExtTreeMap.length_toList]
            have hmeml : (c, v) ∈ remaining.toList :=
              Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr (by simpa [Std.ExtTreeMap.get?_eq_getElem?] using h)
            cases hl : remaining.toList with
            | nil => rw [hl] at hmeml; cases hmeml
            | cons _ _ => simp
          omega
        reachGo (remaining.erase c) (GidText.mentions v ++ rest) (seen.insert c v)
      | none => reachGo remaining rest seen
termination_by (remaining.size, todo.length)

/-- The definitions cells reach, from the document. -/
def reach (d : Document) (todo : List CellId) (seen : Std.ExtTreeMap CellId Value := {}) :
    Std.ExtTreeMap CellId Value :=
  reachGo d.cells todo seen

/-- Every cell collected by `reach` (starting from empty `seen`) is defined in `d.cells`. -/
theorem reach_mem_cells (d : Document) (todo : List CellId) :
    ∀ c ∈ reach d todo, c ∈ d.cells := by
  have go : ∀ (rem : Std.ExtTreeMap CellId Value) (todo : List CellId) (seen : Std.ExtTreeMap CellId Value),
      (∀ k, k ∈ rem → k ∈ d.cells) → (∀ k, k ∈ seen → k ∈ d.cells) →
      ∀ c, c ∈ reachGo rem todo seen → c ∈ d.cells := by
    intro rem todo seen hrem hseen c hc
    induction rem, todo, seen using reachGo.induct with
    | case1 rem seen =>
      exact hseen c (by simpa [reachGo] using hc)
    | case2 rem seen k rest hcont ih =>
      unfold reachGo at hc
      simp only [hcont, ↓reduceIte] at hc
      exact ih hrem hseen hc
    | case3 rem seen k rest hnc v hget _ ih =>
      unfold reachGo at hc
      have hnc' : seen.contains k = false := by
        cases h' : seen.contains k
        · rfl
        · exact absurd h' hnc
      simp only [hnc', Bool.false_eq_true, ↓reduceIte] at hc
      split at hc
      · next v' hget' =>
        rw [hget] at hget'; injection hget' with hv; subst hv
        have hk : k ∈ rem := by
          cases hck : rem.contains k with
          | true => exact Std.ExtTreeMap.mem_iff_contains.mpr hck
          | false =>
            have hnone : rem[k]? = none :=
              Std.ExtTreeMap.getElem?_eq_none (by rw [Std.ExtTreeMap.mem_iff_contains, hck]; decide)
            rw [Std.ExtTreeMap.get?_eq_getElem?, hnone] at hget; cases hget
        apply ih
        · intro x hx
          exact hrem x (Std.ExtTreeMap.mem_of_mem_erase hx)
        · intro x hx
          rcases Std.ExtTreeMap.mem_insert.mp hx with hcmp | hx'
          · have heq := Std.LawfulEqCmp.eq_of_compare hcmp
            subst heq; exact hrem k hk
          · exact hseen x hx'
        · exact hc
      · next hget' => rw [hget] at hget'; cases hget'
    | case4 rem seen k rest hnc hget ih =>
      unfold reachGo at hc
      have hnc' : seen.contains k = false := by
        cases h' : seen.contains k
        · rfl
        · exact absurd h' hnc
      simp only [hnc', Bool.false_eq_true, ↓reduceIte] at hc
      split at hc
      · next hget' => rw [hget] at hget'; cases hget'
      · exact ih hrem hseen hc
  intro c hc
  exact go d.cells todo {} (fun _ h => h) (fun _ h => by simp at h) c hc

end Progred.Model
