import Progred.Model
import Progred.GraphClosure
import Progred.LibraryAttach

/-! Export a local graph definition, not an instance or a copy of an
entire working notebook. Reuse the clipboard's terminating stable-ID
dependency walk; the ordinary static-library validator remains the
boundary for the new file. No compiler execution or imported dependency
is implicitly included. -/
namespace Progred.StaticLibrary

/-- The actual storage occurrence at a whole local definition. A
readonly or stale occurrence is never resolved by guessing its value. -/
def localDefinitionAt (m : Model) (path : Path) : Option CellId := do
  let place ← m.doc.location? path
  let .cell id := place.start | none
  guard place.steps.isEmpty
  let definition ← m.doc.definition? id
  guard (m.at? path == some definition && m.doc.writable m.library path)
  return id

/-- Prefer a selected definition's own identity, even when its value
is a reference to a different definition. Only a selected reference
occurrence, not a whole definition, asks to follow its target. -/
def explicitDefinitionPath? (m : Model) (sel : Selection) : Option Path := do
  guard (sel.stage == .edge && sel.editing.all (·.inLine))
  if (m.doc.location? sel.path).any (fun place =>
      (place.start matches .cell _) && place.steps.isEmpty) then some sel.path
  else if m.at? sel.path matches some (.cell _) then some (sel.path ++ [.follow])
  else none

/-- Only an explicit selection of a whole definition/reference, or the
actual whole local definition already being inspected as a focused pane,
is a target. An explicit but readonly reference refuses the operation;
it does not fall back to another focused definition. An ordinary inline
instance does not implicitly export its kind. -/
def target? (m : Model) : Option CellId := do
  guard (m.nativeLibraries && m.nativeExport && !LeanData.compilerGraphMarked m.doc &&
    m.drag.isNone && m.scrub.isNone && m.viewDrag.isNone)
  match m.selection.bind (explicitDefinitionPath? m) with
  | some path => localDefinitionAt m path
  | none => do
    let f ← m.focus
    guard (m.doc.location? f.path == some f.place)
    guard (m.selection.all fun sel =>
      f.path.isPrefixOf sel.path && sel.stage == .edge && sel.editing.all (·.inLine))
    localDefinitionAt m f.path

def suggestedName (m : Model) (cell : CellId) : String :=
  let name := (m.doc.name? Builtin.library cell).map GidText.sanitized |>.getD
    ("library-" ++ (cell.hex.drop 24).toString)
  name ++ ".library.gid"

/-- Every definition in an exported library is a reachable cell from
one selected local identity. Unlike clipboard clipping, there is no root
value copying the selected instance into a library file. -/
def closure (d : Document) (cell : CellId) : Document :=
  { cells := Model.reach d [cell] }

theorem closure_root (d : Document) (cell : CellId) : (closure d cell).root = none := rfl

theorem closure_only_local (d : Document) (cell : CellId) :
    ∀ id ∈ (closure d cell).cells, id ∈ d.cells :=
  Model.reach_mem_cells d [cell]

private theorem erase_value {rem : Std.ExtTreeMap CellId Value} {k id : CellId} {v : Value}
    (h : (rem.erase k)[id]? = some v) : rem[id]? = some v := by
  rw [Std.ExtTreeMap.getElem?_erase] at h
  split at h
  · contradiction
  · exact h

private theorem insert_value {seen : Std.ExtTreeMap CellId Value} {k id : CellId} {v value : Value}
    (h : (seen.insert k v)[id]? = some value) :
    (id = k ∧ value = v) ∨ seen[id]? = some value := by
  rw [Std.ExtTreeMap.getElem?_insert] at h
  split at h
  · rename_i cmp
    exact Or.inl ⟨(Std.LawfulEqCmp.eq_of_compare cmp).symm, (Option.some.inj h).symm⟩
  · exact Or.inr h

/-- The existing closure algorithm copies exact stored values, not a
simplification or presentation of them. The invariant covers both the
remaining source cells and the progressively visited map. -/
theorem reach_values (d : Document) (todo : List CellId) :
    ∀ (id : CellId) (v : Value), (Model.reach d todo)[id]? = some v → d.cells[id]? = some v := by
  have go : ∀ (rem : Std.ExtTreeMap CellId Value) (todo : List CellId)
      (seen : Std.ExtTreeMap CellId Value),
      (∀ (id : CellId) (v : Value), rem[id]? = some v → d.cells[id]? = some v) →
      (∀ (id : CellId) (v : Value), seen[id]? = some v → d.cells[id]? = some v) →
      ∀ (id : CellId) (v : Value), (Model.reachGo rem todo seen)[id]? = some v → d.cells[id]? = some v := by
    intro rem todo seen hrem hseen id value h
    induction rem, todo, seen using Model.reachGo.induct with
    | case1 rem seen =>
      exact hseen id value (by simpa [Model.reachGo] using h)
    | case2 rem seen k rest hcont ih =>
      unfold Model.reachGo at h
      simp only [hcont, ↓reduceIte] at h
      exact ih hrem hseen h
    | case3 rem seen k rest hnc v hget _ ih =>
      unfold Model.reachGo at h
      have hnc' : seen.contains k = false := by
        cases hb : seen.contains k
        · rfl
        · exact absurd hb hnc
      simp only [hnc', Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · next v' hget' =>
        rw [hget] at hget'
        injection hget' with hv
        subst hv
        apply ih
        · intro x y hy; exact hrem x y (erase_value hy)
        · intro x y hy
          rcases insert_value hy with ⟨eqx,eqy⟩ | old
          · subst x
            subst y
            exact hrem k v (by simpa using hget)
          · exact hseen x y old
        · exact h
      · next hget' => rw [hget] at hget'; cases hget'
    | case4 rem seen k rest hnc hget ih =>
      unfold Model.reachGo at h
      have hnc' : seen.contains k = false := by
        cases hb : seen.contains k
        · rfl
        · exact absurd hb hnc
      simp only [hnc', Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · next hget' => rw [hget] at hget'; cases hget'
      · exact ih hrem hseen h
  exact go d.cells todo {} (fun _ _ h => h) (fun _ _ h => by simp at h)

/-- Graph reachability includes both stored reference values and the
actual cell identities used as field keys, as in GidText.mentions. -/
inductive Dependency (d : Document) (seed : CellId) : CellId → Prop where
  | seed : Dependency d seed seed
  | edge {parentId id : CellId} {v : Value} :
      Dependency d seed parentId → d.definition? parentId = some v →
      id ∈ GidText.mentions v → Dependency d seed id

/-- No unrelated definition can enter the exported file, even with
cycles, equal names, or unrelated notebook entries in the working graph. -/
theorem reach_dependencies (d : Document) (seed : CellId) :
    ∀ id ∈ Model.reach d [seed], Dependency d seed id := by
  have go : ∀ (rem : Std.ExtTreeMap CellId Value) (todo : List CellId)
      (seen : Std.ExtTreeMap CellId Value),
      (∀ (id : CellId) (v : Value), rem[id]? = some v → d.cells[id]? = some v) →
      (∀ id ∈ todo, Dependency d seed id) →
      (∀ id ∈ seen, Dependency d seed id) →
      ∀ id ∈ Model.reachGo rem todo seen, Dependency d seed id := by
    intro rem todo seen hrem htodo hseen id h
    induction rem, todo, seen using Model.reachGo.induct with
    | case1 rem seen =>
      exact hseen id (by simpa [Model.reachGo] using h)
    | case2 rem seen k rest hcont ih =>
      unfold Model.reachGo at h
      simp only [hcont, ↓reduceIte] at h
      exact ih hrem (fun a ha => htodo a (List.mem_cons_of_mem _ ha)) hseen h
    | case3 rem seen k rest hnc v hget _ ih =>
      unfold Model.reachGo at h
      have hnc' : seen.contains k = false := by
        cases hb : seen.contains k
        · rfl
        · exact absurd hb hnc
      simp only [hnc', Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · next v' hget' =>
        rw [hget] at hget'
        injection hget' with hv
        subst hv
        have hk : Dependency d seed k := htodo k (by simp)
        have original : d.definition? k = some v := by
          simpa [Document.definition?] using hrem k v (by simpa using hget)
        apply ih
        · intro x y hy; exact hrem x y (erase_value hy)
        · intro x hx
          rcases List.mem_append.mp hx with dep | tail
          · exact .edge hk original dep
          · exact htodo x (List.mem_cons_of_mem _ tail)
        · intro x hx
          rcases Std.ExtTreeMap.mem_insert.mp hx with cmp | old
          · have eq := Std.LawfulEqCmp.eq_of_compare cmp
            subst eq
            exact hk
          · exact hseen x old
        · exact h
      · next hget' => rw [hget] at hget'; cases hget'
    | case4 rem seen k rest hnc hget ih =>
      unfold Model.reachGo at h
      have hnc' : seen.contains k = false := by
        cases hb : seen.contains k
        · rfl
        · exact absurd hb hnc
      simp only [hnc', Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · next hget' => rw [hget] at hget'; cases hget'
      · exact ih hrem (fun a ha => htodo a (List.mem_cons_of_mem _ ha)) hseen h
  apply go d.cells [seed] {}
  · intro _ _ h; exact h
  · intro x hx
    have eq : x = seed := by simpa using hx
    subst x
    exact .seed
  · intro x hx; simp at hx

/-- Reject a malformed, unresolved, executable, or imported definition
before any destination is created. A previous selection cannot target a
library/builtin cell by shadowing its name. The existing static importer
is also the export validator, so the artifact is attachable. -/
def exportDocument (m : Model) (cell : CellId) : Except String Document := do
  unless m.nativeLibraries && m.nativeExport do throw "Static library export is available in the native editor."
  if LeanData.compilerGraphMarked m.doc then
    throw "Compiler source graphs use the checked source export instead."
  if m.library.any (·.1 == cell) then
    throw "Choose a writable local definition, not a library or builtin."
  let some definition := m.doc.definition? cell |
    throw "The selected local definition no longer exists."
  let candidate := closure m.doc cell
  unless candidate.definition? cell == some definition do
    throw "The local dependency export did not retain the selected definition."
  let cells ← LibraryAttach.validate candidate
  LibraryAttach.disjoint {} m.extraLib.val cells
  return candidate

/-- Every successful export has exactly the checked reachable graph and
the original selected definition; the ordinary static validator governs
which of those graphs may be exported. -/
theorem export_is_closure (m : Model) (cell : CellId) (d : Document)
    (h : exportDocument m cell = .ok d) :
    d = closure m.doc cell ∧
      ∃ definition, m.doc.definition? cell = some definition ∧ d.definition? cell = some definition := by
  unfold exportDocument at h
  simp only [bind, Except.bind, pure, Except.pure, throw] at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · rename_i defn hd
          split at h
          · rename_i retained
            split at h
            · cases h
            · split at h
              · cases h
              · cases h
                exact ⟨rfl, ⟨defn, hd, by simpa using retained⟩⟩
          · cases h
        · cases h
  · cases h

def exportPayload (m : Model) (cell : CellId) : Except String String := do
  -- The destination protection must be able to account for every
  -- declared library path, including paths not currently loaded.
  let _ ← LibraryAttach.paths m.doc
  let d ← exportDocument m cell
  return GidText.write d Builtin.library

theorem export_payload_roundtrip (m : Model) (cell : CellId) (text : String)
    (h : exportPayload m cell = .ok text) :
    GidText.load [] text = .ok (closure m.doc cell) := by
  unfold exportPayload at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · rename_i d hd
      cases h
      rw [GidText.load_write]
      exact congrArg Except.ok (export_is_closure m cell d hd).1

end Progred.StaticLibrary
