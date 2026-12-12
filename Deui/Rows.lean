import Deui.Scene

/-!
A group's children, each of which is there or isn't, taken from what they
were to what they are. What's said of each is what becomes of it: it stays
as it is, it's moved, or it's drawn again, there or not. The edits are made
from that alone, and never from what was drawn: nothing here looks at a
scene to find what changed in it.
-/

namespace Deui.Rows

open Deui

/-- What becomes of a child that's there or isn't. -/
inductive Becomes where
  /-- As it was, there or not. -/
  | same
  /-- As it was, moved, if it was there. -/
  | moved (by_ : Point)
  /-- Drawn again: this, or nothing. -/
  | drawn (now : Option Scene)

/-- A child after what becomes of it. -/
def Becomes.of : Becomes → Option Scene → Option Scene
  | .same, was => was
  | .moved by_, was => was.map (·.translate by_)
  | .drawn now, _ => now

@[simp] theorem Becomes.of_same (was : Option Scene) : Becomes.same.of was = was := rfl
@[simp] theorem Becomes.of_moved (by_ : Point) (was : Option Scene) :
    (Becomes.moved by_).of was = was.map (·.translate by_) := rfl
@[simp] theorem Becomes.of_drawn (now was : Option Scene) : (Becomes.drawn now).of was = now := rfl

/-- The edits to a group whose children from position `at_` on are the
ones that were there: for each, whether it was there, and what becomes of
it. One that stays makes no edit. -/
def edits : Nat → List (Bool × Becomes) → List SceneEdit
  | _, [] => []
  | at_, (there, .same) :: rest => edits (if there then at_ + 1 else at_) rest
  | at_, (true, .moved by_) :: rest => .update at_ (.translate by_) :: edits (at_ + 1) rest
  | at_, (false, .moved _) :: rest => edits at_ rest
  | at_, (there, .drawn now) :: rest =>
    (if there then [.delete at_] else []) ++
      (match now with
        | some s => .insert at_ s :: edits (at_ + 1) rest
        | none => edits at_ rest)

theorem remove_append {A : Type} (pre : List A) (x : A) (xs : List A) :
    Lists.remove (pre ++ x :: xs) pre.length = pre ++ xs := by
  induction pre with
  | nil => rfl
  | cons p pre ih => exact congrArg (p :: ·) ih

theorem insert_append {A : Type} (pre : List A) (x : A) (xs : List A) :
    Lists.insert (pre ++ xs) pre.length x = pre ++ x :: xs := by
  induction pre with
  | nil => cases xs <;> rfl
  | cons p pre ih => exact congrArg (p :: ·) ih

theorem modify_append {A : Type} (pre : List A) (x : A) (xs : List A) (f : A → A) :
    (pre ++ x :: xs).modify pre.length f = pre ++ f x :: xs := by
  induction pre with
  | nil => rfl
  | cons p pre ih => simpa using ih

/-- **The edits take the children that were there to the ones that are.**
`rows` is every child with what becomes of it; the group's children are
the ones that are there, after `pre`. -/
theorem edits_ok (at_ : Point) (pre : List Scene) (rows : List (Option Scene × Becomes)) :
    run sceneEdits (edits pre.length (rows.map fun r => (r.1.isSome, r.2))) (.group at_ (pre ++ rows.filterMap (·.1))) =
      .group at_ (pre ++ rows.filterMap fun r => r.2.of r.1) := by
  induction rows generalizing pre with
  | nil => rfl
  | cons r rows ih =>
    obtain ⟨was, becomes⟩ := r
    cases becomes with
    | same =>
      cases was with
      | none => exact ih pre
      | some s =>
        have h := ih (pre ++ [s])
        simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at h
        exact h
    | moved by_ =>
      cases was with
      | none => exact ih pre
      | some s =>
        have h := ih (pre ++ [s.translate by_])
        simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at h
        show run sceneEdits _ (SceneEdit.apply (.update pre.length (.translate by_)) (.group at_ (pre ++ s :: _))) = _
        simp only [SceneEdit.apply, modify_append]
        exact h
    | drawn now =>
      have gone : ∀ rest : List SceneEdit,
          run sceneEdits ((if was.isSome then [SceneEdit.delete pre.length] else []) ++ rest)
              (.group at_ (pre ++ (was.toList ++ rows.filterMap (·.1)))) =
            run sceneEdits rest (.group at_ (pre ++ rows.filterMap (·.1))) := by
        intro rest
        cases was with
        | none => rfl
        | some s =>
          show run sceneEdits rest (SceneEdit.apply (.delete pre.length) (.group at_ (pre ++ s :: _))) = _
          simp only [SceneEdit.apply, remove_append]
          rfl
      have start : (pre ++ ((was, Becomes.drawn now) :: rows).filterMap (·.1)) =
          pre ++ (was.toList ++ rows.filterMap (·.1)) := by
        cases was <;> rfl
      show run sceneEdits ((if was.isSome then [SceneEdit.delete pre.length] else []) ++ _) _ = _
      rw [start, gone]
      cases now with
      | none => exact ih pre
      | some s =>
        have h := ih (pre ++ [s])
        simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at h
        show run sceneEdits _ (SceneEdit.apply (.insert pre.length s) (.group at_ (pre ++ _))) = _
        simp only [SceneEdit.apply, insert_append]
        exact h

end Deui.Rows
