import Progred.Laid
import Deui.Rows

/-!
The page's parts on the screen, as an incremental function of the parts
and of what of the page the window shows. A part in view has a row in the
scene, and one out of view has none. A part all in view is drawn whole;
one partly in view is cut to what shows.

Its derivative says what the screen is to do, from what changed: a part
laid out again is drawn again, the rows under one whose height changed
are moved, a part only read again for the selection is left alone, and a
scroll draws again only the parts at the window's edges. Nothing here
compares a scene with what it was: what becomes of a row is worked out
from how much of its part showed and how much shows now, which is
arithmetic on its place.

`parts_ok` says the edits take the scene that was on the screen to the
scene of the parts as they are, drawn from nothing.
-/

namespace Progred.Boxed

open Deui Deui.Rows

/-- What of the page shows: what's between two heights down it. -/
structure View where
  top : Offset
  bottom : Offset
  deriving DecidableEq

/-- How much of a part shows: all of it, or what's between two heights
from its baseline. -/
inductive Seen where
  | whole
  | between (top bottom : Offset)
  deriving DecidableEq

/-- How much of a part shows in a view, its top so far down the page: none
of it, all of it, or what's between the view's edges. -/
def seen (v : View) (top : Offset) (f : Fitted) : Option Seen :=
  let bottom : Offset := top + f.extent.height
  if v.bottom.count ≤ top.count || bottom.count ≤ v.top.count then none
  else if v.top.count ≤ top.count && bottom.count ≤ v.bottom.count then some .whole
  else
    let base : Offset := top + f.extent.ascent
    some (.between (v.top - base) (v.bottom - base))

/-- A part drawn, as much of it as shows, from the left end of its
baseline. -/
def Seen.drawn (f : Fitted) : Seen → Scene
  | .whole => f.placed.scene
  | .between top bottom => (f.placed.cut top bottom).scene

/-- A part's row in the scene, if any of it shows: what shows of it, at
its baseline. -/
def row (v : View) (top : Offset) (f : Fitted) : Option Scene :=
  (seen v top f).map fun how => .group ⟨0, top + f.extent.ascent⟩ [how.drawn f]

/-- The rows of parts one under another from `top`: one for each part
that shows. -/
def rows (v : View) : Offset → List Piece → List Scene
  | _, [] => []
  | top, p :: ps => (row v top p.fitted).toList ++ rows v (top + p.height) ps

/-- How far down the bottom of the last of some parts is, the first's top
at `top`. -/
def past : Offset → List Piece → Offset
  | top, [] => top
  | top, p :: ps => past (top + p.height) ps

theorem rows_append (v : View) (top : Offset) (as bs : List Piece) :
    rows v top (as ++ bs) = rows v top as ++ rows v (past top as) bs := by
  induction as generalizing top with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append, rows, past, ih, List.append_assoc]

/-! ## What becomes of a row -/

/-- What becomes of a part's row when the view or the part's place
changes, the part as it was; and whether it had one. As much showing as
did, the row stays, or moves with the part; else it's drawn again. -/
def becomes (v v' : View) (top top' : Offset) (f : Fitted) : Bool × Becomes :=
  let was := seen v top f
  let now := seen v' top' f
  (was.isSome,
    if now = was then (if top' = top then .same else .moved ⟨0, top' - top⟩) else .drawn (row v' top' f))

theorem becomes_there (v v' : View) (top top' : Offset) (f : Fitted) :
    (becomes v v' top top' f).1 = (row v top f).isSome := by
  simp [becomes, row]

/-- And what becomes of it is the row the part has now. -/
theorem becomes_of (v v' : View) (top top' : Offset) (f : Fitted) :
    (becomes v v' top top' f).2.of (row v top f) = row v' top' f := by
  simp only [becomes]
  split
  · rename_i same
    split
    · rename_i still
      subst still
      simp only [Becomes.of_same, row, same]
    · simp only [Becomes.of_moved, row, same]
      cases seen v top f with
      | none => rfl
      | some how =>
        simp only [Option.map_some, Scene.translate]
        congr 2
        show Point.mk _ _ = Point.mk _ _
        congr 1 <;> (apply Offset.ext; simp <;> omega)
  · rfl

/-- What becomes of each row of parts one under another, for another view
or another place. -/
def reseen (v v' : View) : Offset → Offset → List Piece → List (Bool × Becomes)
  | _, _, [] => []
  | top, top', p :: ps => becomes v v' top top' p.fitted :: reseen v v' (top + p.height) (top' + p.height) ps

/-- Each row as it was, with what becomes of it: what the laws are said
of. -/
def reseenOf (v v' : View) : Offset → Offset → List Piece → List (Option Scene × Becomes)
  | _, _, [] => []
  | top, top', p :: ps =>
    (row v top p.fitted, (becomes v v' top top' p.fitted).2) :: reseenOf v v' (top + p.height) (top' + p.height) ps

theorem reseenOf_there (v v' : View) (top top' : Offset) (ps : List Piece) :
    (reseenOf v v' top top' ps).map (fun r => (r.1.isSome, r.2)) = reseen v v' top top' ps := by
  induction ps generalizing top top' with
  | nil => rfl
  | cons p ps ih =>
    simp only [reseenOf, reseen, List.map_cons, ih]
    congr 1
    exact Prod.ext (becomes_there v v' top top' p.fitted).symm rfl

theorem filterMap_cons_toList {A B : Type} (f : A → Option B) (x : A) (xs : List A) :
    (x :: xs).filterMap f = (f x).toList ++ xs.filterMap f := by
  simp only [List.filterMap_cons]
  cases f x <;> rfl

theorem reseenOf_was (v v' : View) (top top' : Offset) (ps : List Piece) :
    (reseenOf v v' top top' ps).filterMap (·.1) = rows v top ps := by
  induction ps generalizing top top' with
  | nil => rfl
  | cons p ps ih => simp only [reseenOf, rows, filterMap_cons_toList, ih]

theorem reseenOf_now (v v' : View) (top top' : Offset) (ps : List Piece) :
    (reseenOf v v' top top' ps).filterMap (fun r => r.2.of r.1) = rows v' top' ps := by
  induction ps generalizing top top' with
  | nil => rfl
  | cons p ps ih => simp only [reseenOf, rows, filterMap_cons_toList, ih, becomes_of]

/-! ## One edit of the parts -/

/-- What becomes of each row for one edit of the parts, under a view: a
part that comes is drawn, one that goes isn't, one laid out again is
drawn again, and the rows under it are seen again where they are now. A
part only read again changes nothing. -/
def editRows (v : View) (ps : List Piece) : Lists.Edit.of (runs Piece.edits) → List (Bool × Becomes)
  | .insert i p =>
    let before := ps.take i
    let top := past 0 before
    reseen v v 0 0 before ++ (false, .drawn (row v top p.fitted)) :: reseen v v top (top + p.height) (ps.drop i)
  | .delete i =>
    let before := ps.take i
    let top := past 0 before
    match ps.drop i with
    | [] => []
    | q :: after =>
      reseen v v 0 0 before ++ ((seen v top q.fitted).isSome, .drawn none) :: reseen v v (top + q.height) top after
  | .update i es =>
    if Piece.Edit.reads es then []
    else
      let before := ps.take i
      let top := past 0 before
      match ps.drop i with
      | [] => []
      | q :: after =>
        let q' := run Piece.edits es q
        reseen v v 0 0 before ++ ((seen v top q.fitted).isSome, .drawn (row v top q'.fitted)) ::
          reseen v v (top + q.height) (top + q'.height) after

theorem remove_split {A : Type} (xs : List A) (i : Nat) : Lists.remove xs i = xs.take i ++ (xs.drop i).drop 1 := by
  induction xs generalizing i with
  | nil => simp [Lists.remove]
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => simp [Lists.remove, ih]

theorem update_split (ce : EditStructure) (xs : List ce.Value) (i : Nat) (d : ce.Edit) :
    Lists.update ce xs i d = xs.take i ++ (match xs.drop i with | [] => [] | q :: after => ce.apply d q :: after) := by
  induction xs generalizing i with
  | nil => simp [Lists.update]
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => simp [Lists.update, ih]

/-- A part only read again has the row it had, and is as high. -/
theorem rows_read (v : View) (ps : List Piece) (i : Nat) (es : List Piece.Edit) (reads : Piece.Edit.reads es = true)
    (top : Offset) : rows v top (Lists.update (runs Piece.edits) ps i es) = rows v top ps := by
  induction ps generalizing i top with
  | nil => rfl
  | cons p ps ih =>
    cases i with
    | zero =>
      show rows v top (run Piece.edits es p :: ps) = _
      simp only [rows, Piece.height, Piece.Edit.reads_fitted es p reads]
    | succ i =>
      show rows v top (p :: Lists.update (runs Piece.edits) ps i es) = _
      simp only [rows, ih]

/-- **One edit's rows.** The edits made of what becomes of each row take
the rows of the parts as they were to the rows of the parts after the
edit. -/
theorem editRows_ok (at_ : Point) (v : View) (ps : List Piece) (e : Lists.Edit.of (runs Piece.edits)) :
    run sceneEdits (edits 0 (editRows v ps e)) (.group at_ (rows v 0 ps)) =
      .group at_ (rows v 0 (Lists.edit (runs Piece.edits) e ps)) := by
  cases e with
  | insert i p =>
    have law := edits_ok at_ []
      (reseenOf v v 0 0 (ps.take i) ++ (none, .drawn (row v (past 0 (ps.take i)) p.fitted)) ::
        reseenOf v v (past 0 (ps.take i)) (past 0 (ps.take i) + p.height) (ps.drop i))
    simp only [List.map_append, List.map_cons, reseenOf_there, List.filterMap_append, filterMap_cons_toList,
      reseenOf_was, reseenOf_now, List.nil_append, List.length_nil, Option.isSome_none, Becomes.of_drawn,
      Option.toList_none] at law
    show run sceneEdits (edits 0 (editRows v ps (.insert i p))) _ = .group at_ (rows v 0 (Lists.insert ps i p))
    rw [Lists.insert_take_drop, rows_append]
    simp only [editRows, rows]
    rw [← rows_append, List.take_append_drop] at law
    exact law
  | delete i =>
    show run sceneEdits (edits 0 (editRows v ps (.delete i))) _ = .group at_ (rows v 0 (Lists.remove ps i))
    rw [remove_split]
    simp only [editRows]
    cases tail : ps.drop i with
    | nil =>
      have whole : ps.take i = ps := by
        have := List.take_append_drop i ps
        rw [tail, List.append_nil] at this
        exact this
      simp only [List.drop_nil, List.append_nil, whole]
      rfl
    | cons q after =>
      have law := edits_ok at_ []
        (reseenOf v v 0 0 (ps.take i) ++ (row v (past 0 (ps.take i)) q.fitted, .drawn none) ::
          reseenOf v v (past 0 (ps.take i) + q.height) (past 0 (ps.take i)) after)
      simp only [List.map_append, List.map_cons, reseenOf_there, List.filterMap_append, filterMap_cons_toList,
        reseenOf_was, reseenOf_now, List.nil_append, List.length_nil, Becomes.of_drawn, Option.toList_none] at law
      have was : rows v 0 ps = rows v 0 (ps.take i) ++
          ((row v (past 0 (ps.take i)) q.fitted).toList ++ rows v (past 0 (ps.take i) + q.height) after) := by
        conv => lhs; rw [← List.take_append_drop i ps, tail, rows_append]
        rfl
      have there : (row v (past 0 (ps.take i)) q.fitted).isSome = (seen v (past 0 (ps.take i)) q.fitted).isSome := by
        simp [row]
      rw [was]
      simp only [List.drop_succ_cons, List.drop_zero, rows_append]
      rw [there] at law
      exact law
  | update i es =>
    show run sceneEdits (edits 0 (editRows v ps (.update i es))) _ =
      .group at_ (rows v 0 (Lists.update (runs Piece.edits) ps i es))
    simp only [editRows]
    cases reads : Piece.Edit.reads es with
    | true =>
      rw [rows_read v ps i es reads]
      rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [update_split]
      cases tail : ps.drop i with
      | nil =>
        have whole : ps.take i = ps := by
          have := List.take_append_drop i ps
          rw [tail, List.append_nil] at this
          exact this
        simp only [List.append_nil, whole]
        rfl
      | cons q after =>
        have law := edits_ok at_ []
          (reseenOf v v 0 0 (ps.take i) ++
            (row v (past 0 (ps.take i)) q.fitted, .drawn (row v (past 0 (ps.take i)) (run Piece.edits es q).fitted)) ::
              reseenOf v v (past 0 (ps.take i) + q.height) (past 0 (ps.take i) + (run Piece.edits es q).height) after)
        simp only [List.map_append, List.map_cons, reseenOf_there, List.filterMap_append, filterMap_cons_toList,
          reseenOf_was, reseenOf_now, List.nil_append, List.length_nil, Becomes.of_drawn] at law
        have was : rows v 0 ps = rows v 0 (ps.take i) ++
            ((row v (past 0 (ps.take i)) q.fitted).toList ++ rows v (past 0 (ps.take i) + q.height) after) := by
          conv => lhs; rw [← List.take_append_drop i ps, tail, rows_append]
          rfl
        have there : (row v (past 0 (ps.take i)) q.fitted).isSome = (seen v (past 0 (ps.take i)) q.fitted).isSome := by
          simp [row]
        rw [was]
        simp only [rows_append]
        rw [there] at law
        exact law

/-! ## A run of edits, and another view -/

/-- The edits to the rows for a run of edits of the parts, one after
another, and the parts after them. -/
def runRows (v : View) : List Piece → List (Lists.Edit.of (runs Piece.edits)) → List SceneEdit × List Piece
  | ps, [] => ([], ps)
  | ps, e :: es =>
    let rest := runRows v (Lists.edit (runs Piece.edits) e ps) es
    (edits 0 (editRows v ps e) ++ rest.1, rest.2)

theorem runRows_ok (at_ : Point) (v : View) (ps : List Piece) (es : List (Lists.Edit.of (runs Piece.edits))) :
    (runRows v ps es).2 = Pieces.apply es ps ∧
      run sceneEdits (runRows v ps es).1 (.group at_ (rows v 0 ps)) = .group at_ (rows v 0 (Pieces.apply es ps)) := by
  induction es generalizing ps with
  | nil => exact ⟨rfl, rfl⟩
  | cons e es ih =>
    obtain ⟨parts, scene⟩ := ih (Lists.edit (runs Piece.edits) e ps)
    refine ⟨parts, ?_⟩
    show run sceneEdits (edits 0 (editRows v ps e) ++ _) _ = _
    rw [run_append, editRows_ok]
    exact scene

/-- The edits that draw the parts afresh: every row that was there goes,
and every row there is comes. -/
def afresh (v v' : View) (was now : List Piece) : List SceneEdit :=
  edits 0 ((reseen v ⟨0, 0⟩ 0 0 was).map (fun r => (r.1, Becomes.drawn none)) ++
    (rows v' 0 now).map fun s => (false, Becomes.drawn (some s)))

theorem afresh_ok (at_ : Point) (v v' : View) (was now : List Piece) :
    run sceneEdits (afresh v v' was now) (.group at_ (rows v 0 was)) = .group at_ (rows v' 0 now) := by
  have law := edits_ok at_ []
    ((reseenOf v ⟨0, 0⟩ 0 0 was).map (fun r => (r.1, Becomes.drawn none)) ++
      (rows v' 0 now).map fun s => (none, Becomes.drawn (some s)))
  have there : ((reseenOf v ⟨0, 0⟩ 0 0 was).map (fun r => (r.1, Becomes.drawn none))).map (fun r => (r.1.isSome, r.2)) =
      (reseen v ⟨0, 0⟩ 0 0 was).map (fun r => (r.1, Becomes.drawn none)) := by
    rw [← reseenOf_there]
    simp only [List.map_map]
    rfl
  have old : ((reseenOf v ⟨0, 0⟩ 0 0 was).map (fun r => (r.1, Becomes.drawn none))).filterMap (·.1) = rows v 0 was := by
    rw [← reseenOf_was v ⟨0, 0⟩ 0 0 was, List.filterMap_map]
    rfl
  have gone : ((reseenOf v ⟨0, 0⟩ 0 0 was).map (fun r => (r.1, Becomes.drawn none))).filterMap
      (fun r => r.2.of r.1) = [] := by
    rw [List.filterMap_map]
    exact List.filterMap_eq_nil_iff.mpr fun _ _ => rfl
  have come : ((rows v' 0 now).map fun s => ((none : Option Scene), Becomes.drawn (some s))).filterMap
      (fun r => r.2.of r.1) = rows v' 0 now := by
    rw [List.filterMap_map]
    show (rows v' 0 now).filterMap some = _
    exact List.filterMap_some
  have none_ : ((rows v' 0 now).map fun s => ((none : Option Scene), Becomes.drawn (some s))).filterMap (·.1) = [] := by
    rw [List.filterMap_map]
    exact List.filterMap_eq_nil_iff.mpr fun _ _ => rfl
  simp only [List.map_append, List.filterMap_append, there, old, gone, come, none_, List.nil_append,
    List.append_nil, List.length_nil, List.map_map] at law
  exact law

/-- How many edits of the parts are answered one at a time: each asks
every part where it is, so past a few it costs less to draw the parts
afresh. -/
def few : Nat := 16

/-- **The page's parts on the screen**, as an incremental function of
what of the page shows and the parts: one row for each part that shows.
Its derivative answers a few edits of the parts one at a time, and then a
change of the view; more than a few, by drawing afresh. -/
def parts : Inc (prod (latest View) Pieces) (runs sceneEdits) where
  f a := .group ⟨0, 0⟩ (rows a.1 0 a.2)
  df a d :=
    let v : View := a.1
    let v' : View := d.1
    if few < d.2.length then afresh v v' a.2 (Pieces.apply d.2 a.2)
    else
      let made := runRows v a.2 d.2
      if v' = v then made.1 else made.1 ++ edits 0 (reseen v v' 0 0 made.2)

/-- **The edits take the parts on the screen to the parts as they are**,
drawn from nothing for the view there is. -/
theorem parts_ok : parts.ok := by
  rintro ⟨(v : View), (ps : List Piece)⟩ ⟨(v' : View), es⟩
  show run sceneEdits (parts.df (v, ps) (v', es)) (.group ⟨0, 0⟩ (rows v 0 ps)) = .group ⟨0, 0⟩ (rows v' 0 (Pieces.apply es ps))
  simp only [parts]
  split
  · exact afresh_ok _ v v' ps _
  · obtain ⟨after, scene⟩ := runRows_ok ⟨0, 0⟩ v ps es
    split
    · rename_i same
      rw [same]
      exact scene
    · rw [run_append, scene, after]
      have law := edits_ok ⟨0, 0⟩ [] (reseenOf v v' 0 0 (Pieces.apply es ps))
      simp only [reseenOf_there, reseenOf_was, reseenOf_now, List.nil_append, List.length_nil] at law
      exact law

end Progred.Boxed
