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
  /-- Top margin and the height left under it for a pinned pane. -/
  pin : Offset
  available : Pixels
  deriving DecidableEq

/-- How far to move a pane down its row. Once the row has scrolled past
the top margin, a pane that fits stays there until its bottom reaches
the end of the row. A taller pane scrolls with the document. -/
def paneShift (passed : Offset) (available frame body : Pixels) : Offset :=
  if body ≤ available then .ofDevice (min (frame - body).count passed.count.toNat)
  else 0

/-- The outer mark has the full row's height. The inner mark measures the
contents before the row gave both sides the same height. -/
def shiftAt (pin : Offset) (available : Pixels) (mark : Mark) (room : Boxes.Extent)
    (kid : Boxes.Placed Mark) : Offset :=
  match mark, kid with
  | .pane, .mark .paneBody body _ =>
    let dy := paneShift (pin + room.ascent) available room.height body.height
    -- A mark can enclose more than its stated height. Keep the entire
    -- subtree in reach when moving it, including any nested panes.
    if kid.measure.reach.all (fun r => r.bottom.count + dy.count ≤ pin.count + available.count)
      then dy else 0
  | _, _ => 0

mutual
/-- Move pane contents, including their marks, into view. The top margin
is measured from the current baseline. Nested panes see the movement of
their parents. -/
def pinPanes (pin : Offset) (available : Pixels) : Boxes.Placed Mark → Boxes.Placed Mark
  | .shapes room shapes => .shapes room shapes
  | .mark mark room kid =>
    let dy := shiftAt pin available mark room kid
    let made := pinPanes (pin - dy) available kid
    .mark mark room (if dy == 0 then made else .grouped [(⟨0, dy⟩, made)])
  | .group _ kids => .grouped (pinChildren pin available kids)

def pinChildren (pin : Offset) (available : Pixels) :
    List (Point × Boxes.Placed Mark) → List (Point × Boxes.Placed Mark)
  | [] => []
  | (at_, kid) :: rest =>
    (at_, pinPanes (pin - at_.y) available kid) :: pinChildren pin available rest
end

mutual
/-- Pinning moves whole subtrees. Their marks stay in the same order,
and their new positions still have correct measures for hit testing. -/
theorem pinPanes_marks (pin : Offset) (available : Pixels) :
    ∀ p : Boxes.Placed Mark, (pinPanes pin available p).sound = true ∧
      (pinPanes pin available p).rooms.map (·.1) = p.rooms.map (·.1)
  | .shapes .. => by simp [pinPanes, Boxes.Placed.sound, Boxes.Placed.rooms]
  | .mark m room kid => by
    have h := pinPanes_marks (pin - shiftAt pin available m room kid) available kid
    simp only [pinPanes]
    split <;> simp [Boxes.Placed.sound, Boxes.Placed.soundAmong, Boxes.Placed.grouped,
      Boxes.Placed.rooms, Boxes.Placed.roomsAmong, List.map_map, Function.comp_def, h.1, h.2]
  | .group _ kids => by
    have h := pinChildren_marks pin available kids
    exact ⟨Boxes.Placed.grouped_sound _ h.1, by
      simpa only [pinPanes, Boxes.Placed.grouped, Boxes.Placed.rooms] using h.2⟩

theorem pinChildren_marks (pin : Offset) (available : Pixels) :
    ∀ ps : List (Point × Boxes.Placed Mark), Boxes.Placed.soundAmong (pinChildren pin available ps) = true ∧
      (Boxes.Placed.roomsAmong (pinChildren pin available ps)).map (·.1) =
        (Boxes.Placed.roomsAmong ps).map (·.1)
  | [] => by simp [pinChildren, Boxes.Placed.soundAmong, Boxes.Placed.roomsAmong]
  | (at_, kid) :: rest => by
    have h := pinPanes_marks (pin - at_.y) available kid
    have t := pinChildren_marks pin available rest
    simp [pinChildren, Boxes.Placed.soundAmong, Boxes.Placed.roomsAmong, List.map_map,
      Function.comp_def, h.1, h.2, t.1, t.2]
end

/-- Drawing and hit testing use the very same moved boxes. -/
def Fitted.inView (f : Fitted) (pin : Offset) (available : Pixels) : Boxes.Placed Mark :=
  if (Tree.top f.chose).note.panes && 0 < (pin + f.extent.ascent).count && 0 < available.count then
    pinPanes pin available f.placed
  else f.placed

/-- The page as seen by presses, overlays, and the caret. Pieces below
the top margin cannot yet have a pinned pane. -/
def presentedFrom (v : View) (top : Offset) : List Piece → List Piece
  | [] => []
  | p :: ps =>
    if v.pin.count ≤ top.count then p :: ps
    else
      let bottom := top + (p.height : Offset)
      let here := if v.top.count < bottom.count && (Tree.top p.fitted.chose).note.panes then
          let pin := v.pin - (top + p.fitted.extent.ascent)
          let f := { p.fitted with placed := Fitted.inView p.fitted pin v.available }
          { p with fitted := f, room := p.at_.bind f.roomAt }
        else p
      here :: presentedFrom v bottom ps

def Page.presented (page : Page) (v : View) : Page := ⟨presentedFrom v 0 page.pieces⟩

section
open Deui.Boxes

/-- Pinning leaves a room alone or moves it down without passing the
bottom edge of the view. In particular it preserves a missing room. -/
inductive RoomMotion (edge : Int) : Option (Point × Extent) → Option (Point × Extent) → Prop where
  | same (r) : RoomMotion edge r r
  | down (a b : Point) (e : Extent) (lower : a.y.count ≤ b.y.count)
      (fits : b.y.count + e.descent.count ≤ edge) : RoomMotion edge (some (a,e)) (some (b,e))

private def translated (p : Point) (r : Option (Point × Extent)) :=
  r.map fun (a, e) => (a + p, e)

private theorem RoomMotion.translate {x y : Option (Point × Extent)} {edge limit : Int}
    (h : RoomMotion edge x y) (p : Point) (fits : edge + p.y.count ≤ limit) :
    RoomMotion limit (translated p x) (translated p y) := by
  cases h with
  | same => exact .same _
  | down a b e lower inside =>
    simp only [translated, Option.map_some]
    apply RoomMotion.down <;> simp <;> omega

private theorem shiftAt_bounds (pin : Offset) (available : Pixels) (m : Mark) (e : Extent)
    (kid : Boxes.Placed Mark) :
    let dy := shiftAt pin available m e kid
    0 ≤ dy.count ∧ (dy ≠ 0 → ∀ r, kid.measure.reach = some r →
      r.bottom.count + dy.count ≤ pin.count + available.count) := by
  unfold shiftAt
  split
  · dsimp only
    split
    · next h =>
      constructor
      · unfold paneShift; split <;> simp <;> omega
      · intro _ r hr
        simpa [hr] using h
    · simp
  · simp

private def indexed (rs : List (Mark × Point × Extent)) (i : Nat) := rs[i]?.map (·.2)

private theorem moved_room (pin : Offset) (available : Pixels) (m : Mark) (e : Extent)
    (kid : Boxes.Placed Mark) (sound : kid.sound = true) (i : Nat)
    (nonzero : shiftAt pin available m e kid ≠ 0) (moved : Option (Point × Extent))
    (ih : RoomMotion ((pin - shiftAt pin available m e kid).count + available.count)
      (indexed kid.rooms i) moved) :
    let dy := shiftAt pin available m e kid
    RoomMotion (pin.count + available.count) (indexed kid.rooms i) (translated ⟨0, dy⟩ moved) := by
  have bounds := shiftAt_bounds pin available m e kid
  generalize hd : shiftAt pin available m e kid = dy at *
  dsimp only at *
  generalize hr : indexed kid.rooms i = original at *
  cases ih with
  | down a b r lower fits =>
    simp only [translated, Option.map_some]
    apply RoomMotion.down <;> simp at * <;> omega
  | same =>
    cases moved with
    | none => exact .same _
    | some pair =>
      obtain ⟨a,r⟩ := pair
      simp only [translated, Option.map_some]
      obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp hr
      obtain ⟨reach, found, covers⟩ := Placed.over_rooms kid sound x (List.mem_of_getElem? hx)
      have bottom := covers.bottom
      rw [he] at bottom
      have fit := bounds.2 nonzero reach found
      apply RoomMotion.down <;> simp [Reach.of] at * <;> omega

mutual
private theorem pinPanes_room (pin : Offset) (available : Pixels) :
    ∀ p : Boxes.Placed Mark, p.sound = true → ∀ i : Nat,
    RoomMotion (pin.count + available.count) (indexed p.rooms i)
      (indexed (pinPanes pin available p).rooms i)
  | .shapes .., _, _ => .same _
  | .mark m e kid, h, i => by
    simp only [pinPanes, Placed.rooms]
    cases i with
    | zero => exact .same _
    | succ i =>
      have hk : kid.sound = true := h
      have ih := pinPanes_room (pin - shiftAt pin available m e kid) available kid hk i
      split
      · next hz =>
        have eq := eq_of_beq hz
        simpa [indexed, eq] using ih
      · next hz => simpa [indexed, Placed.grouped, Placed.rooms, Placed.roomsAmong, translated,
          Function.comp_def] using moved_room pin available m e kid hk i (by simpa using hz) _ ih
  | .group _ kids, h, i => pinChildren_room pin available kids (Placed.sound_group h).2 i

private theorem pinChildren_room (pin : Offset) (available : Pixels) :
    ∀ ps : List (Point × Boxes.Placed Mark), Placed.soundAmong ps = true → ∀ i : Nat,
    RoomMotion (pin.count + available.count) (indexed (Placed.roomsAmong ps) i)
      (indexed (Placed.roomsAmong (pinChildren pin available ps)) i)
  | [], _, _ => .same _
  | (p, kid) :: rest, h, i => by
    obtain ⟨hk, hr⟩ := Placed.sound_cons h
    have len := congrArg List.length (pinPanes_marks (pin - p.y) available kid).2
    simp only [List.length_map] at len
    simp only [indexed, Placed.roomsAmong, pinChildren]
    by_cases hi : i < kid.rooms.length
    · rw [List.getElem?_append_left (by simpa using hi), List.getElem?_append_left (by simpa [len] using hi)]
      have ih := pinPanes_room (pin - p.y) available kid hk i
      simpa [indexed, translated, Function.comp_def] using
        ih.translate (limit := pin.count + available.count) p (by simp; omega)
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp [len]; omega),
        List.length_map, List.length_map, len]
      exact pinChildren_room pin available rest hr _
end

private theorem presentedFrom_room (v : View) (top : Offset) (edge : Int)
    (limit : 0 < v.available.count → v.pin.count + v.available.count ≤ edge) (ps : List Piece)
    (good : ∀ p ∈ ps, p.fitted.placed.sound = true ∧ p.room = p.at_.bind p.fitted.roomAt) :
    RoomMotion edge (Page.selectedRoomFrom top ps)
      (Page.selectedRoomFrom top (presentedFrom v top ps)) := by
  induction ps generalizing top with
  | nil => exact .same _
  | cons p ps ih =>
    rw [presentedFrom]
    split
    · exact .same _
    have next := ih (top + (p.height : Offset)) (fun q h => good q (List.mem_cons_of_mem _ h))
    dsimp only
    split
    · let base : Point := ⟨0, top + p.fitted.extent.ascent⟩
      let pin := v.pin - base.y
      let f : Fitted := {p.fitted with placed := p.fitted.inView pin v.available}
      have move : RoomMotion edge (translated base p.room)
          (translated base (p.at_.bind f.roomAt)) := by
        obtain ⟨sound, found⟩ := good p (by simp)
        rw [found]
        cases p.at_ with
        | none => exact .same _
        | some i =>
          simp only [Option.bind_some, f, Fitted.roomAt, Fitted.inView]
          split
          · next h =>
            rw [Placed.roomAt_rooms i _ sound, Placed.roomAt_rooms i _ (pinPanes_marks _ _ _).1]
            have bound := limit (by simpa using (Bool.and_eq_true_iff.mp h).2)
            exact (pinPanes_room pin v.available _ sound i).translate base (by simp [pin]; omega)
          · exact .same _
      simp only [Page.selectedRoomFrom]
      change RoomMotion edge (match p.room with
        | some (a,r) => some (a + base,r)
        | none => _) (match p.at_.bind f.roomAt with
        | some (a,r) => some (a + base,r)
        | none => _)
      cases hp : p.room <;> cases hq : p.at_.bind f.roomAt <;>
        simp only [hp, hq, translated, Option.map_none, Option.map_some] at move
      · exact next
      · cases move
      · cases move
      · exact move
    · simp only [Page.selectedRoomFrom]
      cases p.room
      · exact next
      · exact .same _

/-- The selection on a laid out page stays where it was or follows a
pane down as far as the bottom of the view allows. -/
theorem Page.presented_room (s : Setting) (d : Document) (seen : Display.Seen) (sel : Option Selection)
    (v : View) (edge : Int) (limit : 0 < v.available.count → v.pin.count + v.available.count ≤ edge) :
    let page : Page := ⟨Boxed.pieces s d seen sel⟩
    RoomMotion edge page.selectedRoom (page.presented v).selectedRoom := by
  apply presentedFrom_room v 0 edge limit
  intro p hp
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
  exact ⟨(Fitted.of_true _ _).2.2.1, rfl⟩
end

/-- How much of a part shows: all of it, or what's between two heights
from its baseline. -/
inductive Seen where
  | whole
  | between (top bottom pin : Offset) (available : Pixels)
  deriving DecidableEq

/-- How much of a part shows in a view, its top so far down the page: none
of it, all of it, or what's between the view's edges. -/
def seen (v : View) (top : Offset) (f : Fitted) : Option Seen :=
  let bottom : Offset := top + f.extent.height
  if v.bottom.count ≤ top.count || bottom.count ≤ v.top.count then none
  else if v.top.count ≤ top.count && bottom.count ≤ v.bottom.count &&
      (!(Tree.top f.chose).note.panes || v.pin.count ≤ top.count) then some .whole
  else
    let base : Offset := top + f.extent.ascent
    some (.between (v.top - base) (v.bottom - base) (v.pin - base) v.available)

/-- A part drawn, as much of it as shows, from the left end of its
baseline. -/
def Seen.drawn (f : Fitted) : Seen → Scene
  | .whole => f.placed.scene
  | .between top bottom pin available => ((Fitted.inView f pin available).cut top bottom).scene

/-- A part's row in the scene, if any of it shows: what shows of it, at
its baseline. -/
def row (v : View) (top : Offset) (f : Fitted) : Option Scene :=
  (seen v top f).map fun how => .group ⟨0, top + f.extent.ascent⟩ [how.drawn f]

/-- The rows of parts one under another from `top`: one for each part
that shows. Stops as soon as `top` passes the view's bottom. -/
def rows (v : View) : Offset → List Piece → List Scene
  | _, [] => []
  | top, p :: ps =>
    if v.bottom.count ≤ top.count then []
    else (row v top p.fitted).toList ++ rows v (top + p.height) ps

private theorem offset_add_height_ge (top : Offset) (p : Piece) :
    top.count ≤ (top + p.height).count := by
  change top.count ≤ top.count + (p.height.count : Int); omega

theorem rows_of_le (v : View) (top : Offset) (ps : List Piece) (h : v.bottom.count ≤ top.count) :
    rows v top ps = [] := by
  cases ps with
  | nil => rfl
  | cons p ps => simp [rows, h]

theorem rows_cons (v : View) (top : Offset) (p : Piece) (ps : List Piece) :
    rows v top (p :: ps) = (row v top p.fitted).toList ++ rows v (top + p.height) ps := by
  simp only [rows]
  by_cases h : v.bottom.count ≤ top.count
  · simp only [h, ↓reduceIte]
    have hs : seen v top p.fitted = none := by simp [seen, h]
    have hr : row v top p.fitted = none := by simp [row, hs]
    rw [hr, rows_of_le v (top + p.height) ps (Int.le_trans h (offset_add_height_ge top p))]
    rfl
  · simp [h]

/-- How far down the bottom of the last of some parts is, the first's top
at `top`. -/
def past : Offset → List Piece → Offset
  | top, [] => top
  | top, p :: ps => past (top + p.height) ps

theorem rows_append (v : View) (top : Offset) (as bs : List Piece) :
    rows v top (as ++ bs) = rows v top as ++ rows v (past top as) bs := by
  induction as generalizing top with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append, rows_cons, past, ih, List.append_assoc]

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
or another place. Stops as soon as both `top` and `top'` pass their views'
bottoms (no subsequent part can show in either view). -/
def reseen (v v' : View) : Offset → Offset → List Piece → List (Bool × Becomes)
  | _, _, [] => []
  | top, top', p :: ps =>
    if v.bottom.count ≤ top.count && v'.bottom.count ≤ top'.count then []
    else becomes v v' top top' p.fitted :: reseen v v' (top + p.height) (top' + p.height) ps

/-- Each row as it was, with what becomes of it: what the laws are said
of. -/
def reseenOf (v v' : View) : Offset → Offset → List Piece → List (Option Scene × Becomes)
  | _, _, [] => []
  | top, top', p :: ps =>
    if v.bottom.count ≤ top.count && v'.bottom.count ≤ top'.count then []
    else (row v top p.fitted, (becomes v v' top top' p.fitted).2) ::
      reseenOf v v' (top + p.height) (top' + p.height) ps

theorem reseenOf_there (v v' : View) (top top' : Offset) (ps : List Piece) :
    (reseenOf v v' top top' ps).map (fun r => (r.1.isSome, r.2)) = reseen v v' top top' ps := by
  induction ps generalizing top top' with
  | nil => rfl
  | cons p ps ih =>
    simp only [reseenOf, reseen]
    split
    · rfl
    · simp only [List.map_cons, ih]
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
  | cons p ps ih =>
    simp only [reseenOf]
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact (rows_of_le v top (p :: ps) h.1).symm
    · simp only [rows_cons, filterMap_cons_toList, ih]

theorem reseenOf_now (v v' : View) (top top' : Offset) (ps : List Piece) :
    (reseenOf v v' top top' ps).filterMap (fun r => r.2.of r.1) = rows v' top' ps := by
  induction ps generalizing top top' with
  | nil => rfl
  | cons p ps ih =>
    simp only [reseenOf]
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact (rows_of_le v' top' (p :: ps) h.2).symm
    · simp only [rows_cons, filterMap_cons_toList, ih, becomes_of]

/-! ## One edit of the parts (single-pass, early-exit past viewport bottom) -/

def editRowsInsert (v : View) (top : Offset) : Nat → Piece → List Piece → List (Bool × Becomes)
  | i, p, ps =>
    if v.bottom.count ≤ top.count then []
    else
      match i, ps with
      | 0, ps => (false, .drawn (row v top p.fitted)) :: reseen v v top (top + p.height) ps
      | _ + 1, [] => [(false, .drawn (row v top p.fitted))]
      | i + 1, q :: qs => becomes v v top top q.fitted :: editRowsInsert v (top + q.height) i p qs

def editRowsInsertOf (v : View) (top : Offset) : Nat → Piece → List Piece → List (Option Scene × Becomes)
  | i, p, ps =>
    if v.bottom.count ≤ top.count then []
    else
      match i, ps with
      | 0, ps => (none, .drawn (row v top p.fitted)) :: reseenOf v v top (top + p.height) ps
      | _ + 1, [] => [(none, .drawn (row v top p.fitted))]
      | i + 1, q :: qs => (row v top q.fitted, (becomes v v top top q.fitted).2) :: editRowsInsertOf v (top + q.height) i p qs

def editRowsDelete (v : View) (top : Offset) : Nat → List Piece → List (Bool × Becomes)
  | i, ps =>
    if v.bottom.count ≤ top.count then []
    else
      match i, ps with
      | _, [] => []
      | 0, q :: qs => ((seen v top q.fitted).isSome, .drawn none) :: reseen v v (top + q.height) top qs
      | i + 1, q :: qs => becomes v v top top q.fitted :: editRowsDelete v (top + q.height) i qs

def editRowsDeleteOf (v : View) (top : Offset) : Nat → List Piece → List (Option Scene × Becomes)
  | i, ps =>
    if v.bottom.count ≤ top.count then []
    else
      match i, ps with
      | _, [] => []
      | 0, q :: qs => (row v top q.fitted, .drawn none) :: reseenOf v v (top + q.height) top qs
      | i + 1, q :: qs => (row v top q.fitted, (becomes v v top top q.fitted).2) :: editRowsDeleteOf v (top + q.height) i qs

def editRowsUpdate (v : View) (top : Offset) : Nat → List Piece.Edit → List Piece → List (Bool × Becomes)
  | i, es, ps =>
    if v.bottom.count ≤ top.count then []
    else
      match i, ps with
      | _, [] => []
      | 0, q :: qs =>
        let q' := run Piece.edits es q
        ((seen v top q.fitted).isSome, .drawn (row v top q'.fitted)) ::
          reseen v v (top + q.height) (top + q'.height) qs
      | i + 1, q :: qs => becomes v v top top q.fitted :: editRowsUpdate v (top + q.height) i es qs

def editRowsUpdateOf (v : View) (top : Offset) : Nat → List Piece.Edit → List Piece → List (Option Scene × Becomes)
  | i, es, ps =>
    if v.bottom.count ≤ top.count then []
    else
      match i, ps with
      | _, [] => []
      | 0, q :: qs =>
        let q' := run Piece.edits es q
        (row v top q.fitted, .drawn (row v top q'.fitted)) ::
          reseenOf v v (top + q.height) (top + q'.height) qs
      | i + 1, q :: qs => (row v top q.fitted, (becomes v v top top q.fitted).2) :: editRowsUpdateOf v (top + q.height) i es qs

/-- What becomes of each row for one edit of the parts, under a view: a
part that comes is drawn, one that goes isn't, one laid out again is
drawn again, and the rows under it are seen again where they are now. A
part only read again changes nothing. Stops as soon as `top` passes `v.bottom`. -/
def editRows (v : View) (ps : List Piece) : Lists.Edit.of (runs Piece.edits) → List (Bool × Becomes)
  | .insert i p => editRowsInsert v 0 i p ps
  | .delete i => editRowsDelete v 0 i ps
  | .update i es => if Piece.Edit.reads es then [] else editRowsUpdate v 0 i es ps

private theorem editRowsInsertOf_ok (v : View) (top : Offset) (i : Nat) (p : Piece) (ps : List Piece) :
    (editRowsInsertOf v top i p ps).map (fun r => (r.1.isSome, r.2)) = editRowsInsert v top i p ps ∧
      (editRowsInsertOf v top i p ps).filterMap (·.1) = rows v top ps ∧
      (editRowsInsertOf v top i p ps).filterMap (fun r => r.2.of r.1) = rows v top (Lists.insert ps i p) := by
  induction ps generalizing top i with
  | nil =>
    unfold editRowsInsertOf editRowsInsert
    by_cases h : v.bottom.count ≤ top.count
    · simp only [h, ↓reduceIte]
      exact ⟨rfl, rfl, (rows_of_le v top _ h).symm⟩
    · simp only [h, ↓reduceIte]
      cases i with
      | zero => simp [Lists.insert, reseenOf, reseen, rows_cons, filterMap_cons_toList, rows]
      | succ i => simp [Lists.insert, rows_cons, filterMap_cons_toList, rows]
  | cons q qs ih =>
    unfold editRowsInsertOf editRowsInsert
    by_cases h : v.bottom.count ≤ top.count
    · simp only [h, ↓reduceIte]
      exact ⟨rfl, (rows_of_le v top _ h).symm, (rows_of_le v top _ h).symm⟩
    · simp only [h, ↓reduceIte]
      cases i with
      | zero =>
        simp only [Lists.insert, List.map_cons, Option.isSome_none, reseenOf_there,
          filterMap_cons_toList, Option.toList_none, List.nil_append, reseenOf_was, Becomes.of_drawn, reseenOf_now]
        exact ⟨trivial, trivial, (rows_cons v top p (q :: qs)).symm⟩
      | succ i =>
        obtain ⟨h1, h2, h3⟩ := ih (top + q.height) i
        simp only [Lists.insert, List.map_cons, h1, filterMap_cons_toList, h2, h3, becomes_of, rows_cons]
        exact ⟨congrArg (· :: _) (Prod.ext (becomes_there v v top top q.fitted).symm rfl), trivial, trivial⟩

private theorem editRowsDeleteOf_ok (v : View) (top : Offset) (i : Nat) (ps : List Piece) :
    (editRowsDeleteOf v top i ps).map (fun r => (r.1.isSome, r.2)) = editRowsDelete v top i ps ∧
      (editRowsDeleteOf v top i ps).filterMap (·.1) = rows v top ps ∧
      (editRowsDeleteOf v top i ps).filterMap (fun r => r.2.of r.1) = rows v top (Lists.remove ps i) := by
  induction ps generalizing top i with
  | nil =>
    unfold editRowsDeleteOf editRowsDelete
    split <;> exact ⟨rfl, rfl, rfl⟩
  | cons q qs ih =>
    unfold editRowsDeleteOf editRowsDelete
    by_cases h : v.bottom.count ≤ top.count
    · simp only [h, ↓reduceIte]
      exact ⟨rfl, (rows_of_le v top _ h).symm, (rows_of_le v top _ h).symm⟩
    · simp only [h, ↓reduceIte]
      cases i with
      | zero =>
        simp only [Lists.remove, List.map_cons, reseenOf_there, filterMap_cons_toList,
          reseenOf_was, Becomes.of_drawn, Option.toList_none, List.nil_append, reseenOf_now, rows_cons]
        have hthere : (row v top q.fitted).isSome = (seen v top q.fitted).isSome := by simp [row]
        exact ⟨by rw [hthere], trivial, trivial⟩
      | succ i =>
        obtain ⟨h1, h2, h3⟩ := ih (top + q.height) i
        simp only [Lists.remove, List.map_cons, h1, filterMap_cons_toList, h2, h3, becomes_of, rows_cons]
        exact ⟨congrArg (· :: _) (Prod.ext (becomes_there v v top top q.fitted).symm rfl), trivial, trivial⟩

private theorem editRowsUpdateOf_ok (v : View) (top : Offset) (i : Nat) (es : List Piece.Edit) (ps : List Piece) :
    (editRowsUpdateOf v top i es ps).map (fun r => (r.1.isSome, r.2)) = editRowsUpdate v top i es ps ∧
      (editRowsUpdateOf v top i es ps).filterMap (·.1) = rows v top ps ∧
      (editRowsUpdateOf v top i es ps).filterMap (fun r => r.2.of r.1) =
        rows v top (Lists.update (runs Piece.edits) ps i es) := by
  induction ps generalizing top i with
  | nil =>
    unfold editRowsUpdateOf editRowsUpdate
    split <;> exact ⟨rfl, rfl, rfl⟩
  | cons q qs ih =>
    unfold editRowsUpdateOf editRowsUpdate
    by_cases h : v.bottom.count ≤ top.count
    · simp only [h, ↓reduceIte]
      exact ⟨rfl, (rows_of_le v top _ h).symm, (rows_of_le v top _ h).symm⟩
    · simp only [h, ↓reduceIte]
      cases i with
      | zero =>
        simp only [Lists.update, List.map_cons, reseenOf_there, filterMap_cons_toList,
          reseenOf_was, Becomes.of_drawn, reseenOf_now, rows_cons]
        have hthere : (row v top q.fitted).isSome = (seen v top q.fitted).isSome := by simp [row]
        exact ⟨by rw [hthere], trivial, trivial⟩
      | succ i =>
        obtain ⟨h1, h2, h3⟩ := ih (top + q.height) i
        simp only [Lists.update, List.map_cons, h1, filterMap_cons_toList, h2, h3, becomes_of, rows_cons]
        exact ⟨congrArg (· :: _) (Prod.ext (becomes_there v v top top q.fitted).symm rfl), trivial, trivial⟩

/-- A part only read again has the row it had, and is as high. -/
theorem rows_read (v : View) (ps : List Piece) (i : Nat) (es : List Piece.Edit) (reads : Piece.Edit.reads es = true)
    (top : Offset) : rows v top (Lists.update (runs Piece.edits) ps i es) = rows v top ps := by
  induction ps generalizing i top with
  | nil => rfl
  | cons p ps ih =>
    cases i with
    | zero =>
      show rows v top (run Piece.edits es p :: ps) = _
      simp only [rows_cons, Piece.height, Piece.Edit.reads_fitted es p reads]
    | succ i =>
      show rows v top (p :: Lists.update (runs Piece.edits) ps i es) = _
      simp only [rows_cons, ih]

/-- **One edit's rows.** The edits made of what becomes of each row take
the rows of the parts as they were to the rows of the parts after the
edit. -/
theorem editRows_ok (at_ : Point) (v : View) (ps : List Piece) (e : Lists.Edit.of (runs Piece.edits)) :
    run sceneEdits (edits 0 (editRows v ps e)) (.group at_ (rows v 0 ps)) =
      .group at_ (rows v 0 (Lists.edit (runs Piece.edits) e ps)) := by
  cases e with
  | insert i p =>
    obtain ⟨h1, h2, h3⟩ := editRowsInsertOf_ok v 0 i p ps
    have law := edits_ok at_ [] (editRowsInsertOf v 0 i p ps)
    simp only [List.length_nil, List.nil_append, h1, h2, h3] at law
    exact law
  | delete i =>
    obtain ⟨h1, h2, h3⟩ := editRowsDeleteOf_ok v 0 i ps
    have law := edits_ok at_ [] (editRowsDeleteOf v 0 i ps)
    simp only [List.length_nil, List.nil_append, h1, h2, h3] at law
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
      obtain ⟨h1, h2, h3⟩ := editRowsUpdateOf_ok v 0 i es ps
      have law := edits_ok at_ [] (editRowsUpdateOf v 0 i es ps)
      simp only [List.length_nil, List.nil_append, h1, h2, h3] at law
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
  edits 0 ((reseen v ⟨0, 0, 0, 0⟩ 0 0 was).map (fun r => (r.1, Becomes.drawn none)) ++
    (rows v' 0 now).map fun s => (false, Becomes.drawn (some s)))

theorem afresh_ok (at_ : Point) (v v' : View) (was now : List Piece) :
    run sceneEdits (afresh v v' was now) (.group at_ (rows v 0 was)) = .group at_ (rows v' 0 now) := by
  have law := edits_ok at_ []
    ((reseenOf v ⟨0, 0, 0, 0⟩ 0 0 was).map (fun r => (r.1, Becomes.drawn none)) ++
      (rows v' 0 now).map fun s => (none, Becomes.drawn (some s)))
  have there : ((reseenOf v ⟨0, 0, 0, 0⟩ 0 0 was).map (fun r => (r.1, Becomes.drawn none))).map (fun r => (r.1.isSome, r.2)) =
      (reseen v ⟨0, 0, 0, 0⟩ 0 0 was).map (fun r => (r.1, Becomes.drawn none)) := by
    rw [← reseenOf_there]
    simp only [List.map_map]
    rfl
  have old : ((reseenOf v ⟨0, 0, 0, 0⟩ 0 0 was).map (fun r => (r.1, Becomes.drawn none))).filterMap (·.1) = rows v 0 was := by
    rw [← reseenOf_was v ⟨0, 0, 0, 0⟩ 0 0 was, List.filterMap_map]
    rfl
  have gone : ((reseenOf v ⟨0, 0, 0, 0⟩ 0 0 was).map (fun r => (r.1, Becomes.drawn none))).filterMap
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
