import Deui.Box

/-!
Where the arrow keys stop, worked out from the boxes that were chosen and
not from where they landed. A `Chosen` has no places in it, so nothing
here can read one.

Marked boxes are the stops. They're folded into lines as the layout puts
them: a column's boxes one after another, a row's line by line. A value
comes before what's inside it. Where what's inside takes one line the
value is on that line; where it takes several it's a block, and the
value has an entry line above the block's first, which moves nothing
beside it.

Left and Right go through every stop in reading order. Up and Down go to
the first stop of the line above or below.
-/

namespace Deui.Boxes

variable {M P T : Type}

/-- A value whose contents take several lines, on the line its first is
drawn on. -/
structure Block (P : Type) where
  /-- The stops on the drawn line, from the block on. -/
  drawn : List P
  /-- The block's entry lines, counted up from the drawn line. -/
  entries : List (List P)
  /-- The entry line the stops before the block join. -/
  attach : Nat
  deriving Repr

/-- The stops on one drawn line. `lead` are those before its first block:
all of them where it has none. -/
structure Row (P : Type) where
  lead : List P := []
  block : Option (Block P) := none
  deriving Repr

instance : Inhabited (Row P) := ⟨{}⟩

/-- A box's stops by drawn line, and which of the lines its baseline is
on. -/
structure Lines (P : Type) where
  baseline : Nat
  rows : List (Row P)
  deriving Repr

instance : Inhabited (Lines P) := ⟨⟨0, []⟩⟩

/-- Lines joined each to each, what's left of the longer kept. -/
def joinEach : List (List P) → List (List P) → List (List P)
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a ++ b) :: joinEach as bs

/-- Stops put at the start of a line by its position, or on a line of
their own where there's none there. -/
def attachTo : Nat → List P → List (List P) → List (List P)
  | _, stops, [] => [stops]
  | 0, stops, line :: rest => (stops ++ line) :: rest
  | n + 1, stops, line :: rest => line :: attachTo n stops rest

/-- A drawn line and what's drawn after it on the same line. Blocks side
by side share their entry lines. -/
def Row.append (a b : Row P) : Row P :=
  match a.block, b.block with
  | none, block => ⟨a.lead ++ b.lead, block⟩
  | some x, none => ⟨a.lead, some { x with drawn := x.drawn ++ b.lead }⟩
  | some x, some y =>
    ⟨a.lead, some ⟨x.drawn ++ b.lead ++ y.drawn, joinEach x.entries y.entries, x.attach⟩⟩

/-- A drawn line's lines of stops: its block's entry lines from the top,
the stops before the block on the one they join, then the drawn line. -/
def Row.lines (r : Row P) : List (List P) :=
  match r.block with
  | none => [r.lead]
  | some block => (attachTo block.attach r.lead block.entries).reverse ++ [block.drawn]

/-- Drawn lines joined each to each. -/
def joinRows : List (Row P) → List (Row P) → List (Row P)
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => a.append b :: joinRows as bs

/-- Drawn lines joined to others from the line at `offset` on. -/
def joinRowsAt : Nat → List (Row P) → List (Row P) → List (Row P)
  | _, rows, [] => rows
  | 0, rows, next => joinRows rows next
  | n + 1, [], next => {} :: joinRowsAt n [] next
  | n + 1, row :: rows, next => row :: joinRowsAt n rows next

namespace Lines

/-- One stop. -/
def stop (p : P) : Lines P := ⟨0, [{ lead := [p] }]⟩

/-- Two boxes side by side with their baselines level: their lines
joined, the baselines' to each other. -/
def beside (a b : Lines P) : Lines P :=
  let baseline := max a.baseline b.baseline
  let rows := if a.rows.isEmpty then a.rows else List.replicate (baseline - a.baseline) ({} : Row P) ++ a.rows
  ⟨baseline, joinRowsAt (baseline - b.baseline) rows b.rows⟩

/-- Boxes side by side with their baselines level. -/
def besides (boxes : List (Lines P)) : Lines P := boxes.foldl beside ⟨0, []⟩

/-- Boxes side by side with their tops level: their lines joined from
the first. -/
def tops (baseline : Nat) (boxes : List (Lines P)) : Lines P :=
  ⟨baseline, boxes.foldl (fun rows box => joinRowsAt 0 rows box.rows) []⟩

/-- Boxes one under another: each one's lines after the last's. The
baseline is `on`'s. -/
def under (above : List (Lines P)) (on : Lines P) (below : List (Lines P)) : Lines P :=
  let rows := above.flatMap (·.rows)
  ⟨rows.length + on.baseline, rows ++ on.rows ++ below.flatMap (·.rows)⟩

/-- A value's stop put before its contents: on their line where they
take one, else on an entry line above the block they are. A value
directly around a block shares the block's topmost entry line, unless
something's drawn before the block. -/
def enclosed (p : P) (l : Lines P) : Lines P :=
  match l.rows with
  | [] => stop p
  | row :: rest =>
    match row.block with
    | none =>
      if rest.isEmpty then ⟨l.baseline, [{ lead := p :: row.lead }]⟩
      else ⟨l.baseline, { block := some ⟨row.lead, [[p]], 0⟩ } :: rest⟩
    | some block =>
      let entries := if row.lead.isEmpty then block.entries
        else attachTo block.attach row.lead block.entries ++ [[]]
      ⟨l.baseline, { block := some ⟨block.drawn, attachTo (entries.length - 1) [p] entries, entries.length - 1⟩ } :: rest⟩

/-- The lines of stops from the top, each in reading order. -/
def flat (l : Lines P) : List (List P) := (l.rows.flatMap Row.lines).filter (!·.isEmpty)

/-- Every stop in reading order. -/
def order (l : Lines P) : List P := l.flat.flatten

end Lines

mutual
/-- A box's stops by line, reading each slot as the lines of the
value in it. Keep drawn rows and their baseline until the boxes are joined. -/
@[specialize] def Box.stopsBy (stopOf : M → Option P) (slot : Nat → Lines P) : Box M → Lines P
  | .leaf _ _ => ⟨0, []⟩
  | .row .baseline _ kids => .besides (Box.stopsEachBy stopOf slot kids)
  | .row .center _ kids => .tops 0 (Box.stopsEachBy stopOf slot kids)
  | .rowTop _ before on after =>
    let middle := on.stopsBy stopOf slot
    .tops middle.baseline (Box.stopsEachBy stopOf slot before ++ middle :: Box.stopsEachBy stopOf slot after)
  | .column _ above on below =>
    .under (Box.stopsEachBy stopOf slot above) (on.stopsBy stopOf slot) (Box.stopsEachBy stopOf slot below)
  | .layers kids => .besides (Box.stopsEachBy stopOf slot kids)
  | .pad _ _ _ _ kid => kid.stopsBy stopOf slot
  | .center kid => kid.stopsBy stopOf slot
  | .flow _ _ kids => .besides (Box.stopsEachBy stopOf slot kids)
  | .either [] last => last.stopsBy stopOf slot
  | .either (first :: _) _ => first.stopsBy stopOf slot
  | .marked mark kid _ =>
    match stopOf mark with
    | some p => (kid.stopsBy stopOf slot).enclosed p
    | none => kid.stopsBy stopOf slot
  | .slot i _ _ _ => slot i

@[specialize] def Box.stopsEachBy (stopOf : M → Option P) (slot : Nat → Lines P) : List (Box M) → List (Lines P)
  | [] => []
  | b :: rest => b.stopsBy stopOf slot :: Box.stopsEachBy stopOf slot rest
end

/-- The stops of a whole box. An unfilled slot has no stops. -/
abbrev Box.stops (stopOf : M → Option P) (b : Box M) : Lines P :=
  b.stopsBy stopOf (fun _ => ⟨0, []⟩)

abbrev Box.stopsEach (stopOf : M → Option P) (bs : List (Box M)) : List (Lines P) :=
  Box.stopsEachBy stopOf (fun _ => ⟨0, []⟩) bs

mutual
/-- A box's marks in the order the boxes are in, a box before what's
inside it. -/
def Box.marks : Box M → List M
  | .leaf _ _ => []
  | .row _ _ kids => Box.marksEach kids
  | .rowTop _ before on after => Box.marksEach before ++ on.marks ++ Box.marksEach after
  | .column _ above on below => Box.marksEach above ++ on.marks ++ Box.marksEach below
  | .layers kids => Box.marksEach kids
  | .pad _ _ _ _ kid => kid.marks
  | .center kid => kid.marks
  | .flow _ _ kids => Box.marksEach kids
  | .either [] last => last.marks
  | .either (first :: _) _ => first.marks
  | .marked mark kid _ => mark :: kid.marks
  | .slot _ _ _ _ => []

def Box.marksEach : List (Box M) → List M
  | [] => []
  | b :: rest => b.marks ++ Box.marksEach rest
end

/-- A chosen box's stops by line. It's given no places: there are none
yet. -/
def Chosen.stops (stopOf : M → Option P) (c : Chosen M) : Lines P := c.val.stops stopOf

/-- The places Tab goes through, in the order the boxes are in. `tabOf`
says which marks are places. -/
def Chosen.tabStops (tabOf : M → Option T) (c : Chosen M) : List T := c.val.marks.filterMap tabOf

/-- Where the arrows go from a stop. -/
structure Arrows (P : Type) where
  left : Option P
  right : Option P
  up : Option P
  down : Option P
  deriving Repr, DecidableEq

/-- A line cut at a stop: what's before it and what's after. -/
def cut [DecidableEq P] (p : P) : List P → Option (List P × List P)
  | [] => none
  | q :: rest =>
    if q = p then some ([], rest)
    else (cut p rest).map fun (before, after) => (q :: before, after)

/-- Where the arrows go from a stop, among lines of stops, `above` being
the line before them. Left and Right go to the stop beside it, on to the
next line at a line's end. Up and Down go to the first stop of the line
above or below. -/
def arrowsIn [DecidableEq P] (p : P) : Option (List P) → List (List P) → Option (Arrows P)
  | _, [] => none
  | above, line :: rest =>
    match cut p line with
    | some (before, after) =>
      some {
        left := before.getLast?.or (above.bind (·.getLast?))
        right := after.head?.or (rest.head?.bind (·.head?))
        up := above.bind (·.head?)
        down := rest.head?.bind (·.head?) }
    | none => arrowsIn p (some line) rest

/-- Where the arrows go from a stop, or nothing if it isn't one. -/
def Lines.arrows [DecidableEq P] (l : Lines P) (p : P) : Option (Arrows P) := arrowsIn p none l.flat

/-! ## Laws: every stop is in the lines once -/

section
variable [DecidableEq P]

/-- A drawn line's stops, in no order. -/
def Row.all (r : Row P) : List P :=
  r.lead ++ match r.block with
    | none => []
    | some block => block.entries.flatten ++ block.drawn

/-- Some drawn lines' stops, in no order. -/
def allRows (rows : List (Row P)) : List P := rows.flatMap Row.all

theorem count_flatten_reverse (a : P) : ∀ ls : List (List P), ls.reverse.flatten.count a = ls.flatten.count a
  | [] => rfl
  | l :: ls => by simp [List.flatten_append, count_flatten_reverse a ls]; omega

theorem count_joinEach (a : P) : ∀ x y : List (List P),
    (joinEach x y).flatten.count a = x.flatten.count a + y.flatten.count a
  | [], _ => by simp [joinEach]
  | _ :: _, [] => by simp [joinEach]
  | x :: xs, y :: ys => by simp [joinEach, count_joinEach a xs ys]; omega

theorem count_attachTo (a : P) : ∀ (n : Nat) (stops : List P) (lines : List (List P)),
    (attachTo n stops lines).flatten.count a = stops.count a + lines.flatten.count a
  | _, _, [] => by simp [attachTo]
  | 0, _, _ :: _ => by simp [attachTo]
  | n + 1, stops, line :: rest => by simp [attachTo, count_attachTo a n stops rest]; omega

theorem Row.count_append (a : P) (x y : Row P) : (x.append y).all.count a = x.all.count a + y.all.count a := by
  rcases x with ⟨xl, _ | xb⟩ <;> rcases y with ⟨yl, _ | yb⟩ <;>
    simp [Row.append, Row.all, count_joinEach] <;> omega

theorem Row.count_lines (a : P) (r : Row P) : r.lines.flatten.count a = r.all.count a := by
  rcases r with ⟨lead, _ | block⟩
  · simp [Row.lines, Row.all]
  · simp [Row.lines, Row.all, List.flatten_append, count_flatten_reverse, count_attachTo]; omega

theorem count_joinRows (a : P) : ∀ x y : List (Row P),
    (allRows (joinRows x y)).count a = (allRows x).count a + (allRows y).count a
  | [], _ => by simp [joinRows, allRows]
  | _ :: _, [] => by simp [joinRows, allRows]
  | x :: xs, y :: ys => by
    have := count_joinRows a xs ys
    simp only [allRows] at this
    simp [joinRows, allRows, Row.count_append, this]; omega

theorem count_joinRowsAt (a : P) : ∀ (n : Nat) (x y : List (Row P)),
    (allRows (joinRowsAt n x y)).count a = (allRows x).count a + (allRows y).count a
  | 0, [], [] => by simp [joinRowsAt, allRows]
  | 0, _ :: _, [] => by simp [joinRowsAt, allRows]
  | _ + 1, [], [] => by simp [joinRowsAt, allRows]
  | _ + 1, _ :: _, [] => by simp [joinRowsAt, allRows]
  | 0, x, y :: ys => by simp [joinRowsAt, count_joinRows]
  | n + 1, [], y :: ys => by
    have := count_joinRowsAt a n [] (y :: ys)
    simp only [allRows] at this
    simp [joinRowsAt, allRows, Row.all, this]
  | n + 1, x :: xs, y :: ys => by
    have := count_joinRowsAt a n xs (y :: ys)
    simp only [allRows] at this
    simp [joinRowsAt, allRows, this]; omega

/-- A box's stops, in no order. -/
def Lines.all (l : Lines P) : List P := allRows l.rows

theorem count_replicate_rows (a : P) (n : Nat) (rows : List (Row P)) :
    (allRows (List.replicate n ({} : Row P) ++ rows)).count a = (allRows rows).count a := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [allRows] at ih ⊢
    rw [List.replicate_succ, List.cons_append, List.flatMap_cons]
    simpa [Row.all] using ih

theorem Lines.count_beside (a : P) (x y : Lines P) : (x.beside y).all.count a = x.all.count a + y.all.count a := by
  simp only [Lines.beside, Lines.all, count_joinRowsAt]
  split
  · rfl
  · rw [count_replicate_rows]

theorem Lines.count_besides (a : P) (boxes : List (Lines P)) :
    (Lines.besides boxes).all.count a = (boxes.flatMap Lines.all).count a := by
  have : ∀ (boxes : List (Lines P)) (start : Lines P),
      (boxes.foldl Lines.beside start).all.count a = start.all.count a + (boxes.flatMap Lines.all).count a := by
    intro boxes
    induction boxes with
    | nil => simp
    | cons b rest ih => intro start; simp [ih, Lines.count_beside]; omega
  simpa [Lines.besides, Lines.all, allRows] using this boxes ⟨0, []⟩

theorem Lines.count_tops (a : P) (baseline : Nat) (boxes : List (Lines P)) :
    (Lines.tops baseline boxes).all.count a = (boxes.flatMap Lines.all).count a := by
  have : ∀ (boxes : List (Lines P)) (start : List (Row P)),
      (allRows (boxes.foldl (fun rows box => joinRowsAt 0 rows box.rows) start)).count a =
        (allRows start).count a + (boxes.flatMap Lines.all).count a := by
    intro boxes
    induction boxes with
    | nil => simp
    | cons b rest ih => intro start; simp [ih, count_joinRowsAt, Lines.all]; omega
  simpa [Lines.tops, Lines.all, allRows] using this boxes []

omit [DecidableEq P] in
theorem allRows_flatMap_rows (boxes : List (Lines P)) : allRows (boxes.flatMap (·.rows)) = boxes.flatMap Lines.all := by
  simp only [allRows, List.flatMap_assoc]; rfl

theorem Lines.count_under (a : P) (above : List (Lines P)) (on : Lines P) (below : List (Lines P)) :
    (Lines.under above on below).all.count a =
      (above.flatMap Lines.all).count a + on.all.count a + (below.flatMap Lines.all).count a := by
  simp only [Lines.under, Lines.all]
  have h1 := allRows_flatMap_rows above
  have h2 := allRows_flatMap_rows below
  simp only [allRows] at h1 h2 ⊢
  simp [h1, h2]; omega

theorem Lines.count_enclosed (a p : P) (l : Lines P) : (l.enclosed p).all.count a = [p].count a + l.all.count a := by
  rcases l with ⟨baseline, _ | ⟨⟨lead, _ | block⟩, rest⟩⟩
  · simp [Lines.enclosed, Lines.stop, Lines.all, allRows, Row.all]
  · simp only [Lines.enclosed]
    split <;> simp_all [Lines.all, allRows, Row.all, List.count_cons] <;> omega
  · simp only [Lines.enclosed]
    split <;> simp_all [Lines.all, allRows, Row.all, count_attachTo, List.count_cons] <;> omega

theorem count_filter_flatten (a : P) : ∀ ls : List (List P),
    ((ls.filter (!·.isEmpty)).flatten).count a = ls.flatten.count a
  | [] => rfl
  | l :: ls => by
    cases l with
    | nil => simp [count_filter_flatten a ls]
    | cons x xs => simp [List.count_cons, count_filter_flatten a ls]

theorem Lines.count_order (a : P) (l : Lines P) : l.order.count a = l.all.count a := by
  simp only [Lines.order, Lines.flat, count_filter_flatten, Lines.all, allRows]
  induction l.rows with
  | nil => rfl
  | cons r rest ih => simp [Row.count_lines, ih]

theorem Box.count_stopsEach (stopOf : M → Option P) (a : P) : ∀ bs : List (Box M),
    (∀ b ∈ bs, (b.stops stopOf).all.count a = (b.marks.filterMap stopOf).count a) →
    ((Box.stopsEach stopOf bs).flatMap Lines.all).count a = ((Box.marksEach bs).filterMap stopOf).count a
  | [], _ => by simp [Box.stopsEach, Box.stopsEachBy, Box.marksEach]
  | b :: rest, h => by
    simp [Box.stopsEach, Box.stopsEachBy, Box.marksEach, h b (by simp),
      Box.count_stopsEach stopOf a rest (fun c hc => h c (by simp [hc]))]

theorem Box.count_stops (stopOf : M → Option P) (a : P) (b : Box M) :
    (b.stops stopOf).all.count a = (b.marks.filterMap stopOf).count a := by
  induction b using Box.induct with
  | leaf asks draw => simp [Box.stops, Box.stopsBy, Box.marks, Lines.all, allRows]
  | row align gap kids ih =>
    cases align <;>
      simp [Box.stops, Box.stopsBy, Box.marks, Lines.count_besides, Lines.count_tops, Box.count_stopsEach stopOf a kids ih]
  | rowTop gap before on after ihb iho iha =>
    simp [Box.stops, Box.stopsBy, Box.marks, Lines.count_tops, Box.count_stopsEach stopOf a before ihb, iho,
      Box.count_stopsEach stopOf a after iha]
  | column gap above on below iha iho ihb =>
    simp [Box.stops, Box.stopsBy, Box.marks, Lines.count_under, Box.count_stopsEach stopOf a above iha, iho,
      Box.count_stopsEach stopOf a below ihb]; omega
  | layers kids ih => simp [Box.stops, Box.stopsBy, Box.marks, Lines.count_besides, Box.count_stopsEach stopOf a kids ih]
  | pad left top right bottom kid ih => simpa [Box.stops, Box.stopsBy, Box.marks] using ih
  | center kid ih => simpa [Box.stops, Box.stopsBy, Box.marks] using ih
  | flow gap lineGap kids ih => simp [Box.stops, Box.stopsBy, Box.marks, Lines.count_besides, Box.count_stopsEach stopOf a kids ih]
  | either preferred last ihp ihl =>
    cases preferred with
    | nil => simpa [Box.stops, Box.stopsBy, Box.marks] using ihl
    | cons first rest => simpa [Box.stops, Box.stopsBy, Box.marks] using ihp first (by simp)
  | marked mark kid whole ih =>
    simp only [Box.stops, Box.stopsBy, Box.marks, List.filterMap_cons]
    cases stopOf mark with
    | none => simpa using ih
    | some p => simp [Lines.count_enclosed, ih, List.count_cons]; omega
  | slot i asks least margin => simp [Box.stops, Box.stopsBy, Box.marks, Lines.all, allRows]

/-- Every stop is in the lines once: in reading order are the stops the
box marks, each as often as it's marked, and no others. -/
theorem Chosen.stops_all (stopOf : M → Option P) (c : Chosen M) :
    (c.stops stopOf).order.Perm (c.val.marks.filterMap stopOf) :=
  List.perm_iff_count.mpr fun a => by rw [Lines.count_order]; exact Box.count_stops stopOf a c.val

/-! ## Laws: Left and Right go through every stop in reading order -/

theorem cut_some (p : P) : ∀ (line before after : List P), cut p line = some (before, after) →
    line = before ++ p :: after ∧ p ∉ before
  | [], _, _, h => by simp [cut] at h
  | q :: rest, before, after, h => by
    simp only [cut] at h
    split at h
    · cases h; simp_all
    · rename_i hq
      cases hc : cut p rest with
      | none => simp [hc] at h
      | some found =>
        obtain ⟨b, a⟩ := found
        simp only [hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have := cut_some p rest b a hc
        refine ⟨by simp [this.1], ?_⟩
        simp only [List.mem_cons, not_or]
        exact ⟨fun h => hq h.symm, this.2⟩

theorem cut_none (p : P) : ∀ line : List P, cut p line = none → p ∉ line
  | [], _ => by simp
  | q :: rest, h => by
    simp only [cut] at h
    split at h
    · cases h
    · rename_i hq
      have := cut_none p rest (by simpa using h)
      simp only [List.mem_cons, not_or]
      exact ⟨fun h => hq h.symm, this⟩

/-- The first stop that `accept` picks and the arrows from it. Only
the previous line and the next one are needed when it's found. -/
@[specialize] def arrowsAtFirst (accept : P → Bool) (below : Option (List P)) :
    Option (List P) → List (List P) → Option (P × Option (Arrows P))
  | _, [] => none
  | above, line :: rest =>
    match line.find? accept with
    | none => arrowsAtFirst accept below (some line) rest
    | some p => some (p, arrowsIn p above (line :: (rest.head?.or below).toList))

/-- Searching once gives the same arrows as finding the stop and then
looking for it again from the top, with the next line appended. -/
theorem arrowsAtFirst_eq (accept : P → Bool) (below : Option (List P)) :
    ∀ (above : Option (List P)) (lines : List (List P)),
      arrowsAtFirst accept below above lines =
        (lines.findSome? (·.find? accept)).map fun p => (p, arrowsIn p above (lines ++ below.toList))
  | _, [] => rfl
  | above, line :: rest => by
    simp only [arrowsAtFirst, List.findSome?_cons, List.cons_append]
    cases h : line.find? accept with
    | none =>
      rw [arrowsAtFirst_eq accept below (some line) rest]
      cases hr : rest.findSome? (·.find? accept) with
      | none => rfl
      | some p =>
        obtain ⟨_, _, _, _, found, _⟩ := List.findSome?_eq_some_iff.mp hr
        have skip : cut p line = none := by
          cases hc : cut p line with
          | none => rfl
          | some pair =>
            have mem : p ∈ line := by rw [(cut_some p line pair.1 pair.2 hc).1]; simp
            exact absurd (List.find?_some found) (List.find?_eq_none.mp h p mem)
        simp only [arrowsIn, skip, Option.map_some]
    | some p =>
      cases hc : cut p line with
      | none => exact absurd (List.mem_of_find?_eq_some h) (cut_none p line hc)
      | some pair =>
        cases rest <;> cases below <;> simp [arrowsIn, hc]

/-- A projection may draw the same stop on the line just above the
part. That earlier drawing wins, even when the search began below it. -/
private def preferAbove (above : Option (List P)) (first : Unit → Option (List P))
    (found : Option (P × Option (Arrows P))) : Option (Arrows P) := do
  let (p, arrows) ← found
  if above.any (fun line => (cut p line).isSome) then
    arrowsIn p none (above.toList ++ (first ()).toList)
  else arrows

/-- Find the stop in these lines, including their two neighbours
when deciding where to go. -/
@[inline] def arrowsBetween (accept : P → Bool) (above : Option (List P)) (lines : List (List P))
    (below : Option (List P)) : Option (Arrows P) :=
  preferAbove above (fun _ => lines.head?) (arrowsAtFirst accept below above lines)

/-- The arrows from a selection in one piece are the arrows through
its lines with the neighbouring lines added on either side. -/
theorem arrowsBetween_eq (accept : P → Bool) (above : Option (List P)) (lines : List (List P))
    (below : Option (List P)) :
    arrowsBetween accept above lines below =
      (lines.findSome? (·.find? accept)).bind fun p =>
        arrowsIn p none (above.toList ++ lines ++ below.toList) := by
  rw [arrowsBetween, arrowsAtFirst_eq, preferAbove]
  cases h : lines.findSome? (·.find? accept) with
  | none => rfl
  | some p =>
    cases above with
    | none => rfl
    | some line =>
      cases lines with
      | nil => cases h
      | cons first rest =>
        cases hc : cut p line <;> simp [hc, arrowsIn]

omit [DecidableEq P] in
/-- A list is cut at the first of something one way. -/
theorem first_unique {p : P} : ∀ {a b c d : List P}, a ++ p :: b = c ++ p :: d → p ∉ a → p ∉ c → a = c ∧ b = d
  | [], _, [], _, h, _, _ => by simp_all
  | [], _, y :: c, _, h, _, hc => by simp_all
  | x :: a, _, [], _, h, ha, _ => by simp_all
  | x :: a, b, y :: c, d, h, ha, hc => by
    simp only [List.cons_append, List.cons.injEq] at h
    have := first_unique h.2 (fun m => ha (by simp [m])) (fun m => hc (by simp [m]))
    simp [h.1, this.1, this.2]

omit [DecidableEq P] in
theorem head?_flatten : ∀ lines : List (List P), (∀ l ∈ lines, l ≠ []) → lines.flatten.head? = lines.head?.bind (·.head?)
  | [], _ => rfl
  | l :: rest, h => by
    cases l with
    | nil => exact absurd rfl (h [] (by simp))
    | cons x xs => simp

theorem arrowsIn_reading (p : P) : ∀ (lines : List (List P)) (above : Option (List P)) (pre post : List P),
    (∀ l ∈ lines, l ≠ []) → lines.flatten = pre ++ p :: post → p ∉ pre →
    ∃ a, arrowsIn p above lines = some a ∧ a.left = pre.getLast?.or (above.bind (·.getLast?)) ∧ a.right = post.head?
  | [], _, pre, _, _, h, _ => by simp at h
  | line :: rest, above, pre, post, hne, h, hp => by
    simp only [arrowsIn]
    cases hc : cut p line with
    | some found =>
      obtain ⟨before, after⟩ := found
      obtain ⟨hl, hb⟩ := cut_some p line before after hc
      rw [List.flatten_cons, hl, List.append_assoc, List.cons_append] at h
      obtain ⟨rfl, rfl⟩ := first_unique h hb hp
      refine ⟨_, rfl, rfl, ?_⟩
      simp [List.head?_append, head?_flatten rest (fun l hl => hne l (by simp [hl]))]
    | none =>
      have hnot := cut_none p line hc
      rw [List.flatten_cons] at h
      rcases List.append_eq_append_iff.mp h with ⟨a', hpre, hrest⟩ | ⟨c', hline, hpost⟩
      · subst hpre
        obtain ⟨a, ha, hleft, hright⟩ := arrowsIn_reading p rest (some line) a' post
          (fun l hl => hne l (by simp [hl])) hrest (fun m => hp (by simp [m]))
        refine ⟨a, ha, ?_, hright⟩
        have : line.getLast?.isSome := by
          cases line with
          | nil => exact absurd rfl (hne [] (by simp))
          | cons x xs => simp
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp this
        rw [hleft, List.getLast?_append]
        cases a'.getLast? <;> simp [hz]
      · cases c' with
        | nil =>
          simp only [List.append_nil, List.nil_append] at hline hpost
          subst hline
          obtain ⟨a, ha, hleft, hright⟩ := arrowsIn_reading p rest (some line) [] post
            (fun l hl => hne l (by simp [hl])) hpost.symm (by simp)
          refine ⟨a, ha, ?_, hright⟩
          cases line with
          | nil => exact absurd rfl (hne [] (by simp))
          | cons x xs =>
            rw [hleft]
            have : (x :: xs).getLast?.isSome := by simp
            obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp this
            simp [hz]
        | cons x c'' =>
          simp only [List.cons_append, List.cons.injEq] at hpost
          exact absurd (by simp [hline, hpost.1]) hnot

/-- Left and Right go through every stop in reading order: from a stop,
Left is the stop before it and Right the stop after. -/
theorem Lines.arrows_reading (l : Lines P) (p : P) (pre post : List P) (h : l.order = pre ++ p :: post)
    (hp : p ∉ pre) : ∃ a, l.arrows p = some a ∧ a.left = pre.getLast? ∧ a.right = post.head? := by
  obtain ⟨a, ha, hleft, hright⟩ := arrowsIn_reading p l.flat none pre post
    (fun line hl => by simp only [Lines.flat, List.mem_filter] at hl; intro e; simp [e] at hl) h hp
  exact ⟨a, ha, by simpa using hleft, hright⟩

/-! ## Laws: Up and Down go to the first stop of the line above or below -/

theorem arrowsIn_lines (p : P) : ∀ (before : List (List P)) (above : Option (List P)) (line : List P)
    (after : List (List P)), p ∈ line → (∀ l ∈ before, p ∉ l) →
    ∃ a, arrowsIn p above (before ++ line :: after) = some a ∧
      a.up = (before.getLast?.or above).bind (·.head?) ∧ a.down = after.head?.bind (·.head?)
  | [], above, line, after, hin, _ => by
    simp only [List.nil_append, arrowsIn]
    cases hc : cut p line with
    | none => exact absurd hin (cut_none p line hc)
    | some found => exact ⟨_, rfl, by simp, rfl⟩
  | b :: bs, above, line, after, hin, hout => by
    have hb : cut p b = none := by
      cases hc : cut p b with
      | none => rfl
      | some found => exact absurd (by rw [(cut_some p b found.1 found.2 hc).1]; simp) (hout b (by simp))
    obtain ⟨a, ha, hup, hdown⟩ := arrowsIn_lines p bs (some b) line after hin (fun l hl => hout l (by simp [hl]))
    refine ⟨a, by simpa [arrowsIn, hb] using ha, ?_, hdown⟩
    rw [hup, List.getLast?_cons]
    cases bs.getLast? <;> simp

/-- Up and Down go to the first stop of the line above or below: where a
stop is on a line, and on none before it, Up is the first stop of the
line before and Down the first of the line after. -/
theorem Lines.arrows_lines (l : Lines P) (p : P) (before : List (List P)) (line : List P) (after : List (List P))
    (h : l.flat = before ++ line :: after) (hin : p ∈ line) (hout : ∀ other ∈ before, p ∉ other) :
    ∃ a, l.arrows p = some a ∧ a.up = before.getLast?.bind (·.head?) ∧ a.down = after.head?.bind (·.head?) := by
  obtain ⟨a, ha, hup, hdown⟩ := arrowsIn_lines p before none line after hin hout
  exact ⟨a, by simpa [Lines.arrows, h] using ha, by simpa using hup, hdown⟩

end

/-! ## Reading only the rows up to a stop -/

namespace Lines

/-- The nonempty lines from one drawn row. A block can contribute
several, and a row of padding contributes none. -/
def inRow (r : Row P) : List (List P) := r.lines.filter (!·.isEmpty)

def firstRow : List (Row P) → Option (List P)
  | [] => none
  | r :: rs =>
    match inRow r with
    | [] => firstRow rs
    | line :: _ => some line

def lastRow : List (Row P) → Option (List P) → Option (List P)
  | [], last => last
  | r :: rs, last => lastRow rs ((inRow r).getLast?.or last)

/-- The neighbouring line a part contributes, going down. -/
theorem firstRow_eq (l : Lines P) : firstRow l.rows = l.flat.head? := by
  unfold flat
  induction l.rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [firstRow, List.flatMap_cons, List.filter_append, List.head?_append, ← ih]
    unfold inRow
    cases r.lines.filter (fun line => !line.isEmpty) <;> rfl

/-- The neighbouring line a part contributes, going up. -/
theorem lastRow_eq (l : Lines P) (last : Option (List P)) :
    lastRow l.rows last = l.flat.getLast?.or last := by
  unfold flat
  induction l.rows generalizing last with
  | nil => rfl
  | cons r rs ih =>
    simp only [lastRow, ih, inRow, List.flatMap_cons, List.filter_append, List.getLast?_append, Option.or_assoc]

variable [DecidableEq P]

/-- Searching a prefix needs just the next line. With no match, carry
the last line forward into the remainder of the search. -/
theorem arrowsAtFirst_append (accept : P → Bool) (below : Option (List P)) (a b : List (List P))
    (above : Option (List P)) :
    arrowsAtFirst accept below above (a ++ b) =
      match a.findSome? (·.find? accept) with
      | none => arrowsAtFirst accept below (a.getLast?.or above) b
      | some _ => arrowsAtFirst accept (b.head?.or below) above a := by
  induction a generalizing above with
  | nil => rfl
  | cons line rest ih =>
    simp only [List.cons_append, arrowsAtFirst, List.findSome?_cons]
    cases hit : line.find? accept with
    | some p => simp [List.head?_append, Option.or_assoc]
    | none =>
      rw [ih]
      cases rest.findSome? (·.find? accept) <;> simp [List.getLast?_cons]

/-- Scan one drawn row at a time. Only on a hit do we need to look
ahead for the next nonempty line. -/
@[specialize] def search (accept : P → Bool) (below : Option (List P)) :
    Option (List P) → List (Row P) → Option (P × Option (Arrows P))
  | _, [] => none
  | above, r :: rs =>
    let lines := inRow r
    match lines.findSome? (·.find? accept) with
    | none => search accept below (lines.getLast?.or above) rs
    | some p => some (p, arrowsIn p above (lines ++ ((firstRow rs).or below).toList))

/-- The first accepted stop and its neighbours are the same as if all
the drawn rows had been flattened before the search. -/
theorem search_eq (accept : P → Bool) (below above : Option (List P)) (l : Lines P) :
    search accept below above l.rows = arrowsAtFirst accept below above l.flat := by
  unfold flat
  induction l.rows generalizing above with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.filter_append, search, ih, inRow, arrowsAtFirst_append]
    rw [firstRow_eq (⟨0, rs⟩ : Lines P)]
    cases h : (r.lines.filter (!·.isEmpty)).findSome? (·.find? accept) with
    | none => rfl
    | some p => simp only [arrowsAtFirst_eq, h, Option.map_some, flat]

/-- The arrows in a part, given the closest lines outside it. -/
@[inline] def between (accept : P → Bool) (above : Option (List P)) (l : Lines P)
    (below : Option (List P)) : Option (Arrows P) :=
  preferAbove above (fun _ => firstRow l.rows) (search accept below above l.rows)

/-- Searching by drawn row gives all four directions through the
flattened lines, including moves across the ends of the part. -/
theorem between_eq (accept : P → Bool) (above : Option (List P)) (l : Lines P)
    (below : Option (List P)) :
    l.between accept above below = arrowsBetween accept above l.flat below := by
  rw [between, search_eq, firstRow_eq]
  rfl

end Lines

end Deui.Boxes
