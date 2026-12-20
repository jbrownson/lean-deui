import Deui.Shape

/-!
Boxes: what a view is made of before it has a place. A box has a size,
how wide it is and how far it reaches above and below its baseline, and
boxes go side by side, one under another, or one over another.

Asking goes up and giving goes down. A leaf asks for room, and what's
built of leaves asks for what they come to. Then the width there is
settles every choice of form (`Box.choose`), and placing gives every leaf
its room and has it draw (`Chosen.place`). What a box asks for never
depends on what it's given, so there's one pass up and one down, and
nothing to solve.

What's placed is a tree, each thing by its distance from the group it's
in, so something that grows moves what's after it and changes nothing
inside what moved.
-/

namespace Deui.Boxes

/-- A box's size: how wide it is, how far it reaches above its baseline,
and how far below. -/
structure Extent where
  width : Pixels
  ascent : Pixels
  descent : Pixels
  deriving DecidableEq, Repr, Inhabited

namespace Extent

def height (e : Extent) : Pixels := e.ascent + e.descent

/-- No less wide, and reaching no less far up or down. -/
instance : LE Extent := ⟨fun a b => a.width ≤ b.width ∧ a.ascent ≤ b.ascent ∧ a.descent ≤ b.descent⟩

instance (a b : Extent) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.width ≤ b.width ∧ a.ascent ≤ b.ascent ∧ a.descent ≤ b.descent))

theorem le_def (a b : Extent) :
    a ≤ b ↔ a.width.count ≤ b.width.count ∧ a.ascent.count ≤ b.ascent.count ∧ a.descent.count ≤ b.descent.count :=
  Iff.rfl

end Extent

/-- How a row lines its boxes up. -/
inductive Align where
  /-- Baselines level. -/
  | baseline
  /-- Middles level. The row's baseline is its tallest box's. -/
  | center
  deriving DecidableEq, Repr, Inhabited

/-- What a view gives: boxes, and how they're put together. `M` is what a
box is marked with where it's something that can be chosen. -/
inductive Box (M : Type) where
  /-- Something drawn. `asks` is the room it wants, which is read before
  anything has a place. `draw` gives its shapes for the room it was
  given, which is never less than it asked (`place_guarded`): a bar asks
  for no width and draws across what its column gives it. -/
  | leaf (asks : Extent) (draw : Extent → List Shape)
  /-- Side by side, `gap` of empty room apart. -/
  | row (align : Align) (gap : Pixels) (kids : List (Box M))
  /-- Side by side, their tops level. Its baseline is `on`'s. -/
  | rowTop (gap : Pixels) (before : List (Box M)) (on : Box M) (after : List (Box M))
  /-- One under another, `gap` of empty room apart. Its baseline is
  `on`'s. -/
  | column (gap : Pixels) (above : List (Box M)) (on : Box M) (below : List (Box M))
  /-- One over another, their baselines level and their left ends
  together. -/
  | layers (kids : List (Box M))
  | pad (left top right bottom : Pixels) (kid : Box M)
  /-- Centered horizontally in the width it's given, asking for its kid's
  room and giving its kid its natural width. -/
  | center (kid : Box M)
  /-- Side by side, going on to another line `lineGap` below where one is
  full, as words do. -/
  | flow (gap lineGap : Pixels) (kids : List (Box M))
  /-- Forms in order of preference: the first of `preferred` that fits,
  else `last`, which is given whatever room there is. -/
  | either (preferred : List (Box M)) (last : Box M)
  /-- The box is something that can be chosen. Its rectangle is where
  the pointer finds it and where it's outlined: the room it asks for, or
  with `given` the room it's given, so a gap between a column's boxes
  that's something to press is as wide as the column. -/
  | marked (mark : M) (kid : Box M) (given : Bool := false)
  /-- A place for another's boxes: the kid at a position, with the room
  that asks for and the least width it can come to. A value's own boxes
  have one where each value inside it goes, and `Box.fill` puts the
  kid's boxes there. Left as it is, it stands for the kid as two sizes:
  the room it asks for where that fits, else its least width. -/
  | slot (i : Nat) (asks : Extent) (least : Pixels) (margin : Option Pixels)
  deriving Inhabited

variable {M : Type}

/-! ## Sizes -/

/-- Lengths end to end, a `gap` before each. -/
def run (gap : Pixels) : List Pixels → Pixels
  | [] => 0
  | a :: rest => gap + a + run gap rest

/-- Lengths end to end, `gap` between neighbours: a gap before each, less
the first. -/
def spaced (gap : Pixels) (lengths : List Pixels) : Pixels := run gap lengths - gap

/-- The widest of some sizes. -/
def widest : List Extent → Pixels
  | [] => 0
  | e :: es => max e.width (widest es)

/-- The furthest any of some sizes reaches above the baseline. -/
def highest : List Extent → Pixels
  | [] => 0
  | e :: es => max e.ascent (highest es)

/-- The furthest any of some sizes reaches below the baseline. -/
def lowest : List Extent → Pixels
  | [] => 0
  | e :: es => max e.descent (lowest es)

/-- The tallest of some sizes: the first, of those as tall. -/
def tallest : List Extent → Extent
  | [] => ⟨0, 0, 0⟩
  | e :: es =>
    let rest := tallest es
    if e.height < rest.height then rest else e

/-- How far some sizes go one under another, with `gap` after each. -/
def stacked (gap : Pixels) : List Extent → Pixels
  | [] => 0
  | e :: es => e.height + gap + stacked gap es

/-- A row's size. -/
def Extent.beside (align : Align) (gap : Pixels) (es : List Extent) : Extent :=
  match align with
  | .baseline => ⟨spaced gap (es.map (·.width)), highest es, lowest es⟩
  | .center => ⟨spaced gap (es.map (·.width)), (tallest es).ascent, (tallest es).descent⟩

/-- The size of a row with its tops level. -/
def Extent.besideTops (gap : Pixels) (before : List Extent) (on : Extent) (after : List Extent) : Extent :=
  let all := before ++ on :: after
  ⟨spaced gap (all.map (·.width)), on.ascent, (tallest all).height - on.ascent⟩

/-- A column's size. -/
def Extent.under (gap : Pixels) (above : List Extent) (on : Extent) (below : List Extent) : Extent :=
  ⟨widest (above ++ on :: below), stacked gap above + on.ascent,
    on.descent + (below.map (fun e => gap + e.height)).foldr (· + ·) 0⟩

/-- The size of boxes one over another. -/
def Extent.over (es : List Extent) : Extent := ⟨widest es, highest es, lowest es⟩

def Extent.padded (left top right bottom : Pixels) (e : Extent) : Extent :=
  ⟨left + e.width + right, e.ascent + top, e.descent + bottom⟩

mutual
/-- The room a box asks for, worked out from its leaves up, with every
`either` in its first form and every `flow` on one line. Of a box with
nothing left to choose, it's the box's size. -/
def Box.natural : Box M → Extent
  | .leaf asks _ => asks
  | .row align gap kids => .beside align gap (Box.naturals kids)
  | .rowTop gap before on after => .besideTops gap (Box.naturals before) on.natural (Box.naturals after)
  | .column gap above on below => .under gap (Box.naturals above) on.natural (Box.naturals below)
  | .layers kids => .over (Box.naturals kids)
  | .pad left top right bottom kid => .padded left top right bottom kid.natural
  | .center kid => kid.natural
  | .flow gap _ kids => .beside .baseline gap (Box.naturals kids)
  | .either [] last => last.natural
  | .either (first :: _) _ => first.natural
  | .marked _ kid _ => kid.natural
  | .slot _ asks _ _ => asks

def Box.naturals : List (Box M) → List Extent
  | [] => []
  | b :: rest => b.natural :: Box.naturals rest
end

mutual
/-- The least width a box can come to: each `either` in whichever form
is narrowest, each `flow` a box to a line. -/
def Box.least : Box M → Pixels
  | .leaf asks _ => asks.width
  | .row _ gap kids => spaced gap (Box.leasts kids)
  | .rowTop gap before on after => spaced gap (Box.leasts before ++ on.least :: Box.leasts after)
  | .column _ above on below => max (Box.leastOf above) (max on.least (Box.leastOf below))
  | .layers kids => Box.leastOf kids
  | .pad left _ right _ kid => left + kid.least + right
  | .center kid => kid.least
  | .flow _ _ kids => Box.leastOf kids
  | .either preferred last => Box.narrowest preferred last.least
  | .marked _ kid _ => kid.least
  | .slot _ asks least _ => min least asks.width

def Box.leasts : List (Box M) → List Pixels
  | [] => []
  | b :: rest => b.least :: Box.leasts rest

/-- The greatest of some boxes' least widths. -/
def Box.leastOf : List (Box M) → Pixels
  | [] => 0
  | b :: rest => max b.least (Box.leastOf rest)

/-- The narrowest of some preferred forms as they ask to be, and a
width. -/
def Box.narrowest : List (Box M) → Pixels → Pixels
  | [], w => w
  | b :: rest, w => min b.natural.width (Box.narrowest rest w)
end

/-! ## Choosing -/

mutual
/-- Whether nothing in a box is left to choose: no `either`, no `flow`. -/
def Box.settled : Box M → Bool
  | .leaf _ _ => true
  | .row _ _ kids => Box.allSettled kids
  | .rowTop _ before on after => Box.allSettled before && on.settled && Box.allSettled after
  | .column _ above on below => Box.allSettled above && on.settled && Box.allSettled below
  | .layers kids => Box.allSettled kids
  | .pad _ _ _ _ kid => kid.settled
  | .center kid => kid.settled
  | .flow _ _ _ => false
  | .either _ _ => false
  | .marked _ kid _ => kid.settled
  | .slot _ asks least m => decide (least = asks.width ∧ m = none)

def Box.allSettled : List (Box M) → Bool
  | [] => true
  | b :: rest => b.settled && Box.allSettled rest
end

mutual
/-- A box as it asks to be: every `either` its first form, every `flow`
on one line. -/
def Box.first : Box M → Box M
  | .leaf asks draw => .leaf asks draw
  | .row align gap kids => .row align gap (Box.firsts kids)
  | .rowTop gap before on after => .rowTop gap (Box.firsts before) on.first (Box.firsts after)
  | .column gap above on below => .column gap (Box.firsts above) on.first (Box.firsts below)
  | .layers kids => .layers (Box.firsts kids)
  | .pad left top right bottom kid => .pad left top right bottom kid.first
  | .center kid => .center kid.first
  | .flow gap _ kids => .row .baseline gap (Box.firsts kids)
  | .either [] last => last.first
  | .either (first :: _) _ => first.first
  | .marked mark kid given => .marked mark kid.first given
  | .slot i asks _ _ => .slot i asks asks.width none

def Box.firsts : List (Box M) → List (Box M)
  | [] => []
  | b :: rest => b.first :: Box.firsts rest
end

/-- The first of some forms that asks for no more than a width. -/
def Box.fitting (width : Pixels) : List (Box M) → Option (Box M)
  | [] => none
  | b :: rest => if b.natural.width ≤ width then some b else Box.fitting width rest

/-- Boxes broken into lines no wider than `across`, a box that's wider
on a line of its own. `line` is the line being filled, last box first,
and `used` how wide it is. -/
def Box.broken (gap across : Pixels) : List (Box M) → List (Box M) → Pixels → List (List (Box M))
  | [], [], _ => []
  | [], line, _ => [line.reverse]
  | b :: rest, [], _ => Box.broken gap across rest [b] b.natural.width
  | b :: rest, line, used =>
    if used + gap + b.natural.width ≤ across then
      Box.broken gap across rest (b :: line) (used + gap + b.natural.width)
    else line.reverse :: Box.broken gap across rest [b] b.natural.width

/-- Reading a flow row by row gives exactly the original boxes, even
when a box is wider than the available room. -/
theorem Box.broken_flatten (gap across : Pixels) (kids : List (Box M)) :
    (Box.broken gap across kids [] 0).flatten = kids := by
  have go : ∀ (rest line : List (Box M)) (used : Pixels),
      (Box.broken gap across rest line used).flatten = line.reverse ++ rest := by
    intro rest
    induction rest with
    | nil => intro line used; cases line <;> simp [Box.broken]
    | cons b rest ih =>
      intro line used
      cases line with
      | nil => simp [Box.broken, ih]
      | cons x xs =>
        simp only [Box.broken]
        split <;> simp [ih]
  simpa using go kids [] 0

/-- A flow's lines as boxes: a row, or rows in a column whose baseline is
its first line's. -/
def Box.lines (gap lineGap : Pixels) : List (List (Box M)) → Box M
  | [] => .row .baseline gap []
  | [line] => .row .baseline gap line
  | line :: more => .column lineGap [] (.row .baseline gap line) (more.map (.row .baseline gap))

mutual
/-- A box with its choices made for the room there is.

- An `either` takes the first preferred form that asks for no more than
  the room and the ribbon. Where none does it takes the last, chosen for
  the room, unless a preferred form is no wider than that came out.
- A `flow` breaks where a line would pass the room or the ribbon.
- A row gives each box its least width and what the boxes before it left
  of the room to spare.

The ribbon is how wide a form may be and still be preferred, however
much room there is: what's read across is tiring past a width. -/
def Box.choose (room ribbon : Pixels) : Box M → Box M
  | .leaf asks draw => .leaf asks draw
  | .row align gap kids =>
    .row align gap (Box.chooseAlong ribbon (room - spaced gap (Box.leasts kids)) kids).1
  | .rowTop gap before on after =>
    let spare := room - spaced gap (Box.leasts before ++ on.least :: Box.leasts after)
    let a := Box.chooseAlong ribbon spare before
    let b := on.choose (on.least + a.2) ribbon
    let c := Box.chooseAlong ribbon (on.least + a.2 - b.natural.width) after
    .rowTop gap a.1 b c.1
  | .column gap above on below =>
    .column gap (Box.chooseEach room ribbon above) (on.choose room ribbon) (Box.chooseEach room ribbon below)
  | .layers kids => .layers (Box.chooseEach room ribbon kids)
  | .pad left top right bottom kid => .pad left top right bottom (kid.choose (room - left - right) ribbon)
  | .center kid => .center (kid.choose room ribbon)
  | .flow gap lineGap kids =>
    Box.lines gap lineGap (Box.broken gap (min room ribbon) (Box.chooseEach room ribbon kids) [] 0)
  | .either preferred last =>
    match Box.fitting (min room ribbon) preferred with
    | some form => form.first
    | none =>
      let made := last.choose room ribbon
      match Box.fitting made.natural.width preferred with
      | some form => form.first
      | none => made
  | .marked mark kid given => .marked mark (kid.choose room ribbon) given
  | .slot i asks least _ =>
    if asks.width ≤ min room ribbon then .slot i asks asks.width none
    else .slot i ⟨min least asks.width, asks.ascent, asks.descent⟩ (min least asks.width) none

/-- Each of some boxes chosen for the same room. -/
def Box.chooseEach (room ribbon : Pixels) : List (Box M) → List (Box M)
  | [] => []
  | b :: rest => b.choose room ribbon :: Box.chooseEach room ribbon rest

/-- A row's boxes chosen one after another: each for its least width and
what's to `spare`. What it leaves to spare goes on to the next, and what
the last leaves is given back. -/
def Box.chooseAlong (ribbon : Pixels) : Pixels → List (Box M) → List (Box M) × Pixels
  | spare, [] => ([], spare)
  | spare, b :: rest =>
    let made := b.choose (b.least + spare) ribbon
    let more := Box.chooseAlong ribbon (b.least + spare - made.natural.width) rest
    (made :: more.1, more.2)
end

/-- Text on one line: it asks for how far it goes and its font's reach
above and below the baseline, and draws from the left end of that
baseline, whatever room it's given. -/
def Box.text (font : Font) (size : Pixels) (color : UInt32) (t : String) : Box M :=
  .leaf ⟨font.advance size t, font.ascent size, font.descent size⟩ fun _ => [.text ⟨0, 0⟩ font size color t]

/-! ## Placing -/

/-- The room something placed reaches over, from the left end of its
baseline: how far left and right of it, and how far above and below. -/
structure Reach where
  left : Offset
  right : Offset
  top : Offset
  bottom : Offset
  deriving DecidableEq, Repr, Inhabited

namespace Reach

/-- What a room reaches over, its baseline's left end at a point. -/
def of (at_ : Point) (room : Extent) : Reach :=
  ⟨at_.x, at_.x + room.width, at_.y - room.ascent, at_.y + room.descent⟩

/-- A reach from further off: what it's measured from is at a point. -/
def from_ (at_ : Point) (r : Reach) : Reach := ⟨r.left + at_.x, r.right + at_.x, r.top + at_.y, r.bottom + at_.y⟩

/-- The least reach that's over two. -/
def join (a b : Reach) : Reach :=
  ⟨if a.left.count ≤ b.left.count then a.left else b.left, if a.right.count ≤ b.right.count then b.right else a.right,
    if a.top.count ≤ b.top.count then a.top else b.top, if a.bottom.count ≤ b.bottom.count then b.bottom else a.bottom⟩

/-- Whether a point is in it. -/
def holds (r : Reach) (p : Point) : Bool :=
  r.left.count ≤ p.x.count && p.x.count < r.right.count && r.top.count ≤ p.y.count && p.y.count < r.bottom.count

/-- Whether any of it is between two heights, or at one of them. -/
def shows (r : Reach) (top bottom : Offset) : Bool := r.top.count ≤ bottom.count && top.count ≤ r.bottom.count

end Reach

/-- What's known of something placed without looking in it: how many
marks are in it, and the room everything in it reaches over, if there's
anything. -/
structure Measure where
  marks : Nat
  reach : Option Reach
  deriving DecidableEq, Repr, Inhabited

namespace Measure

def none : Measure := ⟨0, .none⟩

/-- Two things' measure, one after the other. -/
def join (a b : Measure) : Measure :=
  ⟨a.marks + b.marks,
    match a.reach, b.reach with
    | some x, some y => some (x.join y)
    | some x, .none => some x
    | .none, y => y⟩

/-- A measure from further off. -/
def from_ (at_ : Point) (m : Measure) : Measure := ⟨m.marks, m.reach.map (·.from_ at_)⟩

end Measure

/-- Boxes with their places. It's a tree, as the boxes are, and each
thing in it is placed from the group it's in: when something grows, what
comes after it in each group up to the root moves, and nothing inside
what moved changes. -/
inductive Placed (M : Type) where
  /-- A leaf's shapes, drawn for the room it was given. No function is
  left: these can be compared. -/
  | shapes (room : Extent) (shapes : List Shape)
  /-- Something that can be chosen, and its room, for the pointer and
  for the outline of what's selected: what its box asked for, or where
  the box says so (`Box.marked`'s `given`) what it was given. -/
  | mark (mark : M) (room : Extent) (kid : Placed M)
  /-- Each with where the left end of its baseline is from the left end
  of the group's; and the group's measure, so what's in it needn't be
  looked at to know there's nothing to find (`Placed.grouped` makes it,
  and `Placed.sound` says it's true). -/
  | group (measure : Measure) (kids : List (Point × Placed M))
  deriving Inhabited

/-- How many marks are in something placed, and the room it reaches
over: read of its top, not worked out. -/
def Placed.measure : Placed M → Measure
  | .shapes room _ => ⟨0, some (.of ⟨0, 0⟩ room)⟩
  | .mark _ room kid => Measure.join ⟨1, some (.of ⟨0, 0⟩ room)⟩ kid.measure
  | .group measure _ => measure

/-- The measure of things placed in a group. -/
def Placed.measureAmong : List (Point × Placed M) → Measure
  | [] => .none
  | (at_, kid) :: rest => Measure.join (kid.measure.from_ at_) (Placed.measureAmong rest)

/-- A group, with its measure. -/
def Placed.grouped (kids : List (Point × Placed M)) : Placed M := .group (Placed.measureAmong kids) kids

/-- How a group places its boxes: what room each is given, where each
goes, and how far each moves the next along. -/
structure Places where
  /-- The room a box of a size is given. -/
  give : Extent → Extent
  /-- Where a box of a size goes, `along` being how far the boxes before
  it have come. -/
  point : Extent → Pixels → Point
  step : Extent → Pixels

/-- How far some boxes come along. -/
def Places.along (p : Places) (start : Pixels) : List Extent → Pixels
  | [] => start
  | e :: es => p.along (start + p.step e) es

/-- Baselines level: each box is given the row's height. -/
def Places.row (gap : Pixels) (size : Extent) : Places where
  give e := ⟨e.width, size.ascent, size.descent⟩
  point _ along := ⟨along, 0⟩
  step e := e.width + gap

/-- Middles level: each box is given the row's height, about its own
middle. -/
def Places.centred (gap : Pixels) (size : Extent) : Places where
  give e := ⟨e.width, e.ascent + (size.height - e.height).half,
    e.descent + (size.height - e.height - (size.height - e.height).half)⟩
  point e along := ⟨along, (e.ascent + (size.height - e.height).half : Pixels) - (size.ascent : Offset)⟩
  step e := e.width + gap

/-- Tops level: each box is given the row's height from its own top. -/
def Places.tops (gap : Pixels) (size : Extent) : Places where
  give e := ⟨e.width, e.ascent, size.height - e.ascent⟩
  point e along := ⟨along, (e.ascent : Offset) - size.ascent⟩
  step e := e.width + gap

/-- One under another: each box is given the column's width. -/
def Places.column (gap : Pixels) (size : Extent) : Places where
  give e := ⟨size.width, e.ascent, e.descent⟩
  point e along := ⟨0, (along + e.ascent : Pixels) - (size.ascent : Offset)⟩
  step e := e.height + gap

/-- One over another: each box is given the whole. -/
def Places.over (size : Extent) : Places where
  give _ := size
  point _ _ := ⟨0, 0⟩
  step _ := 0

mutual
/-- A box placed in the room it's given. A leaf draws for that room; a
group gives each of its boxes room by its own size, whatever it was
given itself; padding and a mark pass on what they're given. A box with
choices left is placed as it asks to be. -/
def Box.place (given : Extent) : Box M → Placed M
  | .leaf _ draw => .shapes given (draw given)
  | .row .baseline gap kids =>
    .grouped (Box.placeEach (.row gap (.beside .baseline gap (Box.naturals kids))) 0 kids)
  | .row .center gap kids =>
    .grouped (Box.placeEach (.centred gap (.beside .center gap (Box.naturals kids))) 0 kids)
  | .rowTop gap before on after =>
    let size := Extent.besideTops gap (Box.naturals before) on.natural (Box.naturals after)
    let places := Places.tops gap size
    let here := places.along 0 (Box.naturals before)
    .grouped (Box.placeEach places 0 before ++
      (places.point on.natural here, on.place (places.give on.natural)) ::
      Box.placeEach places (here + places.step on.natural) after)
  | .column gap above on below =>
    let places := Places.column gap (.under gap (Box.naturals above) on.natural (Box.naturals below))
    let here := places.along 0 (Box.naturals above)
    .grouped (Box.placeEach places 0 above ++
      (places.point on.natural here, on.place (places.give on.natural)) ::
      Box.placeEach places (here + places.step on.natural) below)
  | .layers kids => .grouped (Box.placeEach (.over (.over (Box.naturals kids))) 0 kids)
  | .pad left top right bottom kid =>
    .grouped [(⟨left, 0⟩, kid.place ⟨given.width - left - right, given.ascent - top, given.descent - bottom⟩)]
  | .center kid =>
    .grouped [(⟨(given.width - kid.natural.width).half, 0⟩,
      kid.place ⟨kid.natural.width, given.ascent, given.descent⟩)]
  | .flow gap _ kids =>
    .grouped (Box.placeEach (.row gap (.beside .baseline gap (Box.naturals kids))) 0 kids)
  | .either [] last => last.place given
  | .either (first :: _) _ => first.place given
  | .marked mark kid whole => .mark mark (if whole then given else kid.natural) (kid.place given)
  | .slot _ _ _ _ => .shapes given []

/-- Some boxes placed one after another. -/
def Box.placeEach (places : Places) : Pixels → List (Box M) → List (Point × Placed M)
  | _, [] => []
  | along, b :: rest =>
    (places.point b.natural along, b.place (places.give b.natural)) ::
      Box.placeEach places (along + places.step b.natural) rest
end

/-! ## Laws: counting in pixels -/

/-- Turns what's said of pixels into what's said of their counts. -/
macro "px_omega" : tactic =>
  `(tactic| (simp only [Pixels.le_def, Pixels.lt_def, Pixels.count_add, Pixels.count_sub, Pixels.count_max,
      Pixels.count_min, Pixels.count_zero, Pixels.count_half, Extent.le_def, Extent.height, Pixels.ext_iff,
      Nat.not_le, Nat.not_lt] at *; omega))

/-! ## Laws: a box as it asks to be -/

mutual
/-- A box as it asks to be has nothing left to choose. -/
theorem Box.first_settled : ∀ b : Box M, b.first.settled = true
  | .leaf _ _ => by simp [Box.first, Box.settled]
  | .row _ _ kids => by simp [Box.first, Box.settled, Box.firsts_settled kids]
  | .rowTop _ before on after => by
    simp [Box.first, Box.settled, Box.firsts_settled before, Box.first_settled on, Box.firsts_settled after]
  | .column _ above on below => by
    simp [Box.first, Box.settled, Box.firsts_settled above, Box.first_settled on, Box.firsts_settled below]
  | .layers kids => by simp [Box.first, Box.settled, Box.firsts_settled kids]
  | .pad _ _ _ _ kid => by simp [Box.first, Box.settled, Box.first_settled kid]
  | .center kid => by simp [Box.first, Box.settled, Box.first_settled kid]
  | .flow _ _ kids => by simp [Box.first, Box.settled, Box.firsts_settled kids]
  | .either [] last => by simp [Box.first, Box.first_settled last]
  | .either (first :: _) _ => by simp [Box.first, Box.first_settled first]
  | .marked _ kid _ => by simp [Box.first, Box.settled, Box.first_settled kid]
  | .slot _ _ _ _ => by simp [Box.first, Box.settled]

theorem Box.firsts_settled : ∀ bs : List (Box M), Box.allSettled (Box.firsts bs) = true
  | [] => by simp [Box.firsts, Box.allSettled]
  | b :: rest => by simp [Box.firsts, Box.allSettled, Box.first_settled b, Box.firsts_settled rest]
end

mutual
/-- A box as it asks to be is the size the box asks for. -/
theorem Box.first_natural : ∀ b : Box M, b.first.natural = b.natural
  | .leaf _ _ => by simp [Box.first, Box.natural]
  | .row _ _ kids => by simp [Box.first, Box.natural, Box.firsts_naturals kids]
  | .rowTop _ before on after => by
    simp [Box.first, Box.natural, Box.firsts_naturals before, Box.first_natural on, Box.firsts_naturals after]
  | .column _ above on below => by
    simp [Box.first, Box.natural, Box.firsts_naturals above, Box.first_natural on, Box.firsts_naturals below]
  | .layers kids => by simp [Box.first, Box.natural, Box.firsts_naturals kids]
  | .pad _ _ _ _ kid => by simp [Box.first, Box.natural, Box.first_natural kid]
  | .center kid => by simp [Box.first, Box.natural, Box.first_natural kid]
  | .flow _ _ kids => by simp [Box.first, Box.natural, Box.firsts_naturals kids]
  | .either [] last => by simp [Box.first, Box.natural, Box.first_natural last]
  | .either (first :: _) _ => by simp [Box.first, Box.natural, Box.first_natural first]
  | .marked _ kid _ => by simp [Box.first, Box.natural, Box.first_natural kid]
  | .slot _ _ _ _ => by simp [Box.first, Box.natural]

theorem Box.firsts_naturals : ∀ bs : List (Box M), Box.naturals (Box.firsts bs) = Box.naturals bs
  | [] => by simp [Box.firsts, Box.naturals]
  | b :: rest => by simp [Box.firsts, Box.naturals, Box.first_natural b, Box.firsts_naturals rest]
end

mutual
/-- A box with nothing left to choose is as it asks to be. -/
theorem Box.first_of_settled : ∀ b : Box M, b.settled = true → b.first = b
  | .leaf _ _, _ => by simp [Box.first]
  | .row _ _ kids, h => by
    simp only [Box.settled] at h; simp [Box.first, Box.firsts_of_settled kids h]
  | .rowTop _ before on after, h => by
    simp only [Box.settled, Bool.and_eq_true] at h
    simp [Box.first, Box.firsts_of_settled before h.1.1, Box.first_of_settled on h.1.2, Box.firsts_of_settled after h.2]
  | .column _ above on below, h => by
    simp only [Box.settled, Bool.and_eq_true] at h
    simp [Box.first, Box.firsts_of_settled above h.1.1, Box.first_of_settled on h.1.2, Box.firsts_of_settled below h.2]
  | .layers kids, h => by
    simp only [Box.settled] at h; simp [Box.first, Box.firsts_of_settled kids h]
  | .pad _ _ _ _ kid, h => by
    simp only [Box.settled] at h; simp [Box.first, Box.first_of_settled kid h]
  | .center kid, h => by
    simp only [Box.settled] at h; simp [Box.first, Box.first_of_settled kid h]
  | .flow _ _ _, h => by simp [Box.settled] at h
  | .either _ _, h => by simp [Box.settled] at h
  | .marked _ kid _, h => by
    simp only [Box.settled] at h; simp [Box.first, Box.first_of_settled kid h]
  | .slot _ _ _ _, h => by
    simp only [Box.settled, decide_eq_true_eq] at h; simp [Box.first, h.1, h.2]

theorem Box.firsts_of_settled : ∀ bs : List (Box M), Box.allSettled bs = true → Box.firsts bs = bs
  | [], _ => by simp [Box.firsts]
  | b :: rest, h => by
    simp only [Box.allSettled, Bool.and_eq_true] at h
    simp [Box.firsts, Box.first_of_settled b h.1, Box.firsts_of_settled rest h.2]
end

/-! ## Laws: one case for each way boxes go together -/

section
set_option linter.unusedSectionVars false
variable {P : Box M → Prop}
  (leaf : ∀ asks draw, P (.leaf asks draw))
  (row : ∀ align gap kids, (∀ k ∈ kids, P k) → P (.row align gap kids))
  (rowTop : ∀ gap before on after, (∀ k ∈ before, P k) → P on → (∀ k ∈ after, P k) → P (.rowTop gap before on after))
  (column : ∀ gap above on below, (∀ k ∈ above, P k) → P on → (∀ k ∈ below, P k) → P (.column gap above on below))
  (layers : ∀ kids, (∀ k ∈ kids, P k) → P (.layers kids))
  (pad : ∀ left top right bottom kid, P kid → P (.pad left top right bottom kid))
  (center : ∀ kid, P kid → P (.center kid))
  (flow : ∀ gap lineGap kids, (∀ k ∈ kids, P k) → P (.flow gap lineGap kids))
  (either : ∀ preferred last, (∀ k ∈ preferred, P k) → P last → P (.either preferred last))
  (marked : ∀ mark kid given, P kid → P (.marked mark kid given))
  (slot : ∀ i asks least margin, P (.slot i asks least margin))
include leaf row rowTop column layers pad center flow either marked slot

mutual
/-- What holds of every box, shown of each kind from its boxes. -/
theorem Box.induct : ∀ b : Box M, P b
  | .leaf asks draw => leaf asks draw
  | .row align gap kids => row align gap kids (Box.inductAll kids)
  | .rowTop gap before on after =>
    rowTop gap before on after (Box.inductAll before) (Box.induct on) (Box.inductAll after)
  | .column gap above on below =>
    column gap above on below (Box.inductAll above) (Box.induct on) (Box.inductAll below)
  | .layers kids => layers kids (Box.inductAll kids)
  | .pad left top right bottom kid => pad left top right bottom kid (Box.induct kid)
  | .center kid => center kid (Box.induct kid)
  | .flow gap lineGap kids => flow gap lineGap kids (Box.inductAll kids)
  | .either preferred last => either preferred last (Box.inductAll preferred) (Box.induct last)
  | .marked mark kid given => marked mark kid given (Box.induct kid)
  | .slot i asks least margin => slot i asks least margin

theorem Box.inductAll : ∀ bs : List (Box M), ∀ b ∈ bs, P b
  | [], _, h => by simp at h
  | b :: rest, c, h => by
    rcases List.mem_cons.mp h with h | h
    · exact h ▸ Box.induct b
    · exact Box.inductAll rest c h
end
end

/-! ## Laws: lengths end to end -/

theorem run_append (gap : Pixels) : ∀ a b : List Pixels, run gap (a ++ b) = run gap a + run gap b
  | [], b => by simp [run]; px_omega
  | x :: a, b => by have := run_append gap a b; simp [run]; px_omega

theorem run_reverse (gap : Pixels) : ∀ a : List Pixels, run gap a.reverse = run gap a
  | [] => rfl
  | x :: a => by have := run_reverse gap a; simp [run, run_append]; px_omega

theorem gap_le_run (gap : Pixels) : ∀ a : List Pixels, a ≠ [] → gap ≤ run gap a
  | [], h => by simp at h
  | x :: a, _ => by simp [run]; px_omega

theorem mem_le_run (gap : Pixels) : ∀ (a : List Pixels) (x : Pixels), x ∈ a → gap + x ≤ run gap a
  | [], _, h => by simp at h
  | y :: a, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp [run]; px_omega
    · have := mem_le_run gap a x h; simp [run]; px_omega

theorem mem_le_spaced (gap : Pixels) (a : List Pixels) (x : Pixels) (h : x ∈ a) : x ≤ spaced gap a := by
  have := mem_le_run gap a x h; simp only [spaced]; px_omega

theorem le_widest : ∀ (es : List Extent) (e : Extent), e ∈ es → e.width ≤ widest es
  | [], _, h => by simp at h
  | x :: es, e, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp [widest]; px_omega
    · have := le_widest es e h; simp [widest]; px_omega

theorem widest_le (m : Pixels) : ∀ es : List Extent, (∀ e ∈ es, e.width ≤ m) → widest es ≤ m
  | [], _ => by simp [widest]; px_omega
  | x :: es, h => by
    have := widest_le m es (fun e he => h e (by simp [he])); have := h x (by simp); simp [widest]; px_omega

/-- The widths some boxes ask for. -/
def Box.widths : List (Box M) → List Pixels
  | [] => []
  | b :: rest => b.natural.width :: Box.widths rest

theorem Box.widths_eq : ∀ bs : List (Box M), (Box.naturals bs).map (·.width) = Box.widths bs
  | [] => rfl
  | b :: rest => by simp [Box.naturals, Box.widths, Box.widths_eq rest]

theorem Box.naturals_append : ∀ a b : List (Box M), Box.naturals (a ++ b) = Box.naturals a ++ Box.naturals b
  | [], _ => rfl
  | x :: a, b => by simp [Box.naturals, Box.naturals_append a b]

theorem Box.widths_append : ∀ a b : List (Box M), Box.widths (a ++ b) = Box.widths a ++ Box.widths b
  | [], _ => rfl
  | x :: a, b => by simp [Box.widths, Box.widths_append a b]

theorem Box.leasts_append : ∀ a b : List (Box M), Box.leasts (a ++ b) = Box.leasts a ++ Box.leasts b
  | [], _ => rfl
  | x :: a, b => by simp [Box.leasts, Box.leasts_append a b]

theorem Box.firsts_append : ∀ a b : List (Box M), Box.firsts (a ++ b) = Box.firsts a ++ Box.firsts b
  | [], _ => rfl
  | x :: a, b => by simp [Box.firsts, Box.firsts_append a b]

theorem Box.firsts_length : ∀ a : List (Box M), (Box.firsts a).length = a.length
  | [] => rfl
  | x :: a => by simp [Box.firsts, Box.firsts_length a]

theorem Box.widths_reverse : ∀ a : List (Box M), Box.widths a.reverse = (Box.widths a).reverse
  | [] => rfl
  | x :: a => by simp [Box.widths, Box.widths_append, Box.widths_reverse a]

theorem Box.natural_mem : ∀ (bs : List (Box M)) (e : Extent), e ∈ Box.naturals bs → ∃ b ∈ bs, b.natural = e
  | [], _, h => by simp [Box.naturals] at h
  | b :: rest, e, h => by
    simp only [Box.naturals, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨b, by simp, rfl⟩
    · obtain ⟨c, hc, rfl⟩ := Box.natural_mem rest e h; exact ⟨c, by simp [hc], rfl⟩

theorem Box.mem_naturals : ∀ (bs : List (Box M)) (b : Box M), b ∈ bs → b.natural ∈ Box.naturals bs
  | [], _, h => by simp at h
  | x :: rest, b, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp [Box.naturals]
    · simp [Box.naturals, Box.mem_naturals rest b h]

theorem Box.mem_widths : ∀ (bs : List (Box M)) (b : Box M), b ∈ bs → b.natural.width ∈ Box.widths bs
  | [], _, h => by simp at h
  | x :: rest, b, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp [Box.widths]
    · simp [Box.widths, Box.mem_widths rest b h]

theorem Box.mem_leasts : ∀ (bs : List (Box M)) (b : Box M), b ∈ bs → b.least ∈ Box.leasts bs
  | [], _, h => by simp at h
  | x :: rest, b, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp [Box.leasts]
    · simp [Box.leasts, Box.mem_leasts rest b h]

theorem Box.le_leastOf : ∀ (bs : List (Box M)) (b : Box M), b ∈ bs → b.least ≤ Box.leastOf bs
  | [], _, h => by simp at h
  | x :: rest, b, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp [Box.leastOf]; px_omega
    · have := Box.le_leastOf rest b h; simp [Box.leastOf]; px_omega

theorem Box.leastOf_le (m : Pixels) : ∀ bs : List (Box M), (∀ b ∈ bs, b.least ≤ m) → Box.leastOf bs ≤ m
  | [], _ => by simp [Box.leastOf]; px_omega
  | x :: rest, h => by
    have := Box.leastOf_le m rest (fun b hb => h b (by simp [hb])); have := h x (by simp)
    simp [Box.leastOf]; px_omega

theorem Box.run_leasts_le (gap : Pixels) : ∀ bs : List (Box M), (∀ b ∈ bs, b.least ≤ b.natural.width) →
    run gap (Box.leasts bs) ≤ run gap (Box.widths bs)
  | [], _ => by simp [Box.leasts, Box.widths]; px_omega
  | x :: rest, h => by
    have := Box.run_leasts_le gap rest (fun b hb => h b (by simp [hb])); have := h x (by simp)
    simp [Box.leasts, Box.widths, run]; px_omega

/-- A row's width is its boxes' end to end. -/
theorem Box.row_width (align : Align) (gap : Pixels) (kids : List (Box M)) :
    (Box.row align gap kids).natural.width = spaced gap (Box.widths kids) := by
  cases align <;> simp [Box.natural, Extent.beside, Box.widths_eq]

theorem Box.rowTop_width (gap : Pixels) (before : List (Box M)) (on : Box M) (after : List (Box M)) :
    (Box.rowTop gap before on after).natural.width = spaced gap (Box.widths (before ++ on :: after)) := by
  simp [Box.natural, Extent.besideTops, Box.naturals_append, Box.naturals, ← Box.widths_eq]

theorem Box.rowTop_least (gap : Pixels) (before : List (Box M)) (on : Box M) (after : List (Box M)) :
    (Box.rowTop gap before on after).least = spaced gap (Box.leasts (before ++ on :: after)) := by
  simp [Box.least, Box.leasts_append, Box.leasts]

theorem Box.column_width (gap : Pixels) (above : List (Box M)) (on : Box M) (below : List (Box M)) :
    (Box.column gap above on below).natural.width = widest (Box.naturals (above ++ on :: below)) := by
  simp [Box.natural, Extent.under, Box.naturals_append, Box.naturals]

theorem Box.flow_width (gap lineGap : Pixels) (kids : List (Box M)) :
    (Box.flow gap lineGap kids).natural.width = spaced gap (Box.widths kids) := by
  simp [Box.natural, Extent.beside, Box.widths_eq]

theorem Box.narrowest_le_first (first : Box M) (rest : List (Box M)) (w : Pixels) :
    Box.narrowest (first :: rest) w ≤ first.natural.width := by
  simp [Box.narrowest]; px_omega

theorem Box.narrowest_cases (m w : Pixels) : ∀ forms : List (Box M), Box.narrowest forms w ≤ m →
    (∃ form ∈ forms, form.natural.width ≤ m) ∨ w ≤ m
  | [], h => by simp [Box.narrowest] at h; exact .inr h
  | b :: rest, h => by
    simp only [Box.narrowest] at h
    by_cases hb : b.natural.width ≤ m
    · exact .inl ⟨b, by simp, hb⟩
    · rcases Box.narrowest_cases m w rest (by px_omega) with ⟨f, hf, hw⟩ | hw
      · exact .inl ⟨f, by simp [hf], hw⟩
      · exact .inr hw

/-- The least a box can come to is no more than it asks for. -/
theorem Box.least_le_natural (b : Box M) : b.least ≤ b.natural.width := by
  induction b using Box.induct with
  | leaf asks draw => simp [Box.least, Box.natural]; px_omega
  | row align gap kids ih =>
    have := Box.run_leasts_le gap kids ih
    rw [Box.row_width]; simp only [Box.least, spaced]; px_omega
  | rowTop gap before on after ihb iho iha =>
    have := Box.run_leasts_le gap (before ++ on :: after) (by
      intro b hb; simp only [List.mem_append, List.mem_cons] at hb
      rcases hb with hb | rfl | hb
      · exact ihb b hb
      · exact iho
      · exact iha b hb)
    rw [Box.rowTop_width, Box.rowTop_least]; simp only [spaced]; px_omega
  | column gap above on below iha iho ihb =>
    rw [Box.column_width]
    have h1 := Box.leastOf_le (widest (Box.naturals (above ++ on :: below))) above (fun b hb => by
      have := iha b hb
      have := le_widest _ _ (Box.mem_naturals (above ++ on :: below) b (by simp [hb])); px_omega)
    have h2 := Box.leastOf_le (widest (Box.naturals (above ++ on :: below))) below (fun b hb => by
      have := ihb b hb
      have := le_widest _ _ (Box.mem_naturals (above ++ on :: below) b (by simp [hb])); px_omega)
    have h3 := le_widest _ _ (Box.mem_naturals (above ++ on :: below) on (by simp))
    simp only [Box.least]; px_omega
  | layers kids ih =>
    simp only [Box.least, Box.natural, Extent.over]
    exact Box.leastOf_le _ kids (fun b hb => by
      have := ih b hb; have := le_widest _ _ (Box.mem_naturals kids b hb); px_omega)
  | pad left top right bottom kid ih => simp only [Box.least, Box.natural, Extent.padded]; px_omega
  | center kid ih => simp only [Box.least, Box.natural]; exact ih
  | flow gap lineGap kids ih =>
    rw [Box.flow_width]; simp only [Box.least]
    exact Box.leastOf_le _ kids (fun b hb => by
      have := ih b hb; have := mem_le_spaced gap _ _ (Box.mem_widths kids b hb); px_omega)
  | either preferred last ihp ihl =>
    cases preferred with
    | nil => simpa [Box.least, Box.narrowest, Box.natural] using ihl
    | cons first rest => simpa [Box.least, Box.natural] using Box.narrowest_le_first first rest last.least
  | marked mark kid whole ih => simpa [Box.least, Box.natural] using ih
  | slot i asks least margin => simp only [Box.least, Box.natural]; px_omega

/-! ## Laws: choosing leaves nothing to choose -/

theorem Box.allSettled_iff : ∀ bs : List (Box M), Box.allSettled bs = true ↔ ∀ b ∈ bs, b.settled = true
  | [] => by simp [Box.allSettled]
  | b :: rest => by simp [Box.allSettled, Box.allSettled_iff rest]

theorem Box.fitting_some (width : Pixels) : ∀ (forms : List (Box M)) (form : Box M),
    Box.fitting width forms = some form → form ∈ forms ∧ form.natural.width ≤ width
  | [], _, h => by simp [Box.fitting] at h
  | b :: rest, form, h => by
    simp only [Box.fitting] at h
    split at h
    · cases h; simp_all
    · have := Box.fitting_some width rest form h; simp_all

theorem Box.fitting_none (width : Pixels) : ∀ (forms : List (Box M)),
    Box.fitting width forms = none → ∀ form ∈ forms, width < form.natural.width
  | [], _ => by simp
  | b :: rest, h => by
    simp only [Box.fitting] at h
    split at h
    · cases h
    · intro form hf
      rcases List.mem_cons.mp hf with rfl | hf
      · px_omega
      · exact Box.fitting_none width rest h form hf

theorem Box.broken_settled (gap across : Pixels) : ∀ (bs line : List (Box M)) (used : Pixels),
    (∀ b ∈ bs, b.settled = true) → (∀ b ∈ line, b.settled = true) →
    ∀ l ∈ Box.broken gap across bs line used, ∀ b ∈ l, b.settled = true
  | [], [], _, _, _ => by simp [Box.broken]
  | [], x :: line, _, _, hl => by
    simp only [Box.broken, List.mem_singleton]
    rintro l rfl b hb
    exact hl b (by simp at hb; simp; exact hb.symm)
  | b :: rest, [], _, hb, _ => by
    simp only [Box.broken]
    exact Box.broken_settled gap across rest [b] _ (fun c hc => hb c (by simp [hc])) (fun c hc => hb c (by simp_all))
  | b :: rest, x :: line, used, hb, hl => by
    simp only [Box.broken]
    split
    · exact Box.broken_settled gap across rest (b :: x :: line) _ (fun c hc => hb c (by simp [hc]))
        (fun c hc => by rcases List.mem_cons.mp hc with rfl | hc; exact hb _ (by simp); exact hl c hc)
    · intro l hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · intro c hc; exact hl c (by simp at hc; simp; exact hc.symm)
      · exact Box.broken_settled gap across rest [b] _ (fun c hc => hb c (by simp [hc])) (fun c hc => hb c (by simp_all)) l hmem

theorem Box.lines_settled (gap lineGap : Pixels) : ∀ ls : List (List (Box M)),
    (∀ l ∈ ls, ∀ b ∈ l, b.settled = true) → (Box.lines gap lineGap ls).settled = true
  | [], _ => by simp [Box.lines, Box.settled, Box.allSettled]
  | [line], h => by
    simp only [Box.lines, Box.settled]
    exact (Box.allSettled_iff line).mpr (h line (by simp))
  | line :: l :: more, h => by
    simp only [Box.lines, Box.settled, Box.allSettled, Bool.true_and, Bool.and_eq_true]
    refine ⟨(Box.allSettled_iff line).mpr (h line (by simp)), (Box.allSettled_iff _).mpr ?_⟩
    intro b hb
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hb
    simp only [Box.settled]
    exact (Box.allSettled_iff l').mpr (h l' (by simp_all))

mutual
theorem Box.choose_settled : ∀ (b : Box M) (room ribbon : Pixels), (b.choose room ribbon).settled = true
  | .leaf _ _, _, _ => by simp [Box.choose, Box.settled]
  | .row _ _ kids, _, ribbon => by simp [Box.choose, Box.settled, Box.chooseAlong_settled kids ribbon]
  | .rowTop _ before on after, _, ribbon => by
    simp [Box.choose, Box.settled, Box.chooseAlong_settled before ribbon, Box.choose_settled on,
      Box.chooseAlong_settled after ribbon]
  | .column _ above on below, room, ribbon => by
    simp [Box.choose, Box.settled, Box.chooseEach_settled above room ribbon, Box.choose_settled on,
      Box.chooseEach_settled below room ribbon]
  | .layers kids, room, ribbon => by simp [Box.choose, Box.settled, Box.chooseEach_settled kids room ribbon]
  | .pad _ _ _ _ kid, _, _ => by simp [Box.choose, Box.settled, Box.choose_settled kid]
  | .center kid, _, _ => by simp [Box.choose, Box.settled, Box.choose_settled kid]
  | .flow gap lineGap kids, room, ribbon => by
    simp only [Box.choose]
    exact Box.lines_settled gap lineGap _ (Box.broken_settled gap _ _ [] 0
      ((Box.allSettled_iff _).mp (Box.chooseEach_settled kids room ribbon)) (by simp))
  | .either preferred last, room, ribbon => by
    simp only [Box.choose]
    split
    · exact Box.first_settled _
    · split
      · exact Box.first_settled _
      · exact Box.choose_settled last room ribbon
  | .marked _ kid _, _, _ => by simp [Box.choose, Box.settled, Box.choose_settled kid]
  | .slot _ _ _ _, _, _ => by simp only [Box.choose]; split <;> simp [Box.settled]

theorem Box.chooseEach_settled : ∀ (bs : List (Box M)) (room ribbon : Pixels),
    Box.allSettled (Box.chooseEach room ribbon bs) = true
  | [], _, _ => by simp [Box.chooseEach, Box.allSettled]
  | b :: rest, room, ribbon => by
    simp [Box.chooseEach, Box.allSettled, Box.choose_settled b, Box.chooseEach_settled rest]

theorem Box.chooseAlong_settled : ∀ (bs : List (Box M)) (ribbon spare : Pixels),
    Box.allSettled (Box.chooseAlong ribbon spare bs).1 = true
  | [], _, _ => by simp [Box.chooseAlong, Box.allSettled]
  | b :: rest, ribbon, spare => by
    simp [Box.chooseAlong, Box.allSettled, Box.choose_settled b, Box.chooseAlong_settled rest]
end

/-! ## Laws: what choosing gives -/

theorem Box.chooseAlong_append (ribbon : Pixels) : ∀ (xs ys : List (Box M)) (spare : Pixels),
    Box.chooseAlong ribbon spare (xs ++ ys) =
      ((Box.chooseAlong ribbon spare xs).1 ++ (Box.chooseAlong ribbon (Box.chooseAlong ribbon spare xs).2 ys).1,
        (Box.chooseAlong ribbon (Box.chooseAlong ribbon spare xs).2 ys).2)
  | [], _, _ => by simp [Box.chooseAlong]
  | x :: xs, ys, spare => by simp [Box.chooseAlong, Box.chooseAlong_append ribbon xs ys]

theorem Box.chooseAlong_length (ribbon : Pixels) : ∀ (bs : List (Box M)) (spare : Pixels),
    (Box.chooseAlong ribbon spare bs).1.length = bs.length
  | [], _ => by simp [Box.chooseAlong]
  | b :: rest, spare => by simp [Box.chooseAlong, Box.chooseAlong_length ribbon rest]

/-- A row with its tops level is chosen as its boxes in a line are. -/
theorem Box.choose_rowTop (room ribbon gap : Pixels) (before : List (Box M)) (on : Box M) (after : List (Box M)) :
    ∃ xs y zs, (Box.rowTop gap before on after).choose room ribbon = .rowTop gap xs y zs ∧
      xs ++ y :: zs = (Box.chooseAlong ribbon (room - spaced gap (Box.leasts (before ++ on :: after)))
        (before ++ on :: after)).1 ∧ xs.length = before.length := by
  simp only [Box.choose]
  exact ⟨_, _, _, rfl, by simp [Box.chooseAlong_append, Box.chooseAlong, Box.leasts_append, Box.leasts],
    Box.chooseAlong_length ..⟩

theorem Box.chooseAlong_first (gap ribbon : Pixels) : ∀ (bs : List (Box M)) (spare : Pixels),
    (∀ b ∈ bs, ∀ room ribbon, b.natural.width ≤ min room ribbon → b.choose room ribbon = b.first) →
    (∀ b ∈ bs, b.least ≤ b.natural.width) → (∀ b ∈ bs, b.natural.width ≤ ribbon) →
    run gap (Box.widths bs) ≤ run gap (Box.leasts bs) + spare →
    (Box.chooseAlong ribbon spare bs).1 = Box.firsts bs
  | [], _, _, _, _, _ => by simp [Box.chooseAlong, Box.firsts]
  | b :: rest, spare, hP, hE, hR, hS => by
    have hl := Box.run_leasts_le gap rest (fun c hc => hE c (by simp [hc]))
    have hr := hR b (by simp)
    simp only [Box.widths, Box.leasts, run] at hS
    have hb : b.choose (b.least + spare) ribbon = b.first := hP b (by simp) _ _ (by px_omega)
    have ih := Box.chooseAlong_first gap ribbon rest (b.least + spare - b.natural.width)
      (fun c hc => hP c (by simp [hc])) (fun c hc => hE c (by simp [hc])) (fun c hc => hR c (by simp [hc]))
      (by px_omega)
    simp [Box.chooseAlong, Box.firsts, hb, Box.first_natural, ih]

theorem Box.chooseAlong_fits (gap ribbon : Pixels) : ∀ (bs : List (Box M)) (spare : Pixels),
    (∀ b ∈ bs, ∀ room ribbon, b.least ≤ min room ribbon → (b.choose room ribbon).natural.width ≤ room) →
    (∀ b ∈ bs, b.least ≤ ribbon) →
    run gap (Box.widths (Box.chooseAlong ribbon spare bs).1) + (Box.chooseAlong ribbon spare bs).2 =
      run gap (Box.leasts bs) + spare
  | [], _, _, _ => by simp [Box.chooseAlong, Box.widths, Box.leasts]
  | b :: rest, spare, hP, hR => by
    have hr := hR b (by simp)
    have hb := hP b (by simp) (b.least + spare) ribbon (by px_omega)
    have ih := Box.chooseAlong_fits gap ribbon rest
      (b.least + spare - (b.choose (b.least + spare) ribbon).natural.width)
      (fun c hc => hP c (by simp [hc])) (fun c hc => hR c (by simp [hc]))
    simp only [Box.chooseAlong, Box.widths, Box.leasts, run]; px_omega

theorem Box.chooseAlong_same (ribbon : Pixels) : ∀ (bs : List (Box M)) (spare : Pixels),
    (∀ b ∈ bs, b.settled = true → ∀ room ribbon, b.choose room ribbon = b) → Box.allSettled bs = true →
    (Box.chooseAlong ribbon spare bs).1 = bs
  | [], _, _, _ => by simp [Box.chooseAlong]
  | b :: rest, spare, hP, hs => by
    simp only [Box.allSettled, Bool.and_eq_true] at hs
    simp [Box.chooseAlong, hP b (by simp) hs.1, Box.chooseAlong_same ribbon rest _ (fun c hc => hP c (by simp [hc])) hs.2]

theorem Box.chooseEach_first (room ribbon : Pixels) : ∀ bs : List (Box M),
    (∀ b ∈ bs, ∀ room ribbon, b.natural.width ≤ min room ribbon → b.choose room ribbon = b.first) →
    (∀ b ∈ bs, b.natural.width ≤ min room ribbon) → Box.chooseEach room ribbon bs = Box.firsts bs
  | [], _, _ => by simp [Box.chooseEach, Box.firsts]
  | b :: rest, hP, hw => by
    simp [Box.chooseEach, Box.firsts, hP b (by simp) _ _ (hw b (by simp)),
      Box.chooseEach_first room ribbon rest (fun c hc => hP c (by simp [hc])) (fun c hc => hw c (by simp [hc]))]

theorem Box.chooseEach_fits (room ribbon : Pixels) : ∀ bs : List (Box M),
    (∀ b ∈ bs, ∀ room ribbon, b.least ≤ min room ribbon → (b.choose room ribbon).natural.width ≤ room) →
    (∀ b ∈ bs, b.least ≤ min room ribbon) → ∀ c ∈ Box.chooseEach room ribbon bs, c.natural.width ≤ room
  | [], _, _ => by simp [Box.chooseEach]
  | b :: rest, hP, hw => by
    intro c hc
    simp only [Box.chooseEach, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact hP b (by simp) _ _ (hw b (by simp))
    · exact Box.chooseEach_fits room ribbon rest (fun c hc => hP c (by simp [hc])) (fun c hc => hw c (by simp [hc])) c hc

theorem Box.chooseEach_same (room ribbon : Pixels) : ∀ bs : List (Box M),
    (∀ b ∈ bs, b.settled = true → ∀ room ribbon, b.choose room ribbon = b) → Box.allSettled bs = true →
    Box.chooseEach room ribbon bs = bs
  | [], _, _ => by simp [Box.chooseEach]
  | b :: rest, hP, hs => by
    simp only [Box.allSettled, Bool.and_eq_true] at hs
    simp [Box.chooseEach, hP b (by simp) hs.1, Box.chooseEach_same room ribbon rest (fun c hc => hP c (by simp [hc])) hs.2]

/-- Boxes that fit on a line are left on one. -/
theorem Box.broken_one (gap across : Pixels) : ∀ (rest line : List (Box M)) (used : Pixels), line ≠ [] →
    used = spaced gap (Box.widths line) → spaced gap (Box.widths (line.reverse ++ rest)) ≤ across →
    Box.broken gap across rest line used = [line.reverse ++ rest]
  | _, [], _, h, _, _ => by simp at h
  | [], x :: line, _, _, _, _ => by simp [Box.broken]
  | b :: rest, x :: line, used, _, hu, hw => by
    have hw' := hw
    simp only [Box.widths_append, Box.widths_reverse, spaced, run_append, run_reverse, Box.widths, run] at hw hu
    have fits : used + gap + b.natural.width ≤ across := by px_omega
    simp only [Box.broken, fits, ite_true]
    rw [Box.broken_one gap across rest (b :: x :: line) _ (by simp)
      (by simp only [spaced, Box.widths, run]; px_omega) (by simpa using hw')]
    simp

theorem Box.lines_whole (gap lineGap across : Pixels) (bs : List (Box M)) (h : spaced gap (Box.widths bs) ≤ across) :
    Box.lines gap lineGap (Box.broken gap across bs [] 0) = .row .baseline gap bs := by
  cases bs with
  | nil => simp [Box.broken, Box.lines]
  | cons b rest =>
    simp only [Box.broken]
    rw [Box.broken_one gap across rest [b] _ (by simp) (by simp only [spaced, Box.widths, run]; px_omega) (by simpa using h)]
    simp [Box.lines]

/-- No line a flow is broken into is wider than the room, where no box
is. -/
theorem Box.broken_within (gap across room : Pixels) (ha : across ≤ room) :
    ∀ (bs line : List (Box M)) (used : Pixels), (∀ b ∈ bs, b.natural.width ≤ room) →
    (line ≠ [] → used = spaced gap (Box.widths line) ∧ used ≤ room) →
    ∀ l ∈ Box.broken gap across bs line used, spaced gap (Box.widths l) ≤ room
  | [], [], _, _, _ => by simp [Box.broken]
  | [], x :: line, used, _, hl => by
    simp only [Box.broken, List.mem_singleton]
    rintro l rfl
    have := hl (by simp)
    simp only [spaced, Box.widths_reverse, run_reverse] at this ⊢; px_omega
  | b :: rest, [], _, hb, _ => by
    simp only [Box.broken]
    exact Box.broken_within gap across room ha rest [b] _ (fun c hc => hb c (by simp [hc])) (fun _ => by
      have := hb b (by simp); simp only [spaced, Box.widths, run]; constructor <;> px_omega)
  | b :: rest, x :: line, used, hb, hl => by
    have hu := hl (by simp)
    simp only [spaced, Box.widths, run] at hu
    simp only [Box.broken]
    split
    · exact Box.broken_within gap across room ha rest (b :: x :: line) _ (fun c hc => hb c (by simp [hc])) (fun _ => by
        simp only [spaced, Box.widths, run]; constructor <;> px_omega)
    · intro l hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · simp only [spaced, Box.widths_reverse, run_reverse, Box.widths, run]; px_omega
      · exact Box.broken_within gap across room ha rest [b] _ (fun c hc => hb c (by simp [hc])) (fun _ => by
          have := hb b (by simp); simp only [spaced, Box.widths, run]; constructor <;> px_omega) l hmem

theorem Box.lines_width (gap lineGap room : Pixels) : ∀ ls : List (List (Box M)),
    (∀ l ∈ ls, spaced gap (Box.widths l) ≤ room) → (Box.lines gap lineGap ls).natural.width ≤ room
  | [], _ => by simp [Box.lines, Box.row_width, spaced, Box.widths, run]; px_omega
  | [line], h => by simpa [Box.lines, Box.row_width] using h line (by simp)
  | line :: l :: more, h => by
    simp only [Box.lines, Box.column_width]
    apply widest_le
    intro e he
    obtain ⟨b, hb, rfl⟩ := Box.natural_mem _ e he
    simp only [List.nil_append, List.mem_cons, List.mem_map] at hb
    rcases hb with rfl | ⟨l', hl', rfl⟩
    · rw [Box.row_width]; exact h line (by simp)
    · rw [Box.row_width]; exact h l' (by rcases hl' with rfl | hl' <;> simp [*])

/-- What fits is left as it asks to be: where a box asks for no more
than the room and the ribbon, every `either` in it takes its first form
and every `flow` stays on one line. -/
theorem Box.choose_first (b : Box M) : ∀ room ribbon : Pixels,
    b.natural.width ≤ min room ribbon → b.choose room ribbon = b.first := by
  induction b using Box.induct with
  | leaf asks draw => intros; simp [Box.choose, Box.first]
  | row align gap kids ih =>
    intro room ribbon h
    rw [Box.row_width] at h
    have hE := Box.run_leasts_le gap kids (fun b _ => b.least_le_natural)
    simp only [Box.choose, Box.first]
    rw [Box.chooseAlong_first gap ribbon kids _ ih (fun b _ => b.least_le_natural)
      (fun b hb => by have := mem_le_spaced gap _ _ (Box.mem_widths kids b hb); px_omega)
      (by
        cases kids with
        | nil => simp [Box.widths, Box.leasts, run]; px_omega
        | cons k rest =>
          have := gap_le_run gap (Box.leasts (k :: rest)) (by simp [Box.leasts])
          simp only [spaced] at h ⊢; px_omega)]
  | rowTop gap before on after ihb iho iha =>
    intro room ribbon h
    rw [Box.rowTop_width] at h
    obtain ⟨xs, y, zs, hc, hall, hlen⟩ := Box.choose_rowTop room ribbon gap before on after
    have hmem : ∀ b ∈ before ++ on :: after, ∀ room ribbon, b.natural.width ≤ min room ribbon →
        b.choose room ribbon = b.first := by
      intro b hb; simp only [List.mem_append, List.mem_cons] at hb
      rcases hb with hb | rfl | hb
      · exact ihb b hb
      · exact iho
      · exact iha b hb
    have hE := Box.run_leasts_le gap (before ++ on :: after) (fun b _ => b.least_le_natural)
    have hg := gap_le_run gap (Box.leasts (before ++ on :: after)) (by simp [Box.leasts_append, Box.leasts])
    rw [Box.chooseAlong_first gap ribbon _ _ hmem (fun b _ => b.least_le_natural)
      (fun b hb => by have := mem_le_spaced gap _ _ (Box.mem_widths _ b hb); px_omega)
      (by simp only [spaced] at h ⊢; px_omega), Box.firsts_append] at hall
    have := List.append_inj hall (by simp [hlen, Box.firsts_length])
    simp only [Box.firsts, List.cons.injEq] at this
    rw [hc, this.1, this.2.1, this.2.2]; simp [Box.first]
  | column gap above on below iha iho ihb =>
    intro room ribbon h
    rw [Box.column_width] at h
    have hw : ∀ b ∈ above ++ on :: below, b.natural.width ≤ min room ribbon := fun b hb => by
      have := le_widest _ _ (Box.mem_naturals _ b hb); px_omega
    simp only [Box.choose, Box.first]
    rw [Box.chooseEach_first room ribbon above iha (fun b hb => hw b (by simp [hb])), iho _ _ (hw on (by simp)),
      Box.chooseEach_first room ribbon below ihb (fun b hb => hw b (by simp [hb]))]
  | layers kids ih =>
    intro room ribbon h
    simp only [Box.natural, Extent.over] at h
    simp only [Box.choose, Box.first]
    rw [Box.chooseEach_first room ribbon kids ih (fun b hb => by
      have := le_widest _ _ (Box.mem_naturals _ b hb); px_omega)]
  | pad left top right bottom kid ih =>
    intro room ribbon h
    simp only [Box.natural, Extent.padded] at h
    simp only [Box.choose, Box.first]
    rw [ih _ _ (by px_omega)]
  | center kid ih =>
    intro room ribbon h
    simp only [Box.natural] at h
    simp only [Box.choose, Box.first]
    rw [ih _ _ h]
  | flow gap lineGap kids ih =>
    intro room ribbon h
    rw [Box.flow_width] at h
    simp only [Box.choose, Box.first]
    rw [Box.chooseEach_first room ribbon kids ih (fun b hb => by
      have := mem_le_spaced gap _ _ (Box.mem_widths kids b hb); px_omega)]
    exact Box.lines_whole gap lineGap _ _ (by
      rw [← Box.widths_eq, Box.firsts_naturals, Box.widths_eq]; exact h)
  | either preferred last ihp ihl =>
    intro room ribbon h
    cases preferred with
    | nil =>
      simp only [Box.natural] at h
      simp [Box.choose, Box.fitting, Box.first, ihl _ _ h]
    | cons first rest =>
      simp only [Box.natural] at h
      simp [Box.choose, Box.fitting, Box.first, h]
  | marked mark kid whole ih =>
    intro room ribbon h
    simp only [Box.natural] at h
    simp [Box.choose, Box.first, ih _ _ h]
  | slot i asks least margin =>
    intro room ribbon h
    simp only [Box.natural] at h
    simp [Box.choose, Box.first, h]

theorem Box.fitting_found (width : Pixels) (forms : List (Box M)) (form : Box M) (hf : form ∈ forms)
    (hw : form.natural.width ≤ width) : Box.fitting width forms ≠ none := by
  intro h; have := Box.fitting_none width forms h form hf; px_omega

/-- What can fit does: where the least a box can come to is within the
room and the ribbon, the box chosen is within the room. -/
theorem Box.choose_fits (b : Box M) : ∀ room ribbon : Pixels,
    b.least ≤ min room ribbon → (b.choose room ribbon).natural.width ≤ room := by
  induction b using Box.induct with
  | leaf asks draw => intro room ribbon h; simp only [Box.least] at h; simp only [Box.choose, Box.natural]; px_omega
  | row align gap kids ih =>
    intro room ribbon h
    simp only [Box.least] at h
    simp only [Box.choose]; rw [Box.row_width]
    have hf := Box.chooseAlong_fits gap ribbon kids (room - spaced gap (Box.leasts kids)) ih (fun b hb => by
      have := mem_le_spaced gap _ _ (Box.mem_leasts kids b hb); px_omega)
    cases kids with
    | nil => simp [Box.chooseAlong, Box.widths, spaced, run]; px_omega
    | cons k rest =>
      have := gap_le_run gap (Box.leasts (k :: rest)) (by simp [Box.leasts])
      simp only [spaced] at h hf ⊢; px_omega
  | rowTop gap before on after ihb iho iha =>
    intro room ribbon h
    rw [Box.rowTop_least] at h
    obtain ⟨xs, y, zs, hc, hall, _⟩ := Box.choose_rowTop room ribbon gap before on after
    have hmem : ∀ b ∈ before ++ on :: after, ∀ room ribbon, b.least ≤ min room ribbon →
        (b.choose room ribbon).natural.width ≤ room := by
      intro b hb; simp only [List.mem_append, List.mem_cons] at hb
      rcases hb with hb | rfl | hb
      · exact ihb b hb
      · exact iho
      · exact iha b hb
    have hf := Box.chooseAlong_fits gap ribbon (before ++ on :: after)
      (room - spaced gap (Box.leasts (before ++ on :: after))) hmem (fun b hb => by
        have := mem_le_spaced gap _ _ (Box.mem_leasts _ b hb); px_omega)
    have hg := gap_le_run gap (Box.leasts (before ++ on :: after)) (by simp [Box.leasts_append, Box.leasts])
    rw [hc, Box.rowTop_width, hall]
    simp only [spaced] at h hf ⊢; px_omega
  | column gap above on below iha iho ihb =>
    intro room ribbon h
    simp only [Box.least] at h
    simp only [Box.choose]; rw [Box.column_width]
    apply widest_le
    intro e he
    obtain ⟨c, hc, rfl⟩ := Box.natural_mem _ e he
    simp only [List.mem_append, List.mem_cons] at hc
    rcases hc with hc | rfl | hc
    · exact Box.chooseEach_fits room ribbon above iha (fun b hb => by
        have := Box.le_leastOf above b hb; px_omega) c hc
    · exact iho _ _ (by px_omega)
    · exact Box.chooseEach_fits room ribbon below ihb (fun b hb => by
        have := Box.le_leastOf below b hb; px_omega) c hc
  | layers kids ih =>
    intro room ribbon h
    simp only [Box.least] at h
    simp only [Box.choose, Box.natural, Extent.over]
    apply widest_le
    intro e he
    obtain ⟨c, hc, rfl⟩ := Box.natural_mem _ e he
    exact Box.chooseEach_fits room ribbon kids ih (fun b hb => by
      have := Box.le_leastOf kids b hb; px_omega) c hc
  | pad left top right bottom kid ih =>
    intro room ribbon h
    simp only [Box.least] at h
    have := ih (room - left - right) ribbon (by px_omega)
    simp only [Box.choose, Box.natural, Extent.padded]; px_omega
  | center kid ih =>
    intro room ribbon h
    simp only [Box.least] at h
    simp only [Box.choose, Box.natural]
    exact ih room ribbon h
  | flow gap lineGap kids ih =>
    intro room ribbon h
    simp only [Box.least] at h
    simp only [Box.choose]
    exact Box.lines_width gap lineGap room _ (Box.broken_within gap _ room (by px_omega) _ [] 0
      (Box.chooseEach_fits room ribbon kids ih (fun b hb => by
        have := Box.le_leastOf kids b hb; px_omega)) (by simp))
  | either preferred last ihp ihl =>
    intro room ribbon h
    simp only [Box.least] at h
    simp only [Box.choose]
    split
    · rename_i form hform
      have := (Box.fitting_some _ _ _ hform).2
      rw [Box.first_natural]; px_omega
    · rename_i hnone
      have hlast : last.least ≤ min room ribbon := by
        rcases Box.narrowest_cases _ _ preferred h with ⟨f, hf, hw⟩ | hw
        · exact absurd hnone (Box.fitting_found _ _ f hf hw)
        · exact hw
      have hmade := ihl room ribbon hlast
      split
      · rename_i form hform
        have := (Box.fitting_some _ _ _ hform).2
        rw [Box.first_natural]; px_omega
      · exact hmade
  | marked mark kid whole ih =>
    intro room ribbon h
    simp only [Box.least] at h
    simpa [Box.choose, Box.natural] using ih room ribbon h
  | slot i asks least margin =>
    intro room ribbon h
    simp only [Box.least] at h
    simp only [Box.choose]
    split <;> simp only [Box.natural] <;> px_omega

/-- Choosing again changes nothing: a box with nothing left to choose is
itself, whatever the room. -/
theorem Box.choose_same (b : Box M) : b.settled = true → ∀ room ribbon : Pixels, b.choose room ribbon = b := by
  induction b using Box.induct with
  | leaf asks draw => intros; simp [Box.choose]
  | row align gap kids ih =>
    intro h room ribbon
    simp only [Box.settled] at h
    simp [Box.choose, Box.chooseAlong_same ribbon kids _ ih h]
  | rowTop gap before on after ihb iho iha =>
    intro h room ribbon
    simp only [Box.settled, Bool.and_eq_true] at h
    simp [Box.choose, Box.chooseAlong_same ribbon before _ ihb h.1.1, iho h.1.2,
      Box.chooseAlong_same ribbon after _ iha h.2]
  | column gap above on below iha iho ihb =>
    intro h room ribbon
    simp only [Box.settled, Bool.and_eq_true] at h
    simp [Box.choose, Box.chooseEach_same room ribbon above iha h.1.1, iho h.1.2,
      Box.chooseEach_same room ribbon below ihb h.2]
  | layers kids ih =>
    intro h room ribbon
    simp only [Box.settled] at h
    simp [Box.choose, Box.chooseEach_same room ribbon kids ih h]
  | pad left top right bottom kid ih =>
    intro h room ribbon
    simp only [Box.settled] at h
    simp [Box.choose, ih h]
  | center kid ih =>
    intro h room ribbon
    simp only [Box.settled] at h
    simp [Box.choose, ih h]
  | flow gap lineGap kids ih => intro h; simp [Box.settled] at h
  | either preferred last ihp ihl => intro h; simp [Box.settled] at h
  | marked mark kid whole ih =>
    intro h room ribbon
    simp only [Box.settled] at h
    simp [Box.choose, ih h]
  | slot i asks least margin =>
    intro h room ribbon
    simp only [Box.settled, decide_eq_true_eq] at h
    obtain ⟨hl, hm⟩ := h
    subst hl; subst hm
    cases asks
    simp only [Box.choose]
    split
    · rfl
    · congr 2 <;> px_omega

/-- Boxes with every choice made: rows, columns and layers of leaves. -/
def Chosen (M : Type) := { b : Box M // b.settled = true }

instance : Inhabited (Chosen M) := ⟨⟨.leaf default default, by simp [Box.settled]⟩⟩

/-- A box with its choices made for the room there is and the ribbon. -/
def Box.chosen (room ribbon : Pixels) (b : Box M) : Chosen M := ⟨b.choose room ribbon, b.choose_settled room ribbon⟩

/-- A chosen box's size. -/
def Chosen.extent (c : Chosen M) : Extent := c.val.natural

/-- A chosen box placed in the room it asked for. -/
def Chosen.place (c : Chosen M) : Placed M := c.val.place c.val.natural

/-! ## Laws: no leaf draws for less room than it asked -/

mutual
/-- A box whose leaves draw nothing for room less than they asked. -/
def Box.guarded : Box M → Box M
  | .leaf asks draw => .leaf asks fun given => if asks ≤ given then draw given else []
  | .row align gap kids => .row align gap (Box.guardedAll kids)
  | .rowTop gap before on after => .rowTop gap (Box.guardedAll before) on.guarded (Box.guardedAll after)
  | .column gap above on below => .column gap (Box.guardedAll above) on.guarded (Box.guardedAll below)
  | .layers kids => .layers (Box.guardedAll kids)
  | .pad left top right bottom kid => .pad left top right bottom kid.guarded
  | .center kid => .center kid.guarded
  | .flow gap lineGap kids => .flow gap lineGap (Box.guardedAll kids)
  | .either preferred last => .either (Box.guardedAll preferred) last.guarded
  | .marked mark kid given => .marked mark kid.guarded given
  | .slot i asks least margin => .slot i asks least margin

def Box.guardedAll : List (Box M) → List (Box M)
  | [] => []
  | b :: rest => b.guarded :: Box.guardedAll rest
end

theorem Box.guardedAll_naturals : ∀ bs : List (Box M), (∀ b ∈ bs, b.guarded.natural = b.natural) →
    Box.naturals (Box.guardedAll bs) = Box.naturals bs
  | [], _ => rfl
  | b :: rest, h => by
    simp [Box.guardedAll, Box.naturals, h b (by simp), Box.guardedAll_naturals rest (fun c hc => h c (by simp [hc]))]

/-- It asks for the same room. -/
theorem Box.guarded_natural (b : Box M) : b.guarded.natural = b.natural := by
  induction b using Box.induct with
  | leaf asks draw => simp [Box.guarded, Box.natural]
  | row align gap kids ih => simp [Box.guarded, Box.natural, Box.guardedAll_naturals kids ih]
  | rowTop gap before on after ihb iho iha =>
    simp [Box.guarded, Box.natural, Box.guardedAll_naturals before ihb, iho, Box.guardedAll_naturals after iha]
  | column gap above on below iha iho ihb =>
    simp [Box.guarded, Box.natural, Box.guardedAll_naturals above iha, iho, Box.guardedAll_naturals below ihb]
  | layers kids ih => simp [Box.guarded, Box.natural, Box.guardedAll_naturals kids ih]
  | pad left top right bottom kid ih => simp [Box.guarded, Box.natural, ih]
  | center kid ih => simp [Box.guarded, Box.natural, ih]
  | flow gap lineGap kids ih => simp [Box.guarded, Box.natural, Box.guardedAll_naturals kids ih]
  | either preferred last ihp ihl =>
    cases preferred with
    | nil => simp [Box.guarded, Box.guardedAll, Box.natural, ihl]
    | cons first rest => simp [Box.guarded, Box.guardedAll, Box.natural, ihp first (by simp)]
  | marked mark kid whole ih => simp [Box.guarded, Box.natural, ih]
  | slot i asks least margin => simp [Box.guarded]

theorem le_highest : ∀ (es : List Extent) (e : Extent), e ∈ es → e.ascent ≤ highest es
  | [], _, h => by simp at h
  | x :: es, e, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp [highest]; px_omega
    · have := le_highest es e h; simp [highest]; px_omega

theorem le_lowest : ∀ (es : List Extent) (e : Extent), e ∈ es → e.descent ≤ lowest es
  | [], _, h => by simp at h
  | x :: es, e, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp [lowest]; px_omega
    · have := le_lowest es e h; simp [lowest]; px_omega

theorem le_tallest : ∀ (es : List Extent) (e : Extent), e ∈ es → e.height ≤ (tallest es).height
  | [], _, h => by simp at h
  | x :: es, e, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp only [tallest]; split <;> px_omega
    · have := le_tallest es e h; simp only [tallest]; split <;> px_omega

theorem Box.placeEach_guarded (places : Places) : ∀ (bs : List (Box M)) (along : Pixels),
    (∀ b ∈ bs, ∀ given, b.natural ≤ given → b.guarded.place given = b.place given) →
    (∀ b ∈ bs, b.natural ≤ places.give b.natural) →
    Box.placeEach places along (Box.guardedAll bs) = Box.placeEach places along bs
  | [], _, _, _ => rfl
  | b :: rest, along, hP, hg => by
    simp [Box.guardedAll, Box.placeEach, Box.guarded_natural, hP b (by simp) _ (hg b (by simp)),
      Box.placeEach_guarded places rest _ (fun c hc => hP c (by simp [hc])) (fun c hc => hg c (by simp [hc]))]

/-- No leaf draws for less room than it asked. Said as: have every leaf
draw nothing where it's given less than it asked, and what's placed is
the same. It holds of a box in room no less than it asks, which is what
`Chosen.place` gives the root. -/
theorem Box.place_guarded (b : Box M) : ∀ given : Extent, b.natural ≤ given → b.guarded.place given = b.place given := by
  induction b using Box.induct with
  | leaf asks draw =>
    intro given h
    simp only [Box.natural] at h
    simp [Box.guarded, Box.place, h]
  | row align gap kids ih =>
    intro given _
    have hn := Box.guardedAll_naturals kids (fun b _ => b.guarded_natural)
    cases align with
    | baseline =>
      simp only [Box.guarded, Box.place, hn]
      rw [Box.placeEach_guarded _ kids _ ih (fun b hb => by
        have h1 := le_highest _ _ (Box.mem_naturals kids b hb)
        have h2 := le_lowest _ _ (Box.mem_naturals kids b hb)
        simp only [Places.row, Extent.beside]; px_omega)]
    | center =>
      simp only [Box.guarded, Box.place, hn]
      rw [Box.placeEach_guarded _ kids _ ih (fun b _ => by simp only [Places.centred]; px_omega)]
  | rowTop gap before on after ihb iho iha =>
    intro given _
    have hb := Box.guardedAll_naturals before (fun b _ => b.guarded_natural)
    have ha := Box.guardedAll_naturals after (fun b _ => b.guarded_natural)
    have room : ∀ b ∈ before ++ on :: after, b.natural ≤
        (Places.tops gap (Extent.besideTops gap (Box.naturals before) on.natural (Box.naturals after))).give b.natural := by
      intro b hmem
      have h1 := le_tallest _ _ (Box.mem_naturals _ b hmem)
      have h2 := le_tallest _ _ (Box.mem_naturals (before ++ on :: after) on (by simp))
      simp only [Box.naturals_append, Box.naturals] at h1 h2
      simp only [Places.tops, Extent.besideTops]; px_omega
    simp only [Box.guarded, Box.place, hb, ha, Box.guarded_natural]
    rw [Box.placeEach_guarded _ before _ ihb (fun b h => room b (by simp [h])), iho _ (room on (by simp)),
      Box.placeEach_guarded _ after _ iha (fun b h => room b (by simp [h]))]
  | column gap above on below iha iho ihb =>
    intro given _
    have ha := Box.guardedAll_naturals above (fun b _ => b.guarded_natural)
    have hb := Box.guardedAll_naturals below (fun b _ => b.guarded_natural)
    have room : ∀ b ∈ above ++ on :: below, b.natural ≤
        (Places.column gap (Extent.under gap (Box.naturals above) on.natural (Box.naturals below))).give b.natural := by
      intro b hmem
      have h1 := le_widest _ _ (Box.mem_naturals _ b hmem)
      simp only [Box.naturals_append, Box.naturals] at h1
      simp only [Places.column, Extent.under]; px_omega
    simp only [Box.guarded, Box.place, ha, hb, Box.guarded_natural]
    rw [Box.placeEach_guarded _ above _ iha (fun b h => room b (by simp [h])), iho _ (room on (by simp)),
      Box.placeEach_guarded _ below _ ihb (fun b h => room b (by simp [h]))]
  | layers kids ih =>
    intro given _
    have hn := Box.guardedAll_naturals kids (fun b _ => b.guarded_natural)
    simp only [Box.guarded, Box.place, hn]
    rw [Box.placeEach_guarded _ kids _ ih (fun b hb => by
      have h1 := le_widest _ _ (Box.mem_naturals kids b hb)
      have h2 := le_highest _ _ (Box.mem_naturals kids b hb)
      have h3 := le_lowest _ _ (Box.mem_naturals kids b hb)
      simp only [Places.over, Extent.over]; px_omega)]
  | pad left top right bottom kid ih =>
    intro given h
    simp only [Box.natural, Extent.padded] at h
    simp only [Box.guarded, Box.place]
    rw [ih _ (by px_omega)]
  | center kid ih =>
    intro given h
    simp only [Box.natural] at h
    simp only [Box.guarded, Box.place, Box.guarded_natural]
    rw [ih _ (by px_omega)]
  | flow gap lineGap kids ih =>
    intro given _
    have hn := Box.guardedAll_naturals kids (fun b _ => b.guarded_natural)
    simp only [Box.guarded, Box.place, hn]
    rw [Box.placeEach_guarded _ kids _ ih (fun b hb => by
      have h1 := le_highest _ _ (Box.mem_naturals kids b hb)
      have h2 := le_lowest _ _ (Box.mem_naturals kids b hb)
      simp only [Places.row, Extent.beside]; px_omega)]
  | either preferred last ihp ihl =>
    intro given h
    cases preferred with
    | nil => simp only [Box.natural] at h; simp [Box.guarded, Box.guardedAll, Box.place, ihl _ h]
    | cons first rest =>
      simp only [Box.natural] at h; simp [Box.guarded, Box.guardedAll, Box.place, ihp first (by simp) _ h]
  | marked mark kid whole ih =>
    intro given h
    simp only [Box.natural] at h
    simp [Box.guarded, Box.place, Box.guarded_natural, ih _ h]
  | slot i asks least margin => intro given _; simp [Box.guarded]

/-- Of a chosen box placed: no leaf draws for less room than it asked. -/
theorem Chosen.place_guarded (c : Chosen M) : c.val.guarded.place c.extent = c.place :=
  c.val.place_guarded _ (by simp only [Chosen.extent]; px_omega)

/-! ## Room independence: placing and ribbon margins -/

/-- Whether placing a box ignores the room it is given: groups give their
kids room from their own sizes, whatever they were given. -/
def Box.ignoresGiven : Box M → Bool
  | .row _ _ _ => true
  | .rowTop _ _ _ _ => true
  | .column _ _ _ _ => true
  | .layers _ => true
  | .flow _ _ _ => true
  | .marked _ inner false => inner.ignoresGiven
  | .either [] last => last.ignoresGiven
  | .either (first :: _) _ => first.ignoresGiven
  | _ => false

/-- The greater of two optional pixel margins, where `none` means choosing
does not depend on `room` at all. -/
def optMax : Option Pixels → Option Pixels → Option Pixels
  | none, y => y
  | x, none => x
  | some a, some b => some (max a b)

/-- A margin shifted up by `d`, staying `none` if none was needed. -/
def optAdd (d : Pixels) : Option Pixels → Option Pixels
  | none => none
  | some m => some (m + d)

/-- Sum of least widths across boxes in a row. -/
def Box.sumLeasts : List (Box M) → Pixels
  | [] => 0
  | b :: rest => b.least + Box.sumLeasts rest

/-- Sum of natural widths across boxes in a row. -/
def Box.sumWidths : List (Box M) → Pixels
  | [] => 0
  | b :: rest => b.natural.width + Box.sumWidths rest

/-- Total gap width between adjacent boxes in a list. -/
def Box.gaps (gap : Pixels) : List (Box M) → Pixels
  | [] => 0
  | [_] => 0
  | _ :: rest => gap + Box.gaps gap rest

mutual
/-- How much wider than `ribbon` a box may need `room` to be before
choosing no longer depends on `room`: `none` means choosing does not
depend on `room` at all; `some m` means any `room ≥ ribbon + m` chooses
the same as `ribbon + m`. -/
def Box.margin : Box M → Option Pixels
  | .leaf _ _ => none
  | .row _ gap kids => optAdd (Box.gaps gap kids) (Box.marginAlong kids)
  | .rowTop gap before on after =>
    let rest := optMax (optAdd (Box.sumLeasts after) on.margin) (optAdd on.natural.width (Box.marginAlong after))
    optAdd (Box.gaps gap (before ++ on :: after))
      (optMax (optAdd (on.least + Box.sumLeasts after) (Box.marginAlong before)) (optAdd (Box.sumWidths before) rest))
  | .column _ above on below => optMax (Box.marginOf above) (optMax on.margin (Box.marginOf below))
  | .layers kids => Box.marginOf kids
  | .pad left _ right _ inner => optAdd (left + right) inner.margin
  | .center inner => inner.margin
  | .flow _ _ kids => optMax (some 0) (Box.marginOf kids)
  | .either _ last => optMax (some 0) last.margin
  | .marked _ inner _ => inner.margin
  | .slot _ asks least m => if least = asks.width then m else optMax (some 0) m

/-- The greatest margin of some boxes. -/
def Box.marginOf : List (Box M) → Option Pixels
  | [] => none
  | b :: rest => optMax b.margin (Box.marginOf rest)

/-- Available width margin above `ribbon` for `Box.chooseAlong` (measured
on `spare + Box.sumLeasts bs`, so a kid's own `least` cancels out). -/
def Box.marginAlong : List (Box M) → Option Pixels
  | [] => none
  | b :: rest =>
    optMax (optAdd (Box.sumLeasts rest) b.margin) (optAdd b.natural.width (Box.marginAlong rest))
end

theorem Box.sumLeasts_append : ∀ (xs ys : List (Box M)),
    Box.sumLeasts (xs ++ ys) = Box.sumLeasts xs + Box.sumLeasts ys
  | [], ys => by simp [Box.sumLeasts]; px_omega
  | x :: xs, ys => by simp [Box.sumLeasts, Box.sumLeasts_append xs ys]; px_omega

theorem Box.spaced_leasts (gap : Pixels) : ∀ bs : List (Box M),
    spaced gap (Box.leasts bs) = Box.sumLeasts bs + Box.gaps gap bs
  | [] => by simp [spaced, run, Box.leasts, Box.sumLeasts, Box.gaps]; px_omega
  | [b] => by simp [spaced, run, Box.leasts, Box.sumLeasts, Box.gaps]; px_omega
  | b :: c :: rest => by
    have hr := Box.spaced_leasts gap (c :: rest)
    simp only [spaced, Box.leasts, run, Box.sumLeasts, Box.gaps] at hr ⊢
    px_omega

theorem optMax_none_iff (a b : Option Pixels) : optMax a b = none ↔ a = none ∧ b = none := by
  cases a <;> cases b <;> simp [optMax]

theorem optAdd_none_iff (d : Pixels) (a : Option Pixels) : optAdd d a = none ↔ a = none := by
  cases a <;> simp [optAdd]

theorem optAdd_zero (a : Option Pixels) : optAdd 0 a = a := by
  cases a with
  | none => rfl
  | some m => simp only [optAdd]; congr 1

theorem optAdd_add (d1 d2 : Pixels) (a : Option Pixels) : optAdd d1 (optAdd d2 a) = optAdd (d1 + d2) a := by
  cases a with
  | none => rfl
  | some m => simp only [optAdd]; congr 1; px_omega

theorem optAdd_comm (d1 d2 : Pixels) (a : Option Pixels) : optAdd d1 (optAdd d2 a) = optAdd d2 (optAdd d1 a) := by
  cases a with
  | none => rfl
  | some m => simp only [optAdd]; congr 1; px_omega

theorem optAdd_optMax (d : Pixels) (a b : Option Pixels) :
    optAdd d (optMax a b) = optMax (optAdd d a) (optAdd d b) := by
  cases a <;> cases b <;> simp [optAdd, optMax]
  px_omega

theorem optMax_assoc (a b c : Option Pixels) : optMax (optMax a b) c = optMax a (optMax b c) := by
  cases a <;> cases b <;> cases c <;> simp [optMax]
  px_omega

theorem Box.marginAlong_append : ∀ (xs ys : List (Box M)),
    Box.marginAlong (xs ++ ys) = optMax (optAdd (Box.sumLeasts ys) (Box.marginAlong xs)) (optAdd (Box.sumWidths xs) (Box.marginAlong ys))
  | [], ys => by simp only [List.nil_append, Box.marginAlong, Box.sumWidths, optAdd_zero]; rfl
  | x :: xs, ys => by
    simp only [List.cons_append, Box.marginAlong, Box.sumWidths, Box.sumLeasts_append,
      Box.marginAlong_append xs ys, optAdd_optMax, optAdd_add, optMax_assoc]
    congr 1
    · rw [show Box.sumLeasts xs + Box.sumLeasts ys = Box.sumLeasts ys + Box.sumLeasts xs by px_omega]
    · congr 1
      rw [show x.natural.width + Box.sumLeasts ys = Box.sumLeasts ys + x.natural.width by px_omega]

/-- `a` is bounded by `b` when both are optional margins (`none` ≤ everything). -/
def optLe : Option Pixels → Option Pixels → Prop
  | none, _ => True
  | some _, none => False
  | some a, some b => a ≤ b

theorem optLe_left (a b : Option Pixels) : optLe a (optMax a b) := by
  cases a <;> cases b <;> simp [optMax, optLe] <;> px_omega

theorem optLe_right (a b : Option Pixels) : optLe b (optMax a b) := by
  cases a <;> cases b <;> simp [optMax, optLe] <;> px_omega

theorem optLe_trans {a b c : Option Pixels} (h1 : optLe a b) (h2 : optLe b c) : optLe a c := by
  cases a <;> cases b <;> cases c <;> simp [optLe] at h1 h2 ⊢ <;> px_omega

/-- Whether `room` and `room'` are both past a margin above `ribbon`. -/
def Past (ribbon room room' : Pixels) : Option Pixels → Prop
  | none => True
  | some m => ribbon + m ≤ room ∧ ribbon + m ≤ room'

theorem Past.mono {ribbon room room' : Pixels} {a b : Option Pixels} (hle : optLe a b) (h : Past ribbon room room' b) :
    Past ribbon room room' a := by
  cases a <;> cases b <;> simp [optLe, Past] at hle h ⊢
  exact ⟨by px_omega, by px_omega⟩

theorem Box.marginOf_mem : ∀ (bs : List (Box M)) (b : Box M), b ∈ bs → optLe b.margin (Box.marginOf bs)
  | [], _, h => by simp at h
  | x :: rest, b, h => by
    simp only [Box.marginOf]
    rcases List.mem_cons.mp h with rfl | h
    · exact optLe_left _ _
    · exact optLe_trans (Box.marginOf_mem rest b h) (optLe_right _ _)

theorem Box.marginAlong_none_iff : ∀ bs : List (Box M), Box.marginAlong bs = none ↔ ∀ b ∈ bs, b.margin = none
  | [] => by simp [Box.marginAlong]
  | b :: rest => by
    simp only [Box.marginAlong, optMax_none_iff, optAdd_none_iff,
      Box.marginAlong_none_iff rest, List.mem_cons, forall_eq_or_imp]

theorem Box.marginOf_none_iff : ∀ bs : List (Box M), Box.marginOf bs = none ↔ ∀ b ∈ bs, b.margin = none
  | [] => by simp [Box.marginOf]
  | b :: rest => by
    simp only [Box.marginOf, optMax_none_iff, Box.marginOf_none_iff rest, List.mem_cons, forall_eq_or_imp]

theorem Box.margin_none_settled (b : Box M) : b.margin = none → b.settled = true := by
  induction b using Box.induct with
  | leaf asks draw => intro _; simp [Box.settled]
  | row align gap kids ih =>
    intro h
    simp only [Box.margin, optAdd_none_iff, Box.marginAlong_none_iff] at h
    exact (Box.allSettled_iff kids).mpr fun k hk => ih k hk (h k hk)
  | rowTop gap before on after ihb iho iha =>
    intro h
    simp only [Box.margin, optAdd_none_iff, optMax_none_iff,
      Box.marginAlong_none_iff] at h
    simp only [Box.settled, Bool.and_eq_true]
    exact ⟨⟨(Box.allSettled_iff before).mpr fun k hk => ihb k hk (h.1 k hk), iho h.2.1⟩,
      (Box.allSettled_iff after).mpr fun k hk => iha k hk (h.2.2 k hk)⟩
  | column gap above on below iha iho ihb =>
    intro h
    simp only [Box.margin, optMax_none_iff, Box.marginOf_none_iff] at h
    simp only [Box.settled, Bool.and_eq_true]
    exact ⟨⟨(Box.allSettled_iff above).mpr fun k hk => iha k hk (h.1 k hk), iho h.2.1⟩,
      (Box.allSettled_iff below).mpr fun k hk => ihb k hk (h.2.2 k hk)⟩
  | layers kids ih =>
    intro h
    simp only [Box.margin, Box.marginOf_none_iff] at h
    exact (Box.allSettled_iff kids).mpr fun k hk => ih k hk (h k hk)
  | pad left top right bottom kid ih =>
    intro h; simp only [Box.margin, optAdd_none_iff] at h; exact ih h
  | center kid ih => intro h; exact ih h
  | flow gap lineGap kids ih =>
    intro h; simp only [Box.margin, optMax_none_iff] at h; cases h.1
  | either preferred last ihp ihl =>
    intro h; simp only [Box.margin, optMax_none_iff] at h; cases h.1
  | marked mark kid whole ih => intro h; exact ih h
  | slot i asks least m =>
    intro h
    simp only [Box.margin] at h
    split at h
    · next eq => simp [Box.settled, eq, h]
    · simp only [optMax_none_iff] at h; cases h.1

theorem Box.settled_least (b : Box M) : b.settled = true → b.least = b.natural.width := by
  induction b using Box.induct with
  | leaf asks draw => intro _; rfl
  | row align gap kids ih =>
    intro h
    have all := (Box.allSettled_iff kids).mp h
    rw [Box.row_width, Box.least]
    congr 1
    clear h
    induction kids with
    | nil => rfl
    | cons k ks ihk =>
      simp only [Box.leasts, Box.widths, ih k (by simp) (all k (by simp)),
        ihk (fun c hc => ih c (by simp [hc])) (fun c hc => all c (by simp [hc]))]
  | rowTop gap before on after ihb iho iha =>
    intro h
    simp only [Box.settled, Bool.and_eq_true] at h
    have hb := (Box.allSettled_iff before).mp h.1.1
    have ha := (Box.allSettled_iff after).mp h.2
    rw [Box.rowTop_width, Box.rowTop_least]
    congr 1
    have eqL : ∀ (bs : List (Box M)), (∀ k ∈ bs, k.least = k.natural.width) → Box.leasts bs = Box.widths bs := by
      intro bs hbs
      induction bs with
      | nil => rfl
      | cons k ks ihk => simp [Box.leasts, Box.widths, hbs k (by simp), ihk (fun c hc => hbs c (by simp [hc]))]
    exact eqL (before ++ on :: after) fun k hk => by
      simp only [List.mem_append, List.mem_cons] at hk
      rcases hk with hk | rfl | hk
      · exact ihb k hk (hb k hk)
      · exact iho h.1.2
      · exact iha k hk (ha k hk)
  | column gap above on below iha iho ihb =>
    intro h
    simp only [Box.settled, Bool.and_eq_true] at h
    have ha := (Box.allSettled_iff above).mp h.1.1
    have hb := (Box.allSettled_iff below).mp h.2
    rw [Box.column_width, Box.least]
    have eqW : ∀ (bs : List (Box M)), (∀ k ∈ bs, k.least = k.natural.width) → Box.leastOf bs = widest (Box.naturals bs) := by
      intro bs hbs
      induction bs with
      | nil => rfl
      | cons k ks ihk => simp [Box.leastOf, Box.naturals, widest, hbs k (by simp), ihk (fun c hc => hbs c (by simp [hc]))]
    have wa : widest (Box.naturals (above ++ on :: below)) =
        max (widest (Box.naturals above)) (max on.natural.width (widest (Box.naturals below))) := by
      clear ha hb h iha iho ihb
      induction above with
      | nil => simp [Box.naturals, widest]; px_omega
      | cons k ks ihk =>
        simp only [List.cons_append, Box.naturals, widest, ihk]
        px_omega
    rw [wa, eqW above (fun k hk => iha k hk (ha k hk)), iho h.1.2, eqW below (fun k hk => ihb k hk (hb k hk))]
  | layers kids ih =>
    intro h
    have all := (Box.allSettled_iff kids).mp h
    simp only [Box.least, Box.natural, Extent.over]
    clear h
    induction kids with
    | nil => rfl
    | cons k ks ihk =>
      simp [Box.leastOf, Box.naturals, widest, ih k (by simp) (all k (by simp)),
        ihk (fun c hc => ih c (by simp [hc])) (fun c hc => all c (by simp [hc]))]
  | pad left top right bottom kid ih =>
    intro h; simp only [Box.least, Box.natural, Extent.padded, ih h]
  | center kid ih => intro h; exact ih h
  | flow _ _ _ _ => intro h; simp [Box.settled] at h
  | either _ _ _ _ => intro h; simp [Box.settled] at h
  | marked mark kid whole ih => intro h; exact ih h
  | slot i asks least m =>
    intro h; simp only [Box.settled, decide_eq_true_eq] at h
    simp only [Box.least, Box.natural, h.1]; px_omega

theorem Box.choose_margin_none (b : Box M) (h : b.margin = none) (room room' ribbon ribbon' : Pixels) :
    b.choose room ribbon = b.choose room' ribbon' := by
  have s := b.margin_none_settled h
  rw [b.choose_same s room ribbon, b.choose_same s room' ribbon']

theorem run_le (gap : Pixels) : ∀ (a b : List Pixels), a.length = b.length →
    (∀ i : Nat, (a[i]?.getD 0) ≤ (b[i]?.getD 0)) → run gap a ≤ run gap b
  | [], [], _, _ => by px_omega
  | x :: xs, y :: ys, hlen, h => by
    have h0 : x ≤ y := by simpa using h 0
    have hrest := run_le gap xs ys (by simpa using hlen) (fun i => by simpa using h (i + 1))
    simp only [run]; px_omega

theorem spaced_le (gap : Pixels) (a b : List Pixels) (hlen : a.length = b.length)
    (h : ∀ i : Nat, (a[i]?.getD 0) ≤ (b[i]?.getD 0)) : spaced gap a ≤ spaced gap b := by
  have := run_le gap a b hlen h
  simp only [spaced]; px_omega

theorem Box.broken_width_le (gap across : Pixels) : ∀ (bs line : List (Box M)) (used : Pixels),
    ∀ l ∈ Box.broken gap across bs line used,
      spaced gap (Box.widths l) ≤ spaced gap (Box.widths line.reverse ++ Box.widths bs)
  | [], [], _, _, h => by simp [Box.broken] at h
  | [], x :: line, _, l, h => by
    simp only [Box.broken, List.mem_singleton] at h
    subst h
    simp [Box.widths]; px_omega
  | b :: rest, [], _, l, h => by
    simp only [Box.broken] at h
    have := Box.broken_width_le gap across rest [b] b.natural.width l h
    simpa [Box.widths] using this
  | b :: rest, x :: line, used, l, h => by
    simp only [Box.broken] at h
    split at h
    · have := Box.broken_width_le gap across rest (b :: x :: line) _ l h
      simp only [List.reverse_cons, Box.widths_append, Box.widths, List.append_assoc, List.cons_append,
        List.nil_append] at this ⊢
      exact this
    · rcases List.mem_cons.mp h with rfl | h
      · simp only [spaced, run_append]; px_omega
      · have := Box.broken_width_le gap across rest [b] b.natural.width l h
        simp only [List.reverse_singleton, Box.widths, List.cons_append, List.nil_append] at this
        simp only [spaced, run_append, Box.widths] at this ⊢
        px_omega

theorem Box.fitting_le_first (width : Pixels) (first : Box M) (rest : List (Box M)) (form : Box M)
    (h : Box.fitting width (first :: rest) = some form) : form.natural.width ≤ first.natural.width := by
  simp only [Box.fitting] at h
  split at h
  · cases h; px_omega
  · have := (Box.fitting_some width rest form h).2; px_omega

theorem Box.chooseEach_widths_le (room ribbon : Pixels) : ∀ (bs : List (Box M)),
    (∀ b ∈ bs, (b.choose room ribbon).natural.width ≤ b.natural.width) →
    (Box.widths (Box.chooseEach room ribbon bs)).length = (Box.widths bs).length ∧
    ∀ i : Nat, ((Box.widths (Box.chooseEach room ribbon bs))[i]?.getD 0) ≤ ((Box.widths bs)[i]?.getD 0)
  | [], _ => ⟨rfl, fun _ => by simp [Box.chooseEach, Box.widths]; px_omega⟩
  | b :: rest, h => by
    have hr := Box.chooseEach_widths_le room ribbon rest (fun c hc => h c (by simp [hc]))
    refine ⟨by simp [Box.chooseEach, Box.widths, hr.1], fun i => ?_⟩
    cases i with
    | zero => simpa [Box.chooseEach, Box.widths] using h b (by simp)
    | succ j => simpa [Box.chooseEach, Box.widths] using hr.2 j

theorem Box.chooseAlong_widths_le (ribbon : Pixels) : ∀ (bs : List (Box M)) (spare : Pixels),
    (∀ b ∈ bs, ∀ r, (b.choose r ribbon).natural.width ≤ b.natural.width) →
    (Box.widths (Box.chooseAlong ribbon spare bs).1).length = (Box.widths bs).length ∧
    ∀ i : Nat, ((Box.widths (Box.chooseAlong ribbon spare bs).1)[i]?.getD 0) ≤ ((Box.widths bs)[i]?.getD 0)
  | [], _, _ => ⟨rfl, fun _ => by simp [Box.chooseAlong, Box.widths]; px_omega⟩
  | b :: rest, spare, h => by
    have hr := Box.chooseAlong_widths_le ribbon rest (b.least + spare - (b.choose (b.least + spare) ribbon).natural.width)
      (fun c hc => h c (by simp [hc]))
    refine ⟨by simp [Box.chooseAlong, Box.widths, hr.1], fun i => ?_⟩
    cases i with
    | zero => simpa [Box.chooseAlong, Box.widths] using h b (by simp) _
    | succ j => simpa [Box.chooseAlong, Box.widths] using hr.2 j

theorem Box.chooseEach_widest_le (room ribbon : Pixels) : ∀ (bs : List (Box M)),
    (∀ b ∈ bs, (b.choose room ribbon).natural.width ≤ b.natural.width) →
    widest (Box.naturals (Box.chooseEach room ribbon bs)) ≤ widest (Box.naturals bs)
  | [], _ => by simp [Box.chooseEach]; px_omega
  | b :: rest, h => by
    have h0 := h b (by simp)
    have hr := Box.chooseEach_widest_le room ribbon rest (fun c hc => h c (by simp [hc]))
    simp only [Box.chooseEach, Box.naturals, widest]; px_omega

/-- Choosing never makes a box wider than it asks to be. -/
theorem Box.choose_le_natural (b : Box M) : ∀ room ribbon : Pixels,
    (b.choose room ribbon).natural.width ≤ b.natural.width := by
  induction b using Box.induct with
  | leaf asks draw => intro _ _; simp [Box.choose]; px_omega
  | row align gap kids ih =>
    intro room ribbon
    simp only [Box.choose, Box.row_width]
    have hl := Box.chooseAlong_widths_le ribbon kids (room - spaced gap (Box.leasts kids)) (fun k hk r => ih k hk r ribbon)
    exact spaced_le gap _ _ hl.1 hl.2
  | rowTop gap before on after ihb iho iha =>
    intro room ribbon
    obtain ⟨xs, y, zs, hrt, happ, _⟩ := Box.choose_rowTop room ribbon gap before on after
    rw [hrt, Box.rowTop_width, Box.rowTop_width]
    have hall : ∀ b ∈ before ++ on :: after, ∀ r, (b.choose r ribbon).natural.width ≤ b.natural.width := by
      intro b hb r
      simp only [List.mem_append, List.mem_cons] at hb
      rcases hb with hb | rfl | hb
      · exact ihb b hb r ribbon
      · exact iho r ribbon
      · exact iha b hb r ribbon
    have hl := Box.chooseAlong_widths_le ribbon (before ++ on :: after)
      (room - spaced gap (Box.leasts (before ++ on :: after))) hall
    rw [happ]
    exact spaced_le gap _ _ hl.1 hl.2
  | column gap above on below iha iho ihb =>
    intro room ribbon
    simp only [Box.choose, Box.column_width]
    have wa : widest (Box.naturals (Box.chooseEach room ribbon above)) ≤ widest (Box.naturals above) :=
      Box.chooseEach_widest_le room ribbon above (fun k hk => iha k hk room ribbon)
    have wo : (on.choose room ribbon).natural.width ≤ on.natural.width := iho room ribbon
    have wb : widest (Box.naturals (Box.chooseEach room ribbon below)) ≤ widest (Box.naturals below) :=
      Box.chooseEach_widest_le room ribbon below (fun k hk => ihb k hk room ribbon)
    have splitW : ∀ (xs : List (Box M)) (m : Box M) (ys : List (Box M)),
        widest (Box.naturals (xs ++ m :: ys)) = max (widest (Box.naturals xs)) (max m.natural.width (widest (Box.naturals ys))) := by
      intro xs m ys
      induction xs with
      | nil => simp [Box.naturals, widest]; px_omega
      | cons k ks ihk => simp only [List.cons_append, Box.naturals, widest, ihk]; px_omega
    rw [splitW, splitW]; px_omega
  | layers kids ih =>
    intro room ribbon
    simp only [Box.choose, Box.natural, Extent.over]
    exact Box.chooseEach_widest_le room ribbon kids (fun k hk => ih k hk room ribbon)
  | pad left top right bottom kid ih =>
    intro room ribbon
    have := ih (room - left - right) ribbon
    simp only [Box.choose, Box.natural, Extent.padded]; px_omega
  | center kid ih => intro room ribbon; exact ih room ribbon
  | flow gap lineGap kids ih =>
    intro room ribbon
    simp only [Box.choose, Box.flow_width]
    have hkids := Box.chooseEach_widths_le room ribbon kids (fun k hk => ih k hk room ribbon)
    have hsp := spaced_le gap _ _ hkids.1 hkids.2
    refine Box.lines_width gap lineGap _ _ fun l hl => ?_
    have hbr := Box.broken_width_le gap (min room ribbon) (Box.chooseEach room ribbon kids) [] 0 l hl
    simp only [List.reverse_nil, Box.widths, List.nil_append] at hbr
    px_omega
  | either preferred last ihp ihl =>
    intro room ribbon
    cases preferred with
    | nil =>
      simp only [Box.choose, Box.fitting, Box.natural]
      exact ihl room ribbon
    | cons first rest =>
      simp only [Box.choose, Box.natural]
      split
      · next form hf =>
        rw [Box.first_natural]
        exact Box.fitting_le_first _ first rest form hf
      · split
        · next form hf =>
          rw [Box.first_natural]
          exact Box.fitting_le_first _ first rest form hf
        · next hnone =>
          have := Box.fitting_none _ (first :: rest) hnone first (by simp)
          px_omega
  | marked mark kid whole ih => intro room ribbon; exact ih room ribbon
  | slot i asks least m =>
    intro room ribbon
    simp only [Box.choose, Box.natural]
    split <;> simp only [Box.natural] <;> px_omega

theorem Box.chooseEach_margin (room room' ribbon : Pixels) : ∀ (bs : List (Box M)),
    (∀ b ∈ bs, Past ribbon room room' b.margin → b.choose room ribbon = b.choose room' ribbon) →
    Past ribbon room room' (Box.marginOf bs) →
    Box.chooseEach room ribbon bs = Box.chooseEach room' ribbon bs
  | [], _, _ => rfl
  | b :: rest, ih, h => by
    simp only [Box.marginOf] at h
    simp only [Box.chooseEach,
      ih b (by simp) (h.mono (optLe_left _ _)),
      Box.chooseEach_margin room room' ribbon rest (fun c hc => ih c (by simp [hc])) (h.mono (optLe_right _ _))]

theorem Box.chooseAlong_margin (ribbon : Pixels) : ∀ (bs : List (Box M)) (spare spare' : Pixels),
    (∀ b ∈ bs, ∀ r r', Past ribbon r r' b.margin → b.choose r ribbon = b.choose r' ribbon) →
    Past ribbon (spare + Box.sumLeasts bs) (spare' + Box.sumLeasts bs) (Box.marginAlong bs) →
    (Box.chooseAlong ribbon spare bs).1 = (Box.chooseAlong ribbon spare' bs).1
  | [], _, _, _, _ => rfl
  | b :: rest, spare, spare', ih, h => by
    simp only [Box.marginAlong, Box.sumLeasts] at h
    have hHere := h.mono (optLe_left _ _)
    have hLater := h.mono (optLe_right _ _)
    have hb : b.choose (b.least + spare) ribbon = b.choose (b.least + spare') ribbon := by
      refine ih b (by simp) _ _ ?_
      cases hm : b.margin with
      | none => trivial
      | some mb =>
        rw [hm] at hHere
        simp only [optAdd, Past] at hHere ⊢
        exact ⟨by px_omega, by px_omega⟩
    have hwide := b.choose_le_natural (b.least + spare) ribbon
    have hrest : (Box.chooseAlong ribbon (b.least + spare - (b.choose (b.least + spare) ribbon).natural.width) rest).1 =
        (Box.chooseAlong ribbon (b.least + spare' - (b.choose (b.least + spare') ribbon).natural.width) rest).1 := by
      refine Box.chooseAlong_margin ribbon rest _ _ (fun c hc => ih c (by simp [hc])) ?_
      rw [← hb]
      cases hm : Box.marginAlong rest with
      | none => trivial
      | some mr =>
        rw [hm] at hLater
        simp only [optAdd, Past] at hLater ⊢
        exact ⟨by px_omega, by px_omega⟩
    simp only [Box.chooseAlong]
    rw [hrest, hb]

/-- Past its margin above the ribbon, choosing a box no longer depends on
how much room it is given. -/
theorem Box.choose_margin (b : Box M) : ∀ (room room' ribbon : Pixels),
    Past ribbon room room' b.margin → b.choose room ribbon = b.choose room' ribbon := by
  induction b using Box.induct with
  | leaf asks draw => intros; rfl
  | row align gap kids ih =>
    intro room room' ribbon h
    simp only [Box.margin] at h
    simp only [Box.choose]
    congr 1
    refine Box.chooseAlong_margin ribbon kids _ _ (fun k hk r r' hp => ih k hk r r' ribbon hp) ?_
    rw [Box.spaced_leasts]
    cases hm : Box.marginAlong kids with
    | none => trivial
    | some sm =>
      rw [hm] at h
      simp only [optAdd, Past] at h ⊢
      exact ⟨by px_omega, by px_omega⟩
  | rowTop gap before on after ihb iho iha =>
    intro room room' ribbon h
    simp only [Box.margin] at h
    have hmEq : Box.marginAlong (before ++ on :: after) =
        optMax (optAdd (on.least + Box.sumLeasts after) (Box.marginAlong before))
          (optAdd (Box.sumWidths before) (optMax (optAdd (Box.sumLeasts after) on.margin)
            (optAdd on.natural.width (Box.marginAlong after)))) := by
      rw [Box.marginAlong_append]; rfl
    rw [← hmEq] at h
    have hall : ∀ k ∈ before ++ on :: after, ∀ r r', Past ribbon r r' k.margin → k.choose r ribbon = k.choose r' ribbon := by
      intro k hk r r' hp
      simp only [List.mem_append, List.mem_cons] at hk
      rcases hk with hk | rfl | hk
      · exact ihb k hk r r' ribbon hp
      · exact iho r r' ribbon hp
      · exact iha k hk r r' ribbon hp
    have hPast : Past ribbon
        (room - spaced gap (Box.leasts (before ++ on :: after)) + Box.sumLeasts (before ++ on :: after))
        (room' - spaced gap (Box.leasts (before ++ on :: after)) + Box.sumLeasts (before ++ on :: after))
        (Box.marginAlong (before ++ on :: after)) := by
      rw [Box.spaced_leasts]
      cases hm : Box.marginAlong (before ++ on :: after) with
      | none => trivial
      | some sm =>
        rw [hm] at h
        simp only [optAdd, Past] at h ⊢
        exact ⟨by px_omega, by px_omega⟩
    have eqAll := Box.chooseAlong_margin ribbon (before ++ on :: after) _ _ hall hPast
    obtain ⟨xs1, y1, zs1, hrt1, happ1, hlen1⟩ := Box.choose_rowTop room ribbon gap before on after
    obtain ⟨xs2, y2, zs2, hrt2, happ2, hlen2⟩ := Box.choose_rowTop room' ribbon gap before on after
    rw [← happ1, ← happ2] at eqAll
    have ⟨eqBefore, eqRest⟩ := List.append_inj eqAll (by rw [hlen1, hlen2])
    injection eqRest with eqOn eqAfter
    rw [hrt1, hrt2, eqBefore, eqOn, eqAfter]
  | column gap above on below iha iho ihb =>
    intro room room' ribbon h
    simp only [Box.margin] at h
    have ha := Box.chooseEach_margin room room' ribbon above (fun k hk => iha k hk room room' ribbon) (h.mono (optLe_left _ _))
    have h2 := h.mono (optLe_right _ _)
    have ho := iho room room' ribbon (h2.mono (optLe_left _ _))
    have hb := Box.chooseEach_margin room room' ribbon below (fun k hk => ihb k hk room room' ribbon) (h2.mono (optLe_right _ _))
    simp only [Box.choose, ha, ho, hb]
  | layers kids ih =>
    intro room room' ribbon h
    simp only [Box.margin] at h
    simp only [Box.choose, Box.chooseEach_margin room room' ribbon kids (fun k hk => ih k hk room room' ribbon) h]
  | pad left top right bottom kid ih =>
    intro room room' ribbon h
    simp only [Box.margin] at h
    simp only [Box.choose]
    congr 1
    refine ih _ _ ribbon ?_
    cases hm : kid.margin with
    | none => trivial
    | some mk =>
      rw [hm] at h
      simp only [optAdd, Past] at h ⊢
      exact ⟨by px_omega, by px_omega⟩
  | center kid ih =>
    intro room room' ribbon h
    simp only [Box.margin] at h
    simp only [Box.choose, ih room room' ribbon h]
  | flow gap lineGap kids ih =>
    intro room room' ribbon h
    simp only [Box.margin] at h
    have h0 : ribbon + 0 ≤ room ∧ ribbon + 0 ≤ room' := h.mono (optLe_left _ _)
    have hmin : min room ribbon = min room' ribbon := by px_omega
    have hk := Box.chooseEach_margin room room' ribbon kids (fun k hk => ih k hk room room' ribbon) (h.mono (optLe_right _ _))
    simp only [Box.choose, hmin, hk]
  | either preferred last ihp ihl =>
    intro room room' ribbon h
    simp only [Box.margin] at h
    have h0 : ribbon + 0 ≤ room ∧ ribbon + 0 ≤ room' := h.mono (optLe_left _ _)
    have hmin : min room ribbon = min room' ribbon := by px_omega
    have hl := ihl room room' ribbon (h.mono (optLe_right _ _))
    simp only [Box.choose, hmin, hl]
  | marked mark kid whole ih =>
    intro room room' ribbon h
    simp only [Box.margin] at h
    simp only [Box.choose, ih room room' ribbon h]
  | slot i asks least m =>
    intro room room' ribbon h
    simp only [Box.margin] at h
    split at h
    · next eq =>
      simp only [Box.choose]
      cases asks
      split <;> split
      · rfl
      · congr 2 <;> px_omega
      · congr 2 <;> px_omega
      · rfl
    · have h0 : ribbon + 0 ≤ room ∧ ribbon + 0 ≤ room' := h.mono (optLe_left _ _)
      have hmin : min room ribbon = min room' ribbon := by px_omega
      simp only [Box.choose, hmin]

/-- Clamping `room` to `ribbon + m` chooses the same box. -/
theorem Box.choose_cap (b : Box M) (room ribbon m : Pixels) (h : b.margin = some m) :
    b.choose (min room (ribbon + m)) ribbon = b.choose room ribbon := by
  by_cases le : room ≤ ribbon + m
  · rw [show min room (ribbon + m) = room by px_omega]
  · rw [show min room (ribbon + m) = ribbon + m by px_omega]
    refine b.choose_margin (ribbon + m) room ribbon ?_
    rw [h]; exact ⟨by px_omega, by px_omega⟩

end Deui.Boxes
