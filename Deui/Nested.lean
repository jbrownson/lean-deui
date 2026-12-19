import Deui.Items
import Deui.Tree

/-!
Boxes of a tree of values, value by value.

Each node of a tree has boxes of its own, with its kids' boxes in places
in them (`own`); the tree's boxes are its top's, whole (`whole`). Chosen
and placed whole, a change anywhere chooses and places everything again.
Here each value keeps what it did, and is asked again only if it changed
or is asked something else.

A value's own boxes are made with a slot where each kid goes, which says
what the kid asks for and the least width it comes to (`sizes`): so a
value's own boxes are made again only when a kid's size changes, not when
anything in the kid does. Choosing asks each kid, at its slot, to choose
for the room it's left (`Chose.of`), and placing asks each to place
itself in the room it's given (`Put.of`): what a value chose is a
function of the value and the room and ribbon it was asked for, and where
it was put a function of what it chose and the room it was given. What
comes of it is what choosing and placing the tree's boxes whole gives
(`Chose.of_full`, `Put.of_placed`).

Kept between edits, a value that wasn't edited and is asked for the room
it was asked for answers what it answered, and nothing in it is looked
at; a value that fits is always asked for its own width, so one that
fits before and after is asked the same whatever happens around it
(`Fit.again`, `Put.again`, and that they give what's from nothing:
`Fit.again_of`, `Put.again_of`).
-/

namespace Deui.Boxes

variable {L M N : Type} [Notes M N]

/-! ## Each value's own boxes -/

/-- A value's own boxes, with the room they ask for, the least width
they come to, and the ribbon margin past which room doesn't matter. -/
structure Sized (M : Type) where
  box : Box M
  asks : Extent
  least : Pixels
  margin : Option Pixels

/-- A slot for each of some kids, in their order. -/
def slotsOf (kids : List (Sized M)) : List (Box M) := kids.mapIdx fun i k => .slot i k.asks k.least k.margin

/-- A value's own boxes, from its label and its kids' sizes: `own` given
a slot for each kid. -/
def Sized.of (own : L → List (Box M) → Box M) (l : L) (kids : List (Sized M)) : Sized M :=
  let box := own l (slotsOf kids)
  ⟨box, box.natural, box.least, box.margin⟩

/-- A tree's values, each with its own boxes. -/
def sizes (own : L → List (Box M) → Box M) (t : Tree L) : Tree (Sized M) := Tree.folds (Sized.of own) t

/-- A tree's boxes, whole: its top's own, with each kid's whole where
it goes. -/
def whole (own : L → List (Box M) → Box M) (t : Tree L) : Box M := Tree.top (Tree.folds own t)

theorem whole_node (own : L → List (Box M) → Box M) (l : L) (kids : List (Tree L)) :
    whole own (.node l kids) = own l (kids.map (whole own)) := by
  simp only [whole, Tree.folds_node, Tree.top, List.map_map]
  rfl

/-- A way of making a value's boxes that only puts its kids' boxes in
places, and looks at nothing in them: given a slot for each kid, what it
makes has those slots and no others, and is what it makes of the kids'
boxes once they're in the slots. -/
structure Plain (own : L → List (Box M) → Box M) : Prop where
  fills : ∀ (l : L) (kids : List (Box M)),
    (own l (kids.mapIdx fun i k => .slot i k.natural k.least k.margin)).fill (fun i => kids[i]?) = own l kids
  stands : ∀ (l : L) (kids : List (Box M)),
    (own l (kids.mapIdx fun i k => .slot i k.natural k.least k.margin)).Stands (fun i => kids[i]?)

theorem sizes_node (own : L → List (Box M) → Box M) (l : L) (kids : List (Tree L)) :
    sizes own (.node l kids) =
      .node (Sized.of own l ((kids.map (sizes own)).map Tree.top)) (kids.map (sizes own)) := by
  show Tree.folds (Sized.of own) (.node l kids) = _
  rw [Tree.folds_node]
  rfl

/-- A value's own boxes say what its whole boxes ask for, come to, and
have as their margin, and with its kids' whole boxes in their slots are
its whole boxes. -/
theorem sizes_whole {own : L → List (Box M) → Box M} (plain : Plain own) : ∀ t : Tree L,
    (Tree.top (sizes own t)).asks = (whole own t).natural ∧
    (Tree.top (sizes own t)).least = (whole own t).least ∧
    (Tree.top (sizes own t)).margin = (whole own t).margin := by
  refine Tree.induct fun l kids ih => ?_
  have slots : slotsOf ((kids.map (sizes own)).map Tree.top) =
      (kids.map (whole own)).mapIdx fun i k => .slot i k.natural k.least k.margin := by
    apply List.ext_getElem?
    intro i
    simp only [slotsOf, List.getElem?_mapIdx, List.getElem?_map]
    cases hk : kids[i]? with
    | none => rfl
    | some k =>
      have mem := List.mem_of_getElem? hk
      simp [(ih k mem).1, (ih k mem).2.1, (ih k mem).2.2]
  have fill := plain.fills l (kids.map (whole own))
  have stands := plain.stands l (kids.map (whole own))
  rw [sizes_node, whole_node]
  simp only [Tree.top, Sized.of, slots]
  rw [← fill]
  exact ⟨(Box.fill_natural _ _ stands.asks).symm, (Box.fill_least _ _ stands).symm, (Box.fill_margin _ _ stands).symm⟩

theorem sizes_box {own : L → List (Box M) → Box M} (plain : Plain own) (l : L) (kids : List (Tree L)) :
    (Tree.top (sizes own (.node l kids))).box.Stands (fun i => (kids.map (whole own))[i]?) ∧
      (Tree.top (sizes own (.node l kids))).box.fill (fun i => (kids.map (whole own))[i]?) =
        whole own (.node l kids) := by
  have slots : slotsOf ((kids.map (sizes own)).map Tree.top) =
      (kids.map (whole own)).mapIdx fun i k => .slot i k.natural k.least k.margin := by
    apply List.ext_getElem?
    intro i
    simp only [slotsOf, List.getElem?_mapIdx, List.getElem?_map]
    cases hk : kids[i]? with
    | none => rfl
    | some k => simp [(sizes_whole plain k).1, (sizes_whole plain k).2.1, (sizes_whole plain k).2.2]
  rw [sizes_node, whole_node]
  simp only [Tree.top, Sized.of, slots]
  exact ⟨plain.stands l _, plain.fills l _⟩

/-! ## What a value chose, and where it was put -/

/-- What a value chose, asked for a room and a ribbon. -/
structure Choice (M N : Type) [Notes M N] where
  room : Pixels
  ribbon : Pixels
  /-- Its own boxes with their choices made. Each slot says where among
  the kids asked its kid is, and the room that kid's choice asks for. -/
  made : Box M
  /-- Its boxes with their choices made, whole. -/
  full : Box M
  /-- The room they ask for. -/
  extent : Extent
  /-- Which of the value's kids each kid asked is. -/
  asked : List Nat
  /-- Its own marks and slots, in the order the boxes are in. -/
  items : List (M ⊕ Nat)
  /-- How many marks are in its boxes, whole. -/
  marks : Nat
  /-- What's noted of them all. -/
  note : N
  /-- The lines in this value's chosen boxes, ready to join at its slot. -/
  lines : Lines (Notes.Stop M)
  /-- The lines joined at slots are the chosen boxes' lines, whole. -/
  lines_eq : lines = full.stops Notes.stopOf

/-- What a value chose, and under it what each kid asked chose, in the
order they were asked. -/
abbrev Chose (M N : Type) [Notes M N] : Type := Tree (Choice M N)

/-- Where a value was put, given a room. -/
structure Place (M : Type) where
  given : Extent
  /-- Its chosen boxes placed, whole. -/
  placed : Placed M
  /-- Which of the kids asked each kid put is. -/
  slots : List Nat

/-- Where a value was put, and under it where each kid in a slot of its
was, in the order they were. -/
abbrev Put (M : Type) : Type := Tree (Place M)

/-- Where what isn't there is put. -/
def Put.blank (given : Extent) : Put M := .node ⟨given, .shapes given [], []⟩ []

/-- A value's chosen boxes placed, each slot's kid asked by `kid`. -/
def Put.build (made : Box M) (kid : Nat → Extent → Put M) (given : Extent) : Put M :=
  let r := made.placeBy (fun p : Put M => (Tree.top p).placed) kid given []
  let entries := r.2.reverse
  .node ⟨given, r.1, entries.map (·.1)⟩ (entries.map (·.2))

/-- The kid at a place, asked; what isn't there otherwise. -/
def Put.hook (kids : Array (Extent → Put M)) (k : Nat) (given : Extent) : Put M :=
  match kids[k]? with
  | some f => f given
  | none => Put.blank given

mutual
/-- Where a value that chose is put, given a room: its chosen boxes
placed, each kid put in the room its slot is given. -/
def Put.of : Chose M N → Extent → Put M
  | .node c kids, given => Put.build c.made (Put.hook (Put.ofs kids).toArray) given

def Put.ofs : List (Chose M N) → List (Extent → Put M)
  | [] => []
  | k :: ks => (fun given => Put.of k given) :: Put.ofs ks
end

theorem Put.ofs_eq (kids : List (Chose M N)) : Put.ofs kids = kids.map fun k given => Put.of k given := by
  induction kids with
  | nil => rfl
  | cons k ks ih => simp [Put.ofs, ih]

theorem Put.of_node (c : Choice M N) (kids : List (Chose M N)) (given : Extent) :
    Put.of (.node c kids) given =
      Put.build c.made (Put.hook (kids.map fun k given => Put.of k given).toArray) given := by
  rw [Put.of, Put.ofs_eq]

/-- What a value chose, with how it's put in a room. -/
abbrev Fit (M N : Type) [Notes M N] : Type := Chose M N × (Extent → Put M)

/-- What what isn't there chose. -/
def Chose.blank : Chose M N :=
  .node ⟨0, 0, .leaf ⟨0, 0, 0⟩ fun _ => [], .leaf ⟨0, 0, 0⟩ fun _ => [], ⟨0, 0, 0⟩, [], [], 0, Notes.none M, ⟨0, []⟩, rfl⟩ []

def Fit.blank : Fit M N := (Chose.blank, fun given => Put.of Chose.blank given)

/-- The room what it chose asks for. -/
def Fit.extent (c : Fit M N) : Extent := (Tree.top c.1).extent

/-- Its boxes with their choices made, whole. -/
def Fit.full (c : Fit M N) : Box M := (Tree.top c.1).full

/-- The kid at a place, asked; what isn't there otherwise. -/
def Fit.hook (kids : Array (Pixels → Pixels → Fit M N)) (i : Nat) (room ribbon : Pixels) : Fit M N :=
  match kids[i]? with
  | some f => f room ribbon
  | none => Fit.blank

/-- A value's own boxes chosen for a room and a ribbon, each slot's kid
asked by `kid`; and how it's put, each kid put as it says. -/
def Fit.build (box : Box M) (kid : Nat → Pixels → Pixels → Fit M N) (room ribbon : Pixels) : Fit M N :=
  let r := box.chooseBy Fit.extent kid room ribbon .none
  let entries := r.2.kids.reverse
  let fulls := (entries.map fun x => Fit.full x.2).toArray
  let puts := (entries.map fun x => x.2.2).toArray
  let tops := (entries.map fun x => Tree.top x.2.1).toArray
  let items := r.1.items
  let slot := fun k : Nat => (tops[k]?.map (·.lines)).getD ⟨0, []⟩
  (.node ⟨room, ribbon, r.1, r.1.fill (fun k => fulls[k]?), r.1.natural, entries.map (·.1), items,
      countItems (fun k => (tops[k]?.map (·.marks)).getD 0) items,
      Notes.ofItems (fun k => (tops[k]?.map (·.note)).getD (Notes.none M)) items,
      r.1.stopsBy Notes.stopOf slot, by
        apply Box.stopsBy_fill
        intro i
        simp only [slot, tops, fulls, List.getElem?_toArray, List.getElem?_map, Option.map_map]
        cases entries[i]? with
        | none => rfl
        | some x => exact (Tree.top x.2.1).lines_eq⟩ (entries.map (·.2.1)),
    fun given => Put.build r.1 (Put.hook puts) given)

mutual
/-- What a value chooses, asked for a room and a ribbon: its own boxes
chosen, each kid asked for the room its slot is left. -/
def Fit.of : Tree (Sized M) → Pixels → Pixels → Fit M N
  | .node s kids, room, ribbon => Fit.build s.box (Fit.hook (Fit.ofs kids).toArray) room ribbon

def Fit.ofs : List (Tree (Sized M)) → List (Pixels → Pixels → Fit M N)
  | [] => []
  | k :: ks => (fun room ribbon => Fit.of k room ribbon) :: Fit.ofs ks
end

theorem Fit.ofs_eq (kids : List (Tree (Sized M))) :
    Fit.ofs kids = kids.map fun k room ribbon => Fit.of k room ribbon := by
  induction kids with
  | nil => rfl
  | cons k ks ih => simp [Fit.ofs, ih]

theorem Fit.of_node (s : Sized M) (kids : List (Tree (Sized M))) (room ribbon : Pixels) :
    Fit.of (.node s kids) room ribbon =
      Fit.build s.box (Fit.hook (kids.map fun k room ribbon => Fit.of k room ribbon).toArray) room ribbon := by
  rw [Fit.of, Fit.ofs_eq]

/-- What a value chooses, asked for a room and a ribbon. -/
def Chose.of (t : Tree (Sized M)) (room ribbon : Pixels) : Chose M N := (Fit.of t room ribbon).1

/-- How a fit says it's put is how what it chose is put, where that
holds of each kid it asks. -/
theorem Fit.build_put (box : Box M) (kid : Nat → Pixels → Pixels → Fit M N) (room ribbon : Pixels)
    (h : ∀ i room ribbon, (kid i room ribbon).2 = fun given => Put.of (kid i room ribbon).1 given) :
    (Fit.build box kid room ribbon).2 = fun given => Put.of (Fit.build box kid room ribbon).1 given := by
  have each := Box.chooseBy_kids Fit.extent kid
    (fun x : Nat × Fit M N => x.2.2 = fun given => Put.of x.2.1 given) (fun i room ribbon => h i room ribbon) box
    room ribbon .none (by simp [Asked.none])
  funext given
  simp only [Fit.build, Put.of_node]
  congr 2
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro x hx
  exact each x (by simpa using hx)

theorem Fit.blank_put : (Fit.blank : Fit M N).2 = fun given => Put.of (Fit.blank : Fit M N).1 given := rfl

/-- How a value's fit says it's put is how what it chose is put. -/
theorem Fit.of_put : ∀ (t : Tree (Sized M)) (room ribbon : Pixels),
    (Fit.of t room ribbon).2 = fun given => Put.of (Fit.of t room ribbon).1 given := by
  refine Tree.induct fun s kids ih => ?_
  intro room ribbon
  rw [Fit.of_node]
  refine Fit.build_put _ _ _ _ fun i room ribbon => ?_
  simp only [Fit.hook, List.getElem?_toArray, List.getElem?_map]
  cases hk : kids[i]? with
  | none => exact Fit.blank_put
  | some k => exact ih k (List.mem_of_getElem? hk) room ribbon

theorem Put.blank_placed (given : Extent) :
    (Tree.top (Put.of (Chose.blank : Chose M N) given)).placed = (Tree.top (Chose.blank : Chose M N)).full.place given := by
  simp [Chose.blank, Put.of_node, Put.build, Box.placeBy, Box.place, Tree.top]

/-- What a tree's values choose and where they're put, each asking its
kids, is the tree's boxes chosen and placed whole. -/
theorem Fit.of_whole {own : L → List (Box M) → Box M} (plain : Plain own) : ∀ (t : Tree L) (room ribbon : Pixels),
    (Tree.top (Chose.of (sizes own t) room ribbon)).full = (whole own t).choose room ribbon ∧
    (Tree.top (Chose.of (sizes own t) room ribbon)).extent = ((whole own t).choose room ribbon).natural ∧
    ∀ given, (Tree.top (Put.of (Chose.of (sizes own t) room ribbon) given)).placed =
      ((whole own t).choose room ribbon).place given := by
  refine Tree.induct fun l kids ih => ?_
  intro room ribbon
  obtain ⟨stands, fill⟩ := sizes_box plain l kids
  generalize hb : (Tree.top (sizes own (.node l kids))).box = b at stands fill
  have node : sizes own (.node l kids) = .node (Tree.top (sizes own (.node l kids))) (kids.map (sizes own)) := by
    rw [sizes_node]
    rfl
  let kid : Nat → Pixels → Pixels → Fit M N :=
    Fit.hook ((kids.map (sizes own)).map fun k room ribbon => Fit.of k room ribbon).toArray
  have at_ : ∀ i room ribbon, kid i room ribbon =
      match kids[i]? with
      | some k => Fit.of (sizes own k) room ribbon
      | none => Fit.blank := by
    intro i room ribbon
    simp only [kid, Fit.hook, List.getElem?_toArray, List.getElem?_map]
    cases kids[i]? <;> rfl
  have made := Box.chooseBy_fill Fit.extent kid Fit.full (fun i => (kids.map (whole own))[i]?)
    (fun i k hk room ribbon => by
      rw [List.getElem?_map] at hk
      cases hi : kids[i]? with
      | none => simp [hi] at hk
      | some kt =>
        rw [hi] at hk
        cases hk
        rw [at_, hi]
        exact ⟨(ih kt (List.mem_of_getElem? hi) room ribbon).1, (ih kt (List.mem_of_getElem? hi) room ribbon).2.1⟩)
    b stands room ribbon .none
  rw [fill] at made
  have puts := Box.chooseBy_kids Fit.extent kid
    (fun x : Nat × Fit M N => ∀ given, (Tree.top (Put.of x.2.1 given)).placed = (Tree.top x.2.1).full.place given)
    (fun i room ribbon given => by
      rw [at_]
      cases hi : kids[i]? with
      | none => exact Put.blank_placed given
      | some kt =>
        have law := ih kt (List.mem_of_getElem? hi) room ribbon
        show (Tree.top (Put.of (Chose.of (sizes own kt) room ribbon) given)).placed =
          (Tree.top (Chose.of (sizes own kt) room ribbon)).full.place given
        rw [law.2.2 given, law.1])
    b room ribbon .none (by simp [Asked.none])
  have fulls : (fun k => ((((b.chooseBy Fit.extent kid room ribbon .none).2.kids.reverse.map
      fun x => Fit.full x.2).toArray)[k]?)) = (b.chooseBy Fit.extent kid room ribbon .none).2.fulls Fit.full := by
    funext k
    simp only [Asked.fulls, Asked.at_, List.getElem?_toArray, List.getElem?_map]
  have chose : Chose.of (sizes own (.node l kids)) room ribbon = (Fit.build b kid room ribbon).1 := by
    rw [Chose.of, node, Fit.of_node, hb]
  rw [chose]
  refine ⟨?_, ?_, fun given => ?_⟩
  · simp only [Fit.build, Tree.top_node]
    rw [fulls]
    exact made.2.2
  · simp only [Fit.build, Tree.top_node]
    exact made.natural
  · simp only [Fit.build, Put.of_node, Put.build, Tree.top_node]
    refine (Box.placeBy_fill (fun p : Put M => (Tree.top p).placed) _
      ((b.chooseBy Fit.extent kid room ribbon .none).2.fulls Fit.full) ?_ _ made.2.1 given []).trans
        (by rw [made.2.2])
    intro k x hx given
    simp only [Asked.fulls, Asked.at_] at hx
    cases he : (b.chooseBy Fit.extent kid room ribbon .none).2.kids.reverse[k]? with
    | none => simp [he] at hx
    | some e =>
      rw [he] at hx
      cases hx
      simp only [Put.hook, List.getElem?_toArray, List.getElem?_map, he, Option.map_some]
      exact puts e (by simpa using List.mem_of_getElem? he) given

/-- What a tree's top chooses is the tree's boxes chosen, whole. -/
theorem Chose.of_full {own : L → List (Box M) → Box M} (plain : Plain own) (t : Tree L) (room ribbon : Pixels) :
    (Tree.top (Chose.of (sizes own t) room ribbon)).full = (whole own t).choose room ribbon :=
  (Fit.of_whole plain t room ribbon).1

/-- The room what it chooses asks for is the room they ask for. -/
theorem Chose.of_extent {own : L → List (Box M) → Box M} (plain : Plain own) (t : Tree L) (room ribbon : Pixels) :
    (Tree.top (Chose.of (sizes own t) room ribbon)).extent = ((whole own t).choose room ribbon).natural :=
  (Fit.of_whole plain t room ribbon).2.1

/-- Where a tree's top is put is the tree's chosen boxes placed,
whole. -/
theorem Put.of_placed {own : L → List (Box M) → Box M} (plain : Plain own) (t : Tree L) (room ribbon : Pixels)
    (given : Extent) :
    (Tree.top (Put.of (Chose.of (sizes own t) room ribbon) given)).placed =
      ((whole own t).choose room ribbon).place given :=
  (Fit.of_whole plain t room ribbon).2.2 given

/-! ## Put again

A value that chose what it chose, given the room it was given, is where
it was put. Given other room, its own boxes are placed again, and each
kid is asked the same. -/

/-- Where the kid asked `k`th was put, among what's kept of a value's
kids: looked for where it is when the kids were put in the order they
were asked. -/
def Put.kept? (slots : Array Nat) (puts : Array (Put M)) (k : Nat) : Option (Put M) :=
  if slots[k]? = some k then puts[k]? else none

mutual
/-- Where a value that chose is put, given a room, from where it was put
before: there, if the room is the same or placing its boxes ignores the
room given. -/
def Put.again : Put M → Chose M N → Extent → Put M
  | .node p puts, .node c kids, given =>
    if p.given = given then .node p puts
    else if c.made.ignoresGiven then .node { p with given } puts
    else Put.build c.made (Put.hook (Put.agains (Put.kept? p.slots.toArray puts.toArray) 0 kids).toArray) given

def Put.agains (old : Nat → Option (Put M)) : Nat → List (Chose M N) → List (Extent → Put M)
  | _, [] => []
  | k, c :: cs =>
    (match old k with
      | some p => fun given => Put.again p c given
      | none => fun given => Put.of c given) :: Put.agains old (k + 1) cs
end

/-- Every kid kept in what's built is what `kid` answered for the slot
it's kept for. -/
theorem Put.build_kids (made : Box M) (kid : Nat → Extent → Put M) (given : Extent) (m k : Nat) (p : Put M)
    (hs : (Tree.top (Put.build made kid given)).slots[m]? = some k)
    (hp : (Tree.kids (Put.build made kid given))[m]? = some p) : ∃ g, p = kid k g := by
  have each := Box.placeBy_kids (fun p : Put M => (Tree.top p).placed) kid (fun x => ∃ g, x.2 = kid x.1 g)
    (fun k g => ⟨g, rfl⟩) made given [] (by simp)
  simp only [Put.build, Tree.top_node, Tree.kids_node, List.getElem?_map] at hs hp
  cases he : (made.placeBy (fun p : Put M => (Tree.top p).placed) kid given []).2.reverse[m]? with
  | none => simp [he] at hs
  | some e =>
    rw [he] at hs hp
    simp only [Option.map_some, Option.some.injEq] at hs hp
    subst hs
    subst hp
    exact each e (by simpa using List.mem_of_getElem? he)

theorem Put.agains_eq (old : Nat → Option (Put M)) : ∀ (kids : List (Chose M N)) (k0 : Nat),
    (∀ k c p, kids[k]? = some c → old (k0 + k) = some p → ∀ given, Put.again p c given = Put.of c given) →
    Put.agains old k0 kids = Put.ofs kids
  | [], _, _ => rfl
  | c :: cs, k0, h => by
    simp only [Put.agains, Put.ofs]
    rw [Put.agains_eq old cs (k0 + 1) fun k c' p hc hp =>
      h (k + 1) c' p (by simpa using hc) (by rw [← hp]; congr 1; omega)]
    congr 1
    cases ho : old k0 with
    | none => rfl
    | some p =>
      funext given
      exact h 0 c p (by simp) (by simpa using ho) given

/-- A value put again is put where it's put from nothing. -/
theorem Put.again_of : ∀ (c : Chose M N) (p : Put M) (g given : Extent),
    p = Put.of c g → Put.again p c given = Put.of c given := by
  refine Tree.induct fun c kids ih => ?_
  intro p g given hp
  cases p with
  | node pl puts =>
    rw [Put.again]
    have was : pl.given = g := by
      have := congrArg (fun p : Put M => (Tree.top p).given) hp
      simpa [Put.of_node, Put.build, Tree.top_node] using this
    by_cases same : pl.given = given
    · rw [ite_eq_left same, hp, ← same, was]
    · rw [ite_eq_right same]
      by_cases ign : c.made.ignoresGiven = true
      · rw [ite_eq_left ign, Put.of_node]
        rw [Put.of_node, Put.build] at hp
        injection hp with hp1 hp2
        rw [hp1, hp2]
        simp only [Put.build]
        rw [Box.placeBy_ignoresGiven _ _ c.made ign g given []]
      · rw [ite_eq_right ign, Put.of_node, Put.agains_eq, Put.ofs_eq]
        intro k ck pk hck hpk given
        simp only [Put.kept?, Nat.zero_add, List.getElem?_toArray] at hpk
        split at hpk
        · next hs =>
          have top : Tree.top (Put.of (.node c kids) g) = pl := by rw [← hp]; rfl
          have under : Tree.kids (Put.of (.node c kids) g) = puts := by rw [← hp]; rfl
          rw [Put.of_node] at top under
          obtain ⟨g', hg⟩ := Put.build_kids c.made _ g k k pk (by rw [top]; exact hs) (by rw [under]; exact hpk)
          simp only [Put.hook, List.getElem?_toArray, List.getElem?_map, hck, Option.map_some] at hg
          exact ih ck (List.mem_of_getElem? hck) pk g' given hg
        · cases hpk

theorem Put.again_placed (p : Put M) (c : Chose M N) (given : Extent)
    (h : given = (Tree.top p).given ∨ (Tree.top c).made.ignoresGiven = true) :
    (Tree.top (Put.again p c given)).placed = (Tree.top p).placed := by
  cases p; cases c; rw [Put.again]
  split
  · rfl
  · next hneq =>
    split
    · rfl
    · next hnot =>
      rcases h with heq | hign
      · exact absurd heq.symm hneq
      · exact absurd hign hnot

/-! ## Where a kid comes from -/

/-- Where a kid of a value comes from, after edits of the value: the kid
it was, and the edits of that kid since. None for a new kid. -/
abbrev Origin (L : Type) : Type := Option (Nat × List (Tree.Edit L))

namespace Origin

/-- Each kid from itself, no edit since. -/
def same {A : Type} : Nat → List A → List (Origin L)
  | _, [] => []
  | i, _ :: ks => some (i, []) :: same (i + 1) ks

theorem same_map {A B : Type} (f : A → B) : ∀ (ks : List A) (i : Nat), (same i (ks.map f) : List (Origin L)) = same i ks
  | [], _ => rfl
  | _ :: ks, i => by simp only [List.map_cons, same, same_map f ks (i + 1)]

/-- Each kid's run, after its edits since. -/
def each : List (List (Tree.Edit L)) → List (Origin L) → List (Origin L)
  | es :: runs, o :: os => o.map (fun o => (o.1, o.2 ++ es)) :: each runs os
  | _, os => os

/-- Where a source's kid comes from. -/
def source (had : Array (Origin L)) : Tree.Source L → Option (Origin L)
  | .kept j => had[j]?
  | .fresh _ => some none

/-- Where each kid comes from, after one more edit. -/
def step : Tree.Edit L → List (Origin L) → List (Origin L)
  | .replace t, _ => (Tree.kids t).map fun _ => none
  | .kid i e, os => os.modify i (Option.map fun o => (o.1, o.2 ++ [e]))
  | .reshape _ sources, os => sources.filterMap (source os.toArray)
  | .each runs, os => each runs os

/-- Where each kid comes from, after a run of edits. -/
def run : List (Tree.Edit L) → List (Origin L) → List (Origin L)
  | [], os => os
  | e :: es, os => run es (step e os)

/-- Origins say truly where some kids come from: each is the kid it says
of the old ones, after the edits it says. -/
def Tracks (olds : List (Tree L)) : List (Origin L) → List (Tree L) → Prop
  | [], [] => True
  | o :: os, k :: ks =>
    (∀ j es, o = some (j, es) → ∃ k0, olds[j]? = some k0 ∧ Tree.Edit.applyRun es k0 = k) ∧ Tracks olds os ks
  | [], _ :: _ => False
  | _ :: _, [] => False

theorem Tracks.get {olds : List (Tree L)} : ∀ {os : List (Origin L)} {ks : List (Tree L)}, Tracks olds os ks →
    ∀ i : Nat, (os[i]? = none ∧ ks[i]? = none) ∨ ∃ o k, os[i]? = some o ∧ ks[i]? = some k ∧
      ∀ j es, o = some (j, es) → ∃ k0, olds[j]? = some k0 ∧ Tree.Edit.applyRun es k0 = k
  | [], [], _, _ => by simp
  | o :: os, k :: ks, h, 0 => .inr ⟨o, k, rfl, rfl, h.1⟩
  | o :: os, k :: ks, h, i + 1 => by simpa using Tracks.get h.2 i
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

theorem tracks_same (olds : List (Tree L)) : ∀ (ks : List (Tree L)) (n : Nat),
    (∀ i, ks[i]? = olds[n + i]?) → Tracks olds (same n ks) ks
  | [], _, _ => trivial
  | k :: ks, n, h =>
    ⟨fun j es e => by
      cases e
      exact ⟨k, by simpa using (h 0).symm, rfl⟩,
     tracks_same olds ks (n + 1) fun i => by
      have := h (i + 1)
      rw [show n + 1 + i = n + (i + 1) by omega]
      simpa using this⟩

theorem tracks_new (olds : List (Tree L)) : ∀ ks : List (Tree L), Tracks olds (ks.map fun _ => none) ks
  | [] => trivial
  | _ :: ks => ⟨fun _ _ e => (by cases e), tracks_new olds ks⟩

theorem Tracks.modify {olds : List (Tree L)} (e : Tree.Edit L) : ∀ (os : List (Origin L)) (ks : List (Tree L)) (i : Nat),
    Tracks olds os ks →
    Tracks olds (os.modify i (Option.map fun o => (o.1, o.2 ++ [e]))) (ks.modify i (Tree.Edit.apply e))
  | [], [], _, _ => by simp [Tracks]
  | o :: os, k :: ks, 0, h => by
    simp only [List.modify_cons, ↓reduceIte]
    refine ⟨fun j es eq => ?_, h.2⟩
    cases o with
    | none => cases eq
    | some jr =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at eq
      obtain ⟨k0, hk0, hrun⟩ := h.1 jr.1 jr.2 rfl
      refine ⟨k0, by rw [← eq.1]; exact hk0, ?_⟩
      rw [← eq.2, Tree.Edit.applyRun_append, hrun]
      rfl
  | o :: os, k :: ks, i + 1, h => by
    simp only [List.modify_succ_cons]
    exact ⟨h.1, Tracks.modify e os ks i h.2⟩
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim

theorem Tracks.reshape {olds : List (Tree L)} {os : List (Origin L)} {ks : List (Tree L)} (h : Tracks olds os ks) :
    ∀ sources : List (Tree.Source L),
      Tracks olds (sources.filterMap (source os.toArray)) (sources.filterMap (Tree.Source.tree? ks))
  | [] => trivial
  | .fresh t :: rest => by
    simp only [List.filterMap_cons, source, Tree.Source.tree?]
    exact ⟨fun _ _ e => (by cases e), Tracks.reshape h rest⟩
  | .kept j :: rest => by
    simp only [List.filterMap_cons, source, Tree.Source.tree?, List.getElem?_toArray]
    rcases h.get j with ⟨ho, hk⟩ | ⟨o, k, ho, hk, to⟩
    · rw [ho, hk]
      exact Tracks.reshape h rest
    · rw [ho, hk]
      exact ⟨to, Tracks.reshape h rest⟩

theorem each_nil (os : List (Origin L)) : each [] os = os := by cases os <;> rfl

theorem Tracks.each {olds : List (Tree L)} : ∀ (runs : List (List (Tree.Edit L))) (os : List (Origin L))
    (ks : List (Tree L)), Tracks olds os ks → Tracks olds (Origin.each runs os) (Tree.Edit.applyEach runs ks)
  | [], os, ks, h => by rw [each_nil, Tree.Edit.applyEach_nil]; exact h
  | _ :: _, [], [], _ => trivial
  | es :: runs, o :: os, k :: ks, h => by
    simp only [Origin.each, Tree.Edit.applyEach]
    refine ⟨fun j run eq => ?_, Tracks.each runs os ks h.2⟩
    cases o with
    | none => cases eq
    | some jr =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at eq
      obtain ⟨k0, hk0, hrun⟩ := h.1 jr.1 jr.2 rfl
      refine ⟨k0, by rw [← eq.1]; exact hk0, ?_⟩
      rw [← eq.2, Tree.Edit.applyRun_append, hrun]
  | _ :: _, [], _ :: _, h => h.elim
  | _ :: _, _ :: _, [], h => h.elim

theorem Tracks.step {olds : List (Tree L)} (l : L) {os : List (Origin L)} {ks : List (Tree L)}
    (h : Tracks olds os ks) : ∀ e : Tree.Edit L,
      Tracks olds (Origin.step e os) (Tree.kids (Tree.Edit.apply e (.node l ks)))
  | .replace t => by
    simp only [Origin.step, Tree.Edit.apply]
    exact tracks_new olds _
  | .kid i e => by
    simp only [Origin.step, Tree.Edit.apply, Tree.kids_node]
    exact Tracks.modify e os ks i h
  | .reshape _ sources => by
    simp only [Origin.step, Tree.Edit.apply, Tree.kids_node]
    exact Tracks.reshape h sources
  | .each runs => by
    simp only [Origin.step, Tree.Edit.apply, Tree.kids_node]
    exact Tracks.each runs os ks h

/-- After a run of edits of a value, the origins say truly where its
kids come from. -/
theorem Tracks.run {olds : List (Tree L)} : ∀ (es : List (Tree.Edit L)) (t : Tree L) (os : List (Origin L)),
    Tracks olds os (Tree.kids t) → Tracks olds (Origin.run es os) (Tree.kids (Tree.Edit.applyRun es t))
  | [], _, _, h => h
  | e :: es, .node l ks, os, h => by
    simp only [Origin.run, Tree.Edit.applyRun]
    exact Tracks.run es _ _ (Tracks.step l h e)

end Origin

/-! ## Chosen again

A value is asked again with what's known of it from before: the value as
it was, what it chose and where that was put, and the edits of it since.
With no edit since, asked for the room it was asked for, it answers what
it answered. Else its own boxes are chosen again, each kid asked with
what's known of it: the kid it comes from, by the edits. -/

/-- What's known of a value from before. -/
structure Hint (L M N : Type) [Notes M N] where
  /-- The value as it was, with its own boxes. -/
  tree : Tree (Sized M)
  /-- What it chose. -/
  chose : Chose M N
  /-- Where that was put, where it's kept. -/
  put : Option (Put M)
  /-- The edits of the value since. -/
  run : List (Tree.Edit L)

/-- The first place a number is at in a list, counting from `m`. -/
def placeOf (j : Nat) : List Nat → Nat → Option Nat
  | [], _ => none
  | x :: xs, m => if x = j then some m else placeOf j xs (m + 1)

theorem placeOf_at (j : Nat) : ∀ (xs : List Nat) (m p : Nat), placeOf j xs m = some p →
    ∃ q, p = m + q ∧ xs[q]? = some j
  | [], _, _, h => by simp [placeOf] at h
  | x :: xs, m, p, h => by
    simp only [placeOf] at h
    split at h
    · next hx =>
      cases h
      exact ⟨0, rfl, by simp [hx]⟩
    · obtain ⟨q, hq, hj⟩ := placeOf_at j xs (m + 1) p h
      exact ⟨q + 1, by omega, by simpa using hj⟩

/-- Where among the kids asked a kid is: where it is when each kid was
asked once, in order, and else the first place it's found. -/
def askedAt (asked : List Nat) (array : Array Nat) (j : Nat) : Option Nat :=
  if array[j]? = some j then some j else placeOf j asked 0

theorem askedAt_at (asked : List Nat) (j m : Nat) (h : askedAt asked asked.toArray j = some m) :
    asked[m]? = some j := by
  simp only [askedAt, List.getElem?_toArray] at h
  split at h
  · next hj =>
    cases h
    exact hj
  · obtain ⟨q, hq, hj⟩ := placeOf_at j asked 0 m h
    rw [show m = q by omega]
    exact hj

/-- What's known of a kid, from where it comes from: nothing of a new
one, or of one that wasn't asked. -/
def Hint.kid (olds : Array (Tree (Sized M))) (asked : List Nat) (askedArray : Array Nat) (choses : Array (Chose M N))
    (puts : Nat → Option (Put M)) : Origin L → Option (Hint L M N)
  | none => none
  | some (j, run) =>
    match olds[j]?, askedAt asked askedArray j with
    | some t, some m => (choses[m]?).map fun c => ⟨t, c, puts m, run⟩
    | _, _ => none

/-- What's known of each kid a value has now. -/
def Hint.kids (h : Hint L M N) : List (Option (Hint L M N)) :=
  -- Index the old placements once for all siblings. Matching inside the
  -- lookup function would rebuild both arrays for each child.
  let indexed := match h.put with
    | some p => ((Tree.top p).slots.toArray, (Tree.kids p).toArray)
    | none => (#[], #[])
  let puts := Put.kept? indexed.1 indexed.2
  (Origin.run h.run (Origin.same 0 (Tree.kids h.tree))).map
    (Hint.kid (Tree.kids h.tree).toArray (Tree.top h.chose).asked (Tree.top h.chose).asked.toArray
      (Tree.kids h.chose).toArray puts)

/-- How what a value chose is put, with where it was put before. -/
def Fit.kept (c : Chose M N) : Option (Put M) → Extent → Put M
  | some p => fun given => Put.again p c given
  | none => fun given => Put.of c given

mutual
/-- What a value chooses, asked for a room and a ribbon, with what's
known of it from before. -/
def Fit.again : Option (Hint L M N) → Tree (Sized M) → Pixels → Pixels → Fit M N
  | none, t, room, ribbon => Fit.of t room ribbon
  | some h, .node s kids, room, ribbon =>
    if h.run.isEmpty = true ∧ (Tree.top h.chose).room = room ∧ (Tree.top h.chose).ribbon = ribbon then
      (h.chose, Fit.kept h.chose h.put)
    else Fit.build s.box (Fit.hook (Fit.agains h.kids kids).toArray) room ribbon

def Fit.agains : List (Option (Hint L M N)) → List (Tree (Sized M)) → List (Pixels → Pixels → Fit M N)
  | _, [] => []
  | [], k :: ks => (fun room ribbon => Fit.of k room ribbon) :: Fit.agains [] ks
  | h :: hs, k :: ks => (fun room ribbon => Fit.again h k room ribbon) :: Fit.agains hs ks
end

/-- What's known of a value is true of it: it's what a value chose, and
where that was put, and the edits take that value to this one. -/
def Hint.Sound (own : L → List (Box M) → Box M) (h : Hint L M N) (t : Tree (Sized M)) : Prop :=
  ∃ (t0 : Tree L) (room ribbon : Pixels), h.tree = sizes own t0 ∧ h.chose = Chose.of (sizes own t0) room ribbon ∧
    (∀ p, h.put = some p → ∃ g, p = Put.of h.chose g) ∧ t = sizes own (Tree.Edit.applyRun h.run t0)

theorem Chose.of_node (s : Sized M) (kids : List (Tree (Sized M))) (room ribbon : Pixels) :
    Chose.of (.node s kids) room ribbon =
      (Fit.build s.box (Fit.hook (kids.map fun k room ribbon => Fit.of k room ribbon).toArray) room ribbon).1 := by
  rw [Chose.of, Fit.of_node]

/-- What a value chose says the room and the ribbon it was asked for. -/
theorem Chose.of_asked : ∀ (t : Tree (Sized M)) (room ribbon : Pixels),
    (Tree.top (Chose.of t room ribbon)).room = room ∧ (Tree.top (Chose.of t room ribbon)).ribbon = ribbon
  | .node s kids, room, ribbon => by
    rw [Chose.of_node]
    exact ⟨rfl, rfl⟩

/-- Every kid kept in what's built chose what `kid` answered for the kid
it's kept as. -/
theorem Fit.build_kids (box : Box M) (kid : Nat → Pixels → Pixels → Fit M N) (room ribbon : Pixels) (m j : Nat)
    (c : Chose M N) (ha : (Tree.top (Fit.build box kid room ribbon).1).asked[m]? = some j)
    (hc : (Tree.kids (Fit.build box kid room ribbon).1)[m]? = some c) : ∃ r rb, c = (kid j r rb).1 := by
  have each := Box.chooseBy_kids Fit.extent kid (fun x : Nat × Fit M N => ∃ r rb, x.2 = kid x.1 r rb)
    (fun i r rb => ⟨r, rb, rfl⟩) box room ribbon .none (by simp [Asked.none])
  simp only [Fit.build, Tree.top_node, Tree.kids_node, List.getElem?_map] at ha hc
  cases he : (box.chooseBy Fit.extent kid room ribbon .none).2.kids.reverse[m]? with
  | none => simp [he] at ha
  | some e =>
    rw [he] at ha hc
    simp only [Option.map_some, Option.some.injEq] at ha hc
    subst ha
    subst hc
    obtain ⟨r, rb, eq⟩ := each e (by simpa using List.mem_of_getElem? he)
    exact ⟨r, rb, by rw [eq]⟩

/-- What's known of a value's kids is true of them, where what's known
of the value is true of it. -/
theorem Hint.kids_sound {own : L → List (Box M) → Box M} {h : Hint L M N} {t : Tree (Sized M)} (sound : h.Sound own t)
    (i : Nat) (hk : Hint L M N) (k : Tree (Sized M)) (hi : h.kids[i]? = some (some hk))
    (ki : (Tree.kids t)[i]? = some k) : hk.Sound own k := by
  obtain ⟨t0, room, ribbon, htree, hchose, hput, ht⟩ := sound
  cases t0 with
  | node l0 kids0 =>
    have olds : Tree.kids h.tree = kids0.map (sizes own) := by rw [htree, sizes_node]; rfl
    have tracks : Origin.Tracks kids0 (Origin.run h.run (Origin.same 0 (Tree.kids h.tree)))
        (Tree.kids (Tree.Edit.applyRun h.run (.node l0 kids0))) := by
      rw [olds, Origin.same_map]
      exact Origin.Tracks.run h.run _ _ (Origin.tracks_same kids0 kids0 0 (by simp))
    have news : Tree.kids t = (Tree.kids (Tree.Edit.applyRun h.run (.node l0 kids0))).map (sizes own) := by
      rw [ht]
      generalize Tree.Edit.applyRun h.run (.node l0 kids0) = t'
      cases t' with
      | node l' kids' => rw [sizes_node]; rfl
    rw [news, List.getElem?_map] at ki
    simp only [Hint.kids, List.getElem?_map] at hi
    rcases tracks.get i with ⟨ho, _⟩ | ⟨o, k', ho, hk', to⟩
    · simp [ho] at hi
    · rw [ho] at hi
      rw [hk'] at ki
      simp only [Option.map_some, Option.some.injEq] at hi ki
      cases o with
      | none => simp [Hint.kid] at hi
      | some jr =>
        obtain ⟨j, es⟩ := jr
        obtain ⟨k0, hk0, hrun⟩ := to j es rfl
        simp only [Hint.kid, List.getElem?_toArray] at hi
        split at hi
        · next told m hold hm =>
          have at_ := askedAt_at _ j m hm
          cases hc : (Tree.kids h.chose)[m]? with
          | none => simp [hc] at hi
          | some c =>
            rw [hc] at hi
            simp only [Option.map_some, Option.some.injEq] at hi
            rw [olds, List.getElem?_map, hk0] at hold
            simp only [Option.map_some, Option.some.injEq] at hold
            have node : h.chose = (Fit.build (Tree.top (sizes own (.node l0 kids0))).box
                (Fit.hook ((kids0.map (sizes own)).map fun k room ribbon => Fit.of k room ribbon).toArray)
                room ribbon).1 := by
              rw [hchose, sizes_node, Chose.of_node]
              rfl
            have chose : ∃ r rb, c = Chose.of (sizes own k0) r rb := by
              obtain ⟨r, rb, eq⟩ := Fit.build_kids _ _ room ribbon m j c (by rw [← node]; exact at_)
                (by rw [← node]; exact hc)
              refine ⟨r, rb, ?_⟩
              rw [eq]
              simp only [Fit.hook, List.getElem?_toArray, List.getElem?_map, hk0, Option.map_some]
              rfl
            obtain ⟨r, rb, hchose'⟩ := chose
            refine ⟨k0, r, rb, ?_, ?_, ?_, ?_⟩
            · rw [← hi, ← hold]
            · rw [← hi]
              exact hchose'
            · intro pk hpk
              rw [← hi] at hpk ⊢
              simp only at hpk ⊢
              cases hp : h.put with
              | none => simp [hp, Put.kept?] at hpk
              | some p =>
                rw [hp] at hpk
                simp only [Put.kept?, List.getElem?_toArray] at hpk
                split at hpk
                · next hs =>
                  obtain ⟨g, hg⟩ := hput p hp
                  cases hcn : h.chose with
                  | node cc choses =>
                    rw [hcn, Put.of_node] at hg
                    rw [hcn, Tree.kids_node] at hc
                    obtain ⟨g', eq⟩ := Put.build_kids cc.made _ g m m pk (by rw [← hg]; exact hs)
                      (by rw [← hg]; exact hpk)
                    refine ⟨g', ?_⟩
                    rw [eq]
                    simp only [Put.hook, List.getElem?_toArray, List.getElem?_map, hc, Option.map_some]
                · cases hpk
            · rw [← hi, ← ki, ← hrun]
        · simp at hi

theorem Fit.agains_eq : ∀ (kids : List (Tree (Sized M))) (hints : List (Option (Hint L M N))),
    (∀ (i : Nat) h k, hints[i]? = some (some h) → kids[i]? = some k →
      ∀ room ribbon, Fit.again (some h) k room ribbon = Fit.of k room ribbon) →
    Fit.agains hints kids = Fit.ofs kids
  | [], _, _ => by cases ‹List (Option (Hint L M N))› <;> rfl
  | k :: ks, [], _ => by
    simp only [Fit.agains, Fit.ofs]
    rw [Fit.agains_eq ks [] fun i h k hi _ => by simp at hi]
  | k :: ks, h :: hs, law => by
    simp only [Fit.agains, Fit.ofs]
    rw [Fit.agains_eq ks hs fun i h' k' hi hk => law (i + 1) h' k' (by simpa using hi) (by simpa using hk)]
    congr 1
    cases h with
    | none => funext room ribbon; rw [Fit.again]
    | some h => funext room ribbon; exact law 0 h k (by simp) (by simp) room ribbon

/-- A value asked again, with what's truly known of it from before,
answers what it answers from nothing. -/
theorem Fit.again_of (own : L → List (Box M) → Box M) : ∀ (t : Tree (Sized M)) (hint : Option (Hint L M N)),
    (∀ h, hint = some h → h.Sound own t) → ∀ room ribbon, Fit.again hint t room ribbon = Fit.of t room ribbon := by
  refine Tree.induct fun s kids ih => ?_
  intro hint sound room ribbon
  cases hint with
  | none => rw [Fit.again]
  | some h =>
    have known := sound h rfl
    rw [Fit.again]
    split
    · next same =>
      obtain ⟨t0, r0, rb0, htree, hchose, hput, ht⟩ := known
      have none : h.run = [] := List.isEmpty_iff.mp same.1
      rw [none] at ht
      have asked := Chose.of_asked (sizes own t0) r0 rb0
      rw [← hchose] at asked
      have chose : h.chose = (Fit.of (.node s kids) room ribbon).1 := by
        rw [hchose, ht, ← asked.1, ← asked.2, same.2.1, same.2.2]
        rfl
      refine Prod.ext chose ?_
      show Fit.kept h.chose h.put = _
      rw [Fit.of_put, ← chose]
      cases hp : h.put with
      | none => rfl
      | some p =>
        obtain ⟨g, hg⟩ := hput p hp
        funext given
        exact Put.again_of h.chose p g given hg
    · rw [Fit.of, Fit.agains_eq kids h.kids fun i hk k hi ki room ribbon =>
        ih k (List.mem_of_getElem? ki) (some hk)
          (fun h' eq => by cases eq; exact Hint.kids_sound known i hk k hi ki) room ribbon]

/-! ## A tree's boxes, kept -/

/-- Boxes fitted: with their choices made, the room they ask for, and
they placed; and what each value chose, which what's read of them goes
through (`Deui/Read.lean`). -/
structure Laid (M N : Type) [Notes M N] where
  chosen : Box M
  extent : Extent
  placed : Placed M
  chose : Chose M N
  /-- The chosen boxes' stops, by drawn row. -/
  stops : Lines (Notes.Stop M)
  /-- The lines read from the top value are the whole part's lines. -/
  stops_eq : stops = chosen.stops Notes.stopOf

/-- Read a part's lines from what its values chose. -/
def Laid.fromChoice (chose : Chose M N) (put : Put M) : Laid M N :=
  let top := Tree.top chose
  ⟨top.full, top.extent, (Tree.top put).placed, chose, top.lines, top.lines_eq⟩

/-- The canonical `(room, ribbon)` a top value is asked for: its own
width where it fits or has no ribbon margin, and clamped to `ribbon + m`
otherwise. -/
def Fit.askedFor (s : Sized M) (room ribbon : Pixels) : Pixels × Pixels :=
  if s.asks.width ≤ min room ribbon then (s.asks.width, s.asks.width)
  else match s.margin with
    | none => (s.asks.width, s.asks.width)
    | some m => (min room (ribbon + m), ribbon)

/-- What a tree's top chooses, asked as a kid is: for its own width where
it fits, or clamped to its ribbon margin, so one that fits or is past its
margin before and after a change of the room is asked the same. -/
def Fit.top (hint : Option (Hint L M N)) (t : Tree (Sized M)) (room ribbon : Pixels) : Fit M N :=
  let ask := Fit.askedFor (Tree.top t) room ribbon
  Fit.again hint t ask.1 ask.2

theorem Fit.top_of (own : L → List (Box M) → Box M) (t : Tree (Sized M)) (h : Hint L M N) (sound : h.Sound own t)
    (room ribbon : Pixels) : Fit.top (some h) t room ribbon = Fit.top (none : Option (Hint L M N)) t room ribbon := by
  simp only [Fit.top]
  rw [Fit.again_of own t (some h) (fun h' eq => by cases eq; exact sound), Fit.again]

theorem Fit.top_put (t : Tree (Sized M)) (room ribbon : Pixels) :
    (Fit.top (none : Option (Hint L M N)) t room ribbon).2 =
      fun given => Put.of (Fit.top (none : Option (Hint L M N)) t room ribbon).1 given := by
  simp only [Fit.top]
  rw [Fit.again]
  exact Fit.of_put t _ _

/-- What a tree's top is asked for chooses what the room and the ribbon
choose. -/
theorem Fit.top_whole {own : L → List (Box M) → Box M} (plain : Plain own) (t : Tree L) (room ribbon : Pixels) :
    ∃ r rb, (Fit.top (none : Option (Hint L M N)) (sizes own t) room ribbon).1 = Chose.of (sizes own t) r rb ∧
      (whole own t).choose r rb = (whole own t).choose room ribbon := by
  simp only [Fit.top, Fit.askedFor]
  have sw := sizes_whole plain t
  split
  · next fits =>
    rw [sw.1] at fits
    refine ⟨_, _, by rw [Fit.again]; rfl, ?_⟩
    rw [sw.1, Box.choose_first _ _ _ fits, Box.choose_first _ _ _ (by px_omega)]
  · cases hm : (Tree.top (sizes own t)).margin with
    | none =>
      refine ⟨_, _, by rw [Fit.again]; rfl, ?_⟩
      rw [sw.1]
      exact (whole own t).choose_margin_none (by rw [← sw.2.2, hm]) _ _ _ _
    | some m =>
      refine ⟨_, _, by rw [Fit.again]; rfl, ?_⟩
      exact (whole own t).choose_cap room ribbon m (by rw [← sw.2.2, hm])

/-- A tree's boxes chosen for a room and a ribbon, whole, and placed in
the room `give` says they're given, for the room there is and the room
they ask for; with what each value chose. -/
def Laid.of (give : Pixels → Extent → Extent) (own : L → List (Box M) → Box M) (t : Tree L) (room ribbon : Pixels) :
    Laid M N :=
  let chosen := (whole own t).choose room ribbon
  ⟨chosen, chosen.natural, chosen.place (give room chosen.natural),
    (Fit.top (none : Option (Hint L M N)) (sizes own t) room ribbon).1, chosen.stops Notes.stopOf, rfl⟩

/-- A tree's boxes fitted, value by value, with what each value chose and
where it was put. -/
def fittedOf (own : L → List (Box M) → Box M) (give : Pixels → Extent → Extent) (across : Pixels × Pixels)
    (t : Tree L) : Laid M N × ((Pixels × Pixels) × Tree L × Tree (Sized M) × Chose M N × Put M) :=
  let sized := sizes own t
  let chose := (Fit.top (none : Option (Hint L M N)) sized across.1 across.2).1
  let put := Put.of chose (give across.1 (Tree.top chose).extent)
  (Laid.fromChoice chose put, (across, t, sized, chose, put))

/-- A tree's boxes fitted to a room and a ribbon, as an incremental
function of them and the tree. It keeps the tree, each value's own
boxes, what each chose and where each was put. An edit of the tree makes
again the own boxes of the values it changes and of those above them
whose kids' sizes it changes, and asks again the values on the way to
what it changed; every other value answers what it answered. Another
room asks again the values that don't fit in it. A run that changes no
value, for the room as it was, gives no edit. -/
def fitted (own : L → List (Box M) → Box M) (same : L → L → Bool) (give : Pixels → Extent → Extent)
    (again : Tree.Refold (Sized.of own) := .fresh _) :
    Cached (prod (latest (Pixels × Pixels)) (runs (Tree.edits L))) (runs (latest (Laid M N))) where
  Cache := (Pixels × Pixels) × Tree L × Tree (Sized M) × Chose M N × Put M
  f a := fittedOf own give a.1 a.2
  df k d :=
    let across : Pixels × Pixels := d.1
    let left := Tree.Edit.trimRun same d.2 k.2.1
    if left.isEmpty = true ∧ across = k.1 then ([], k)
    else if left.isEmpty = true ∧
        Fit.askedFor (Tree.top k.2.2.1) across.1 across.2 = Fit.askedFor (Tree.top k.2.2.1) k.1.1 k.1.2 ∧
        (give across.1 (Tree.top k.2.2.2.1).extent = (Tree.top k.2.2.2.2).given ∨
          (Tree.top k.2.2.2.1).made.ignoresGiven = true) then
      let put := Put.again k.2.2.2.2 k.2.2.2.1 (give across.1 (Tree.top k.2.2.2.1).extent)
      ([], (across, k.2.1, k.2.2.1, k.2.2.2.1, put))
    else
      let sized := Tree.Edit.refoldRun (Sized.of own) again left k.2.1 k.2.2.1
      let fit := Fit.top (some ⟨k.2.2.1, k.2.2.2.1, some k.2.2.2.2, left⟩) sized across.1 across.2
      let put := fit.2 (give across.1 (Tree.top fit.1).extent)
      ([Laid.fromChoice fit.1 put],
        (across, Deui.run (Tree.edits L) left k.2.1, sized, fit.1, put))

theorem fitted_ok (own : L → List (Box M) → Box M) (same : L → L → Bool) (give : Pixels → Extent → Extent)
    (sound : ∀ a b, same a b = true → a = b)
    (again : Tree.Refold (Sized.of own) := .fresh _) : (fitted own same give again).ok := by
  rintro ⟨across, t⟩ ⟨across', es⟩
  have took := Tree.Edit.trimRun_run same sound es t
  have made := Tree.Edit.refoldRun_run (Sized.of own) again (Tree.Edit.trimRun same es t) t
  rw [took] at made
  show ((runs (latest (Laid M N))).apply ((fitted own same give again).df (fittedOf own give across t).2 (across', es)).1
      (fittedOf own give across t).1, ((fitted own same give again).df (fittedOf own give across t).2 (across', es)).2) =
    fittedOf own give across' (Deui.run (Tree.edits L) es t)
  simp only [fitted, fittedOf]
  split
  · next quiet =>
    have none : Tree.Edit.trimRun same es t = [] := List.isEmpty_iff.mp quiet.1
    rw [none] at took
    have stays : t = Deui.run (Tree.edits L) es t := took
    rw [← stays, quiet.2]
    rfl
  · split
    · next still =>
      have hnone : Tree.Edit.trimRun same es t = [] := List.isEmpty_iff.mp still.1
      rw [hnone] at took
      have stays : t = Deui.run (Tree.edits L) es t := took
      rw [← stays]
      have hchose : (Fit.top (none : Option (Hint L M N)) (sizes own t) across'.1 across'.2).1 =
          (Fit.top (none : Option (Hint L M N)) (sizes own t) across.1 across.2).1 := by
        simp only [Fit.top, still.2.1]
      rw [hchose]
      have hput := Put.again_of (Fit.top (none : Option (Hint L M N)) (sizes own t) across.1 across.2).1
        (Put.of (Fit.top (none : Option (Hint L M N)) (sizes own t) across.1 across.2).1
          (give across.1 (Tree.top (Fit.top (none : Option (Hint L M N)) (sizes own t) across.1 across.2).1).extent))
        _ (give across'.1 (Tree.top (Fit.top (none : Option (Hint L M N)) (sizes own t) across.1 across.2).1).extent) rfl
      have hplaced : (Tree.top (Put.of (Fit.top (none : Option (Hint L M N)) (sizes own t) across.1 across.2).1
          (give across.1 (Tree.top (Fit.top (none : Option (Hint L M N)) (sizes own t) across.1 across.2).1).extent))).placed =
          (Tree.top (Put.of (Fit.top (none : Option (Hint L M N)) (sizes own t) across.1 across.2).1
          (give across'.1 (Tree.top (Fit.top (none : Option (Hint L M N)) (sizes own t) across.1 across.2).1).extent))).placed := by
        rw [← hput]
        exact (Put.again_placed _ _ _ still.2.2).symm
      show (_, (across', t, sizes own t, _, _)) = _
      unfold Laid.fromChoice
      rw [hput, hplaced]
      rfl
    · have chose : (Fit.top (none : Option (Hint L M N)) (sizes own t) across.1 across.2).1 =
          Chose.of (sizes own t) (Fit.askedFor (Tree.top (sizes own t)) across.1 across.2).1
            (Fit.askedFor (Tree.top (sizes own t)) across.1 across.2).2 := by
        simp only [Fit.top, Fit.again]; rfl
      have known : Hint.Sound own
          (⟨sizes own t, (Fit.top (none : Option (Hint L M N)) (sizes own t) across.1 across.2).1,
            some (Put.of (Fit.top (none : Option (Hint L M N)) (sizes own t) across.1 across.2).1
              (give across.1 (Tree.top (Fit.top (none : Option (Hint L M N)) (sizes own t) across.1 across.2).1).extent)),
            Tree.Edit.trimRun same es t⟩ : Hint L M N)
          (sizes own (Deui.run (Tree.edits L) es t)) :=
        ⟨t, _, _, rfl, chose, fun p hp => ⟨_, (Option.some.inj hp).symm⟩, by
          show _ = sizes own (Tree.Edit.applyRun (Tree.Edit.trimRun same es t) t)
          rw [Tree.Edit.applyRun_eq, took]⟩
      have sized : Tree.Edit.refoldRun (Sized.of own) again (Tree.Edit.trimRun same es t) t (sizes own t) =
          sizes own (Deui.run (Tree.edits L) es t) := made
      rw [sized, took, Fit.top_of own _ _ known, Fit.top_put]
      rfl

/-- What `fitted` gives from nothing is the tree's boxes, whole, chosen
and placed. -/
theorem fitted_of {own : L → List (Box M) → Box M} (plain : Plain own) (same : L → L → Bool)
    (give : Pixels → Extent → Extent) (room ribbon : Pixels) (t : Tree L)
    (again : Tree.Refold (Sized.of own) := .fresh _) :
    ((fitted own same give again).f ((room, ribbon), t)).1 = Laid.of give own t room ribbon := by
  obtain ⟨r, rb, chose, choice⟩ := Fit.top_whole plain t room ribbon
  show (fittedOf own give (room, ribbon) t).1 = _
  simp only [fittedOf, Laid.fromChoice, Laid.of]
  congr 1
  · rw [chose, Chose.of_full plain, choice]
  · rw [chose, Chose.of_extent plain, choice]
  · rw [chose, Chose.of_extent plain, Put.of_placed plain, choice]
  · rw [Choice.lines_eq, chose, Chose.of_full plain, choice]

end Deui.Boxes
