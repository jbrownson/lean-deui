import Progred.Writes
import Init.Data.List.Nat.InsertIdx

/-! Reorder an ordinary list occurrence without swapping the values at
existing addresses. Only the moved occurrence receives a new fractional
position; equal values and shared references are not used as identity. -/
namespace Progred.ListReorder

/-- Removing the selected occurrence first makes both directions expressible
as an adjacent insertion index in the remaining list. -/
def destination (index : Nat) (later : Bool) : Nat :=
  if later then index + 1 else index - 1

abbrev hasNeighbor (length index : Nat) (later : Bool) : Prop :=
  if later then index + 1 < length else 0 < index

/-- This result carries the checked structural postcondition. The rest of
the editor need not infer the identity of an occurrence from its value. -/
structure Move (old : Elements) (previous : Position) (later : Bool) where
  index : Nat
  value : Value
  source : old.toList[index]? = some (previous, value)
  adjacent : hasNeighbor old.toList.length index later
  position : Position
  fresh : position ∉ old.toList.map Prod.fst
  entries : Elements
  order : entries.toList =
    (old.toList.eraseIdx index).insertIdx (destination index later) (position, value)

/-- Allocate strictly between the neighbors after removal, validate the
new ordered entries, and reject rather than overwriting any position.
No rebalance, renumbering, copied cell definition or value-based search. -/
def move? (old : Elements) (previous : Position) (later : Bool) : Option (Move old previous later) := do
  let index ← old.indexOf? previous
  let (_, value) ← old.nth? index
  let before := old.toList
  if source : before[index]? = some (previous, value) then
    if adjacent : hasNeighbor before.length index later then
      let remaining := before.eraseIdx index
      let at_ := destination index later
      let low := if at_ == 0 then none else remaining[at_ - 1]?.map Prod.fst
      let high := remaining[at_]?.map Prod.fst
      let position := Position.between low high
      if fresh : position ∉ before.map Prod.fst then
        let next := (old.erase (fun _ _ _ _ => trivial) previous).set position trivial value
        if order : next.toList = remaining.insertIdx at_ (position, value) then
          some ⟨index, value, source, adjacent, position, fresh, next, order⟩
        else none
      else none
    else none
  else none

/-- The destination is a real insertion place, including the end. -/
theorem Move.destination_valid {old : Elements} {previous : Position} {later : Bool}
    (move : Move old previous later) :
    destination move.index later ≤ (old.toList.eraseIdx move.index).length := by
  have hi := (List.getElem?_eq_some_iff.mp move.source).1
  have ha := move.adjacent
  rw [List.length_eraseIdx_of_lt hi]
  cases later <;> simp [destination, hasNeighbor] at * <;> omega

/-- Every old occurrence except the selected one retains the exact
(position, value) pair, even if a different occurrence has the same value. -/
theorem Move.keeps_other {old : Elements} {previous : Position} {later : Bool}
    (move : Move old previous later) (entry : Position × Value)
    (h : entry ∈ old.toList) (other : entry.1 ≠ previous) :
    entry ∈ move.entries.toList := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
  have different : i ≠ move.index := by
    intro eq
    subst i
    rw [move.source] at hi
    exact other (congrArg Prod.fst (Option.some.inj hi).symm)
  have kept := List.mem_eraseIdx_iff_getElem?.mpr ⟨i, different, hi⟩
  rw [move.order]
  exact (List.mem_insertIdx move.destination_valid).mpr (Or.inr kept)

/-- Removing the moved item from the result recovers the unchanged
ordered remainder, not just the same set of positions. -/
theorem Move.untouched_order {old : Elements} {previous : Position} {later : Bool}
    (move : Move old previous later) :
    move.entries.toList.eraseIdx (destination move.index later) = old.toList.eraseIdx move.index := by
  rw [move.order, List.eraseIdx_insertIdx_self]

/-- There is still exactly one occurrence for every old occurrence.
Only its place in the ordering can change. -/
theorem Move.same_length {old : Elements} {previous : Position} {later : Bool}
    (move : Move old previous later) :
    move.entries.toList.length = old.toList.length := by
  have hi := (List.getElem?_eq_some_iff.mp move.source).1
  rw [move.order, List.length_insertIdx_of_le_length move.destination_valid,
    List.length_eraseIdx_of_lt hi]
  omega

/-- The moved value occupies the adjacent destination; the new position
is not any old address. -/
theorem Move.at_destination {old : Elements} {previous : Position} {later : Bool}
    (move : Move old previous later) :
    move.entries.toList[destination move.index later]? = some (move.position, move.value) ∧
    move.position ∉ old.toList.map Prod.fst := by
  constructor
  · rw [move.order, List.getElem?_insertIdx_self]
    simp [move.destination_valid]
  · exact move.fresh

/-- A path step denotes the moved occurrence only where its prefix leads
to the list's actual storage. The same Position in another list is unrelated. -/
def stepAt (doc : Document) (holder : Location) (previous : Position) (path : Path)
    (s : Step × Nat) : Bool :=
  s.1 == .element previous && doc.location? (path.take s.2) == some holder

def touches (doc : Document) (holder : Location) (previous : Position) (path : Path) : Bool :=
  path.zipIdx.any (stepAt doc holder previous path)

/-- Readdress every passage through the moved occurrence, including a
different reference to the same list. Prefixes are read in the old graph,
so changing an earlier step cannot change the interpretation of later ones. -/
def readdress (doc : Document) (holder : Location) (previous to : Position) (path : Path) : Path :=
  path.zipIdx.map fun s => if stepAt doc holder previous path s then .element to else s.1

/-- Paths that did not refer to the moved occurrence keep their spelling,
including paths into unrelated lists having an identical fractional key. -/
theorem readdress_unaffected (doc : Document) (holder : Location) (previous to : Position)
    (path : Path) (h : touches doc holder previous path = false) :
    readdress doc holder previous to path = path := by
  have none := List.any_eq_false.mp h
  unfold readdress
  calc
    _ = path.zipIdx.map Prod.fst := List.map_congr_left fun s hs => by
      simp [none s hs]
    _ = path := List.zipIdx_map_fst 0 path

/-- A fold follows the moved occurrence. Drop stale overrides for the
fresh address and leave all unrelated overrides in their relative order. -/
def moveFolds (doc : Document) (holder : Location) (previous to : Position)
    (folds : List (Path × Bool)) : List (Path × Bool) :=
  let affected := folds.filter fun f => touches doc holder previous f.1
  let rest := folds.filter fun f => !touches doc holder previous f.1 && !touches doc holder to f.1
  affected.map (fun (path, closed) => (readdress doc holder previous to path, closed)) ++ rest

end Progred.ListReorder
