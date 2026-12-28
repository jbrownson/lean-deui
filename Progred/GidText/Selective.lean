import Progred.GidText

/-! Compact GID with a small deterministic set of frequently used references.
    There is no new syntax or schema: all emitted names are ordinary local
    binders; less frequent references retain their complete cell IDs. -/
namespace Progred.GidText
open Progred

private abbrev Counts := Std.HashMap CellId Nat
private def bump (counts : Counts) (c : CellId) : Counts :=
  counts.insert c (counts.getD c 0 + 1)

-- Count only actual written references. Quoted text is a terminal of the
-- existing writer, not the text record's implicit kind/fields.
mutual
private def countValue (counts : Counts) : Value → Counts
  | .cell c => bump counts c
  | .blob _ => counts
  | .list items => countItems counts items
  | .record fields =>
    if (quoted? (.record fields)).isSome then counts else countFields counts fields
private def countItems (counts : Counts) {allows : Position → Prop} : Items allows → Counts
  | .nil => counts
  | .cons _ _ v rest => countItems (countValue counts v) rest
private def countFields (counts : Counts) {allows : CellId → Prop} : Fields allows → Counts
  | .nil => counts
  | .cons c _ v rest => countFields (countValue (bump counts c) v) rest
end

/-- Frequency table is one scan, with expected constant-time increments;
    sorting only repeated entries costs O(k log k), no repeated pairwise
    deduplication or searching all existing binder labels. -/
def frequencies (d : Document) : List (CellId × Nat) :=
  let initial := (d.root.map (countValue {})).getD {}
  let counts := d.cells.toList.foldl (fun c (id,v) => countValue (bump c id) v) initial
  (counts.toList.filter (·.2 ≥ 3)).mergeSort (fun a b =>
    a.2 > b.2 || (a.2 == b.2 && (compare a.1 b.1).isLE))

/-- A bounded table keeps the unchanged reader/writer's linear binder
    lookups cheap. The frequency rank chooses membership and writer lookup
    order, never the name: aliases use the cell's stable ID suffix, so another
    frequent cell crossing its rank does not rename its occurrences. -/
def maxAliases : Nat := 64

private def suffixName (c : CellId) (digits : Nat) : String :=
  "r" ++ (c.hex.drop (32-digits)).toString

private def stableName? (ids : List CellId) (c : CellId) : Option String :=
  let unique (n : Nat) := !ids.any (fun other => other != c && suffixName other n == suffixName c n)
  if unique 5 then some (suffixName c 5)
  else if unique 10 then some (suffixName c 10)
  -- Only actual collisions extend a name. A remaining collision stays
  -- a normal full ID; no arbitrary rank name or oversized alias.
  else none

def aliases (d : Document) (limit : Nat) : List (CellId × String) :=
  let ids := ((frequencies d).take (min limit maxAliases)).map Prod.fst
  let table := ids.filterMap fun c => (stableName? ids c).map fun n => (c,n)
  if usable table then table else []

theorem aliases_usable (d : Document) (limit : Nat) : usable (aliases d limit) = true := by
  unfold aliases
  simp only
  split
  · assumption
  · rfl

/-- The cap remains a benchmark/policy parameter, not a file-format option. -/
def writeSelective (d : Document) (limit : Nat) : String :=
  writeCompactWithNames d (aliases d limit)

/-- Lossless for every document, all alias limits and arbitrary outside
    name bindings, using precisely the same checked GID tree law. -/
theorem load_writeSelective (d : Document) (limit : Nat) (others : List (String × CellId)) :
    load others (writeSelective d limit) = .ok d :=
  load_writeCompactWithNames d _ (aliases_usable d limit) others

theorem writeSelective_no_null (d : Document) (limit : Nat) :
    '\x00' ∉ (writeSelective d limit).toList :=
  writeCompactWithNames_no_null d _ (aliases_usable d limit)

/-- Twelve aliases cover the common hot schema keys across the measured
    authoritative modules. Stable suffix names avoid rank-induced Git
    churn; all remaining long-tail IDs retain their hex spelling. -/
def writeCompactSelective (d : Document) : String := writeSelective d 12

theorem load_writeCompactSelective (d : Document) (others : List (String × CellId)) :
    load others (writeCompactSelective d) = .ok d := load_writeSelective d 12 others

theorem writeCompactSelective_no_null (d : Document) : '\x00' ∉ (writeCompactSelective d).toList :=
  writeSelective_no_null d 12

end Progred.GidText
