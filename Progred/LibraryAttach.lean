import Progred.Display
import Progred.GidText

/-! Explicit local library attachment is graph metadata plus a validated
read-only data snapshot. The initial workflow accepts self-contained
static GID libraries only. It never evaluates an imported definition,
follows a dependency file, or silently rewrites an existing root. -/
namespace Progred.LibraryAttach

def pathEntries (d : Document) (key : CellId) : Except String Elements := do
  match d.root.bind (·.field? key) with
  | none => return .nil
  | some (.list items) =>
    unless items.toList.all (fun (_,v) => v.text?.any (!·.isEmpty)) do
      throw "The document's library paths must be nonempty text values."
    return items
  | _ => throw "The document's libraries field must be a list of paths."

def pathsFor (d : Document) (key : CellId) : Except String (List String) := do
  let items ← pathEntries d key
  return items.toList.filterMap (fun (_, v) => v.text?)

def paths (d : Document) : Except String (List String) := do
  return (← pathsFor d Kinds.libraries) ++ (← pathsFor d Kinds.staticLibraries)

def hasStatic (d : Document) : Bool :=
  (d.root.bind (·.field? Kinds.staticLibraries)).isSome

/-- Append exactly one canonical path at a fresh position. Existing
path occurrences and every other root field remain unchanged. Only a
new empty document receives its usual empty notebook root. -/
def appended (d : Document) (path : String) : Except String Document := do
  if path.isEmpty then throw "Choose a library path."
  let items ← pathEntries d Kinds.staticLibraries
  let declared ← paths d
  if declared.contains path then
    throw "That library is already attached."
  let p := Position.between (items.toList.getLast?.map Prod.fst) none
  let next := items.set p trivial (.text path)
  unless next.toList == items.toList ++ [(p,.text path)] do
    throw "Could not allocate a fresh library path occurrence."
  match d.root with
  | none =>
    return {d with root := some (Value.ofKind Kinds.notebook [
      (Kinds.entries, Value.listOf []), (Kinds.staticLibraries, .list next)])}
  | some (.record fields) =>
    return {d with root := some (.record (fields.set Kinds.staticLibraries trivial (.list next)))}
  | _ => throw "Attach a library to a record or notebook, rather than changing the root's shape."

/-- Attachment cannot rewrite a definition or an unrelated root field. -/
theorem appended_cells (d next : Document) (path : String)
    (h : appended d path = .ok next) : next.cells = d.cells := by
  unfold appended at h
  simp only [bind, Except.bind, pure, Except.pure, throw] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · contradiction
      · split at h
        · contradiction
        · split at h
          · split at h
            · cases h; rfl
            · cases h; rfl
            · contradiction
          · contradiction

theorem appended_other_field (d next : Document) (path : String) (fields : Fields (fun _ => True))
    (k : CellId) (ne : k ≠ Kinds.staticLibraries) (root : d.root = some (.record fields))
    (h : appended d path = .ok next) :
    next.root.bind (·.field? k) = fields.get? k := by
  unfold appended at h
  simp only [bind, Except.bind, pure, Except.pure, throw] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · contradiction
      · split at h
        · contradiction
        · split at h
          · rw [root] at h
            cases h
            simpa [Value.field?] using Ordered.get?_set_other fields Kinds.staticLibraries trivial _ k ne
          · contradiction

/-- Source kinds that the current evaluator understands as executable
expressions or declarations. An explicitly attached library starts as
data, not as a trusted source/module. -/
def executableKind (k : CellId) : Bool :=
  [Kinds.call, Kinds.lambda, Kinds.let_, Kinds.evaluation,
   Kinds.leanFunction, Kinds.async, Kinds.valueWrapper].contains k

mutual
def staticData : Value → Bool
  | .cell _ | .blob _ => true
  | .list items => staticItems items
  | .record fields =>
    let k := (Value.record fields).kind?
    !k.any executableKind &&
      !(k == some Kinds.def_ && (fields.get? Kinds.projectionProfile).isSome) &&
      !(k == some Kinds.portableLibraryDescriptor || k == some Kinds.portableLibraryRef ||
        (fields.get? Kinds.portableLibraries).isSome || (fields.get? Kinds.portableLibraryRoot).isSome) &&
      staticFields (k == some Kinds.def_) fields

def staticItems {allows : Position → Prop} : Items allows → Bool
  | .nil => true
  | .cons _ _ value rest => staticData value && staticItems rest

/-- Only a definition's projection slot may contain layout call syntax;
it must decode to a complete static layout with no pending layer jobs.
Every other field is recursively ordinary non-executable data. -/
def staticFields (definition : Bool) {allows : CellId → Prop} : Fields allows → Bool
  | .nil => true
  | .cons key _ value rest =>
    (if definition && key == Kinds.projection then (Node.read value).isSome else staticData value) &&
      staticFields definition rest
end

/-- The executable-call exception is restricted to layout syntax that
has passed the same no-pending-jobs guard used for returned layouts. -/
theorem static_projection_mem {allows : CellId → Prop} (fields : Fields allows)
    (v : Value) (h : staticFields true fields = true)
    (mem : (Kinds.projection,v) ∈ fields.toList) :
    (Node.read v).isSome = true := by
  induction fields with
  | nil => simp [Ordered.toList] at mem
  | cons key _ value rest ih =>
    simp only [staticFields, Bool.and_eq_true] at h
    simp only [Ordered.toList, List.mem_cons] at mem
    rcases mem with same | more
    · cases same
      simpa using h.1
    · exact ih h.2 more

theorem static_layout_no_requests (v : Value) (n : Node)
    (h : Node.read v = some n) : n.requests = [] := by
  cases found : Node.readProjection v with
  | none => simp [Node.read, found] at h
  | some layout =>
    simp [Node.read, found, guard] at h
    split at h
    · rename_i empty
      cases h
      simpa using empty
    · contradiction

/-- Validate precisely the definitions made available by the library,
not the unused notebook instances stored in the file. Reject all file
dependency edges in this first safe workflow; arbitrary internal graph
references are still ordinary cell identities and may be cyclic. -/
def validate (d : Document) : Except String Library := do
  if LeanData.compilerGraphMarked d then
    throw "An authoritative Lean source graph is not a static GID library."
  if d.root.any (fun root => root.kind? == some Kinds.portableLibraryDescriptor ||
      root.kind? == some Kinds.portableLibraryRef ||
      (root.field? Kinds.portableLibraries).isSome || (root.field? Kinds.portableLibraryRoot).isSome) then
    throw "A portable library descriptor or reference is not a static GID library."
  let dependencies ← paths d
  unless dependencies.isEmpty do
    throw "Attach a self-contained library; nested library paths are not loaded."
  let cells := Library.ofDocument d
  if cells.isEmpty then throw "This GID has no reusable cell definitions."
  let known := (cells ++ Builtin.library).foldl (fun ids e => ids.insert e.1) ({} : Std.TreeSet CellId)
  for (id,value) in cells do
    if value.kind? == some Kinds.def_ && (value.field? Kinds.projectionProfile).isSome then
      throw "Portable projection profiles cannot be attached as static GID definitions."
    unless staticData value do
      throw s!"Library definition {d.shown Builtin.library id} contains executable or computed projection source. Attach static GID definitions only."
    for used in GidText.mentions value do
      unless known.contains used do
        throw s!"Library definition {d.shown Builtin.library id} has an unresolved cell {used.short}. Attach a self-contained GID."
  return cells

/-- A cache snapshot cannot shadow local definitions, session definitions,
other attached definitions, or a registered builtin. The same spelling
with a different ID remains independent. -/
def disjoint (d : Document) (others : Library) (incoming : Library) : Except String Unit := do
  let used := (others ++ Builtin.library).foldl (fun ids e => ids.insert e.1)
    ({} : Std.TreeSet CellId)
  for (id, _) in incoming do
    if (d.definition? id).isSome || used.contains id then
      throw s!"Library cell identity {id.short} is already defined. Existing definitions were not replaced."

end Progred.LibraryAttach
