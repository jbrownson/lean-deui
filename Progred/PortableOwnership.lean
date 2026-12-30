import Progred.GidText
import Progred.Builtin
import Std.Data.TreeSet

/-! Exact local portable-source ownership and the common ordinary
compiler resolution guard. This is a source-only prerequisite for the
local profile; it does not attach or execute a portable library.
Existing unmarked ordinary graphs are trusted local code, not a new
untrusted-document parser or sandbox. -/

namespace Progred.PortableOwnership

/-- Only an actual definition's explicit field declares a profile.
An unknown/malformed field is still a declaration, not absence. -/
def profile? (v : Value) : Option Value :=
  if v.kind? == some Kinds.def_ then v.field? Kinds.projectionProfile else none

def supported (profile : Value) : Bool :=
  profile == .cell Kinds.portableProjectionV1

/-- Exact local source data, including raw ownership even if the proposed
projection is invalid or cannot be decoded. No ambient library values
are inserted into this source graph. -/
structure Snapshot where
  private mk ::
  kind : CellId
  profile : Value
  source : Document
  problem : Option String

/-- Paired with the immutable graph/library view actually classified.
Only this module constructs the protection set. A global error has no
partially accepted source; all native lookup and expression discovery
must refuse until a new complete snapshot can be classified. -/
structure Scope where
  private mk ::
  private doc : Document
  private lib : Library
  private owned : Std.TreeSet CellId
  snapshots : List Snapshot
  problem : Option String

def Scope.document (s : Scope) : Document := s.doc

def Scope.library (s : Scope) : Library := s.lib

def Scope.owns (s : Scope) (id : CellId) : Bool := s.owned.contains id

def Scope.snapshot? (s : Scope) (id : CellId) : Option Snapshot :=
  s.snapshots.find? (fun x => x.kind == id)

def Scope.hasProfiles (s : Scope) : Bool :=
  s.problem.isSome || !s.snapshots.isEmpty

/-- The exact normal resolution order, but no semantic lookup into
protected local source. Passive field labels are handled by the caller
as identities, not passed here as executable cell lookups. -/
def Scope.nativeLookup (s : Scope) (id : CellId) : Except String (Option Value) := do
  if let some reason := s.problem then throw reason
  if s.owns id then throw s!"Native execution cannot resolve portable-owned cell {id.short}"
  return s.doc.lookup? s.lib id

private abbrev Budget := StateT Nat (Except String)

/-- The bounded raw walk charges bytes and entries before mentions or
list conversion; GidText.mentions is still the actual identity-edge
definition. Depth/count caps here bound portable source closure work,
not ordinary legacy GID parsing. A malformed inline marker encountered
within that closure is globally refused, never ignored. -/
private inductive Pending where
  | value (depth : Nat) (top : Bool) (v : Value)
  | fields {allows : CellId → Prop} (depth : Nat) (v : Fields allows)
  | items {allows : Position → Prop} (depth : Nat) (v : Items allows)
  | bytes (v : List UInt8)

private def scan : Nat → List Pending → Except String Nat
  | left, [] => .ok left
  | 0, _ :: _ => .error "Portable source ownership budget exhausted"
  | left+1, next :: rest =>
    match next with
    | .value 0 _ _ => .error "Portable source ownership depth exhausted"
    | .value (d+1) top v =>
      if !top && (profile? v).isSome then
        .error "An inline portable profile is not an actual kind definition"
      else
        match v with
        | .cell _ => scan left rest
        | .blob bytes => scan left (.bytes bytes :: rest)
        | .list xs => scan left (.items d xs :: rest)
        | .record fs => scan left (.fields d fs :: rest)
    | .fields d fs =>
      match fs with
      | .nil => scan left rest
      | .cons _ _ v tail => scan left (.value d false v :: .fields d tail :: rest)
    | .items d xs =>
      match xs with
      | .nil => scan left rest
      | .cons p _ v tail => scan left (.bytes p.val :: .value d false v :: .items d tail :: rest)
    | .bytes bs =>
      match bs with
      | [] => scan left rest
      | _ :: tail => scan left (.bytes tail :: rest)

private def spend (n : Nat) : Budget Unit := do
  let left ← get
  unless n ≤ left do throw "Portable source ownership budget exhausted"
  set (left-n)

private def scanValue (v : Value) : Budget Unit := do
  let left ← get
  match scan left [.value 96 true v] with
  | .ok remain =>
    unless remain ≤ left do throw "Portable source ownership budget invariant violated"
    set remain
  | .error e => throw e

private abbrev CellTable := Std.ExtTreeMap CellId Value

/-- Bound the raw reachable source independently of decoding. A cycle is
safe to own even if the portable decoder later rejects recursion. Missing
or borrowed cells are diagnostics, not native permission. -/
private def walk (doc : Document) (external : Std.TreeSet CellId) :
    Nat → List CellId → Std.TreeSet CellId → CellTable → List String →
      Budget (CellTable × List String)
  | _, [], _, cells, issues => pure (cells,issues)
  | 0, _ :: _, _, _, _ => throw "Portable source ownership identity-walk budget exhausted"
  | steps+1, id :: todo, visited, cells, issues => do
    spend 1
    if visited.contains id then
      walk doc external steps todo visited cells issues
    else do
      let visited := visited.insert id
      if let some v := doc.definition? id then
        unless cells.size < 4096 do throw "Portable source ownership cell cap exceeded"
        scanValue v
        walk doc external steps (GidText.mentions v ++ todo) visited (cells.insert id v) issues
      else if Builtin.library.any (fun p => p.1 == id) then
        walk doc external steps todo visited cells issues
      else do
        let reason := if external.contains id then
          s!"Portable source cannot borrow external cell {id.short}"
        else s!"Unresolved portable source cell {id.short}"
        walk doc external steps todo visited cells (reason :: issues)

private def snapshot (doc : Document) (external : Std.TreeSet CellId) (kind : CellId)
    (definition profile : Value) : Budget Snapshot := do
  let (cells,issues) ← walk doc external 100000 [kind] {} {} []
  let problem :=
    if !supported profile then some "Unknown portable projection profile"
    else if (definition.field? Kinds.projection).isNone then some "Portable projection is missing"
    else issues.reverse.head?
  return ⟨kind,profile,{cells},problem⟩

/-- Markers are found on actual definition cells in the local graph.
Legacy/unattributed imported markers are refused globally until the
explicit portable attachment policy exists. A failed bounded closure
returns a complete blocked scope, not partial native permission.
This shallow marker discovery does not claim to inspect every malicious
inline structure in an arbitrary unmarked GID; guardedExpressions
also refuses any malformed inline marker it observes before auto work. -/
private def classifyLocal (doc : Document) (lib : Library) (permitted : Std.TreeSet CellId) : Scope :=
  let blocked (reason : String) : Scope := ⟨doc,lib,{},[],some reason⟩
  if (doc.root.bind profile?).isSome then
    blocked "A portable projection profile must belong to an actual local kind cell"
  else if lib.any (fun (id,v) => (profile? v).isSome && !permitted.contains id) then
    blocked "Portable profiles in legacy libraries are not supported"
  else
    let marks := doc.cells.toList.filterMap fun (id,v) =>
      (profile? v).map fun p => (id,v,p)
    if marks.isEmpty then ⟨doc,lib,{},[],none⟩
    else if marks.length > 8 then blocked "Portable marked kind count exceeds the current host profile"
    else
      let external := lib.foldl (fun ids p => ids.insert p.1) ({} : Std.TreeSet CellId)
      match (marks.mapM (fun (id,v,p) => snapshot doc external id v p)).run 300000 with
      | .error e => blocked e
      | .ok (snapshots,_) =>
        let owned := snapshots.foldl (fun ids source =>
          source.source.cells.toList.foldl (fun ids (id,_) => ids.insert id) ids)
          ({} : Std.TreeSet CellId)
        ⟨doc,lib,owned,snapshots,none⟩

def classify (doc : Document) (lib : Library) : Scope :=
  classifyLocal doc lib {}

/-- Same stored evaluation-expression collection as Display.expressionsIn,
but with two important policy boundaries. The caller omits protected
owners and an inline malformed profile is an error rather than permission
to descend into its source. This ordinary trusted-document traversal is
not a whole-document resource bound. -/
private partial def expressionsInto (found : Array Value) : Value → Except String (Array Value)
  | .cell _ | .blob _ => .ok found
  | .list items => items.toList.foldlM (fun found (_,v) => expressionsInto found v) found
  | v@(.record fields) => do
    if (profile? v).isSome then
      throw "An inline portable projection profile is not an actual kind definition"
    let found := if v.kind? == some Kinds.evaluation then
      match v.field? Kinds.expression with
      | some e => found.push e
      | none => found
    else found
    fields.toList.foldlM (fun found (_,w) => expressionsInto found w) found

/-- Compute once before any ordinary automatic native jobs. Failure
(including an observed malformed inline marker) must stop *all* such
work in that pass, not merely suppress one expression's answer.
The scope owns the exact source snapshot used for collection and lookup. -/
def Scope.guardedExpressions (s : Scope) : Except String (List Value) := do
  if let some e := s.problem then throw e
  let root ← match s.doc.root with
    | none => pure #[]
    | some v => expressionsInto #[] v
  let result ← s.doc.cells.toList.foldlM (fun found (id,v) =>
    if s.owns id then pure found else expressionsInto found v) root
  return result.toList.eraseDups

/-- Candidate record discovery has a separate pass-wide budget in the host.
Raw values are scanned before any matching-kind lookup or record collection.
Repeated occurrences remain ordered, rather than doing uncharged structural
deduplication. The evaluator validates each record before using it. -/
structure RecordBatch where
  records : List Value
  spent : Nat

private def collectRecords (kind : CellId) :
    Nat → List Pending → Array Value → Except String (Array Value × Nat)
  | left, [], found => .ok (found,left)
  | 0, _ :: _, _ => .error "Portable record discovery budget exhausted"
  | left+1, item :: todo, found =>
    match item with
    | .value 0 _ _ => .error "Portable record discovery depth exhausted"
    | .value (d+1) _ v =>
      match v with
      | .cell _ | .blob _ => collectRecords kind left todo found
      | .list xs => collectRecords kind left (.items d xs :: todo) found
      | .record fs =>
        if v.kind? == some kind then
          if found.size ≥ 64 then .error "Portable record count exceeds the current host profile"
          else collectRecords kind left (.fields d fs :: todo) (found.push v)
        else collectRecords kind left (.fields d fs :: todo) found
    | .fields d fs =>
      match fs with
      | .nil => collectRecords kind left todo found
      | .cons _ _ v tail => collectRecords kind left (.value d false v :: .fields d tail :: todo) found
    | .items d xs =>
      match xs with
      | .nil => collectRecords kind left todo found
      | .cons _ _ v tail => collectRecords kind left (.value d false v :: .items d tail :: todo) found
    | .bytes _ => collectRecords kind left todo found

def Scope.records (s : Scope) (kind : CellId) (budget : Nat) : Except String RecordBatch := do
  if let some e := s.problem then throw e
  unless (s.snapshot? kind).isSome do throw "No portable source snapshot"
  unless budget ≤ 150000 && s.doc.cells.size < budget do
    throw "Portable record discovery cell/work bound exceeded"
  let one (state : Array Value × Nat) (v : Value) : Except String (Array Value × Nat) := do
    let left ← scan state.2 [.value 96 true v]
    collectRecords kind left [.value 96 true v] state.1
  let start ← match s.doc.root with
    | none => pure (#[],budget-s.doc.cells.size)
    | some v => one (#[],budget-s.doc.cells.size) v
  let (records,left) ← s.doc.cells.toList.foldlM (fun state (_,v) => one state v) start
  return ⟨records.toList,budget-left⟩

/-! Exact ordinary portable library descriptors and bounded raw capsules.
The capsule is an ownership certificate, not compiler permission or a
promise that a projection has a supported type. The host typed intake
checks a Plan before installation, and use checks again. -/

def descriptor (seed : CellId) : Value :=
  Value.ofKind Kinds.portableLibraryDescriptor [
    (Kinds.projectionProfile,.cell Kinds.portableProjectionV1),
    (Kinds.portableLibraryRoot,.cell seed)]

/-- Detect the reserved envelope even if its version or shape is wrong.
Legacy readers must not treat a renamed descriptor as ordinary code. -/
def hasDescriptor (d : Document) : Bool :=
  d.root.any fun root =>
    root.kind? == some Kinds.portableLibraryDescriptor ||
    (root.field? Kinds.portableLibraryRoot).isSome

def descriptorSeed (d : Document) : Except String CellId := do
  let some root := d.root | throw "Portable library descriptor root is missing"
  let some (.cell seed) := root.field? Kinds.portableLibraryRoot |
    throw "Portable library root must be an exact cell identity"
  unless root == descriptor seed do
    throw "Unknown, nested or malformed portable library descriptor"
  return seed

/-- Raw document work is bounded before any exact closure walk. The
input parser separately bounds actual bytes, tokens and syntax depth
before materializing a document. This is not a general RSS bound. -/
def checkRawDocument (d : Document) : Except String Nat := do
  unless d.cells.size ≤ 4096 do throw "Portable library document cell bound exceeded"
  let action : Budget Unit := do
    if let some root := d.root then scanValue root
    for (_,v) in d.cells.toList do
      spend 1
      scanValue v
  let (_,left) ← action.run 300000
  unless left ≤ 300000 do throw "Portable library raw budget invariant violated"
  return 300000-left

/-- Private exact immutable raw source. No graph field, native lowering,
ambient library or arbitrary caller can supply its constructor. -/
structure OwnedLibrary where
  private mk ::
  private seed : CellId
  private definitions : Library
  deriving DecidableEq

def OwnedLibrary.kind (s : OwnedLibrary) : CellId := s.seed

def OwnedLibrary.cells (s : OwnedLibrary) : Library := s.definitions

def OwnedLibrary.source (s : OwnedLibrary) : Document :=
  {cells := s.definitions.foldl (fun cells (id,value) => cells.insert id value)
    ({} : Std.ExtTreeMap CellId Value)}

private def ownedExact (seed : CellId) (all reached : Library) : Except String OwnedLibrary :=
  if all = reached then .ok ⟨seed,all⟩
  else .error "Portable library must contain exactly the selected kind's complete reachable closure"

private theorem ownedExact_cells (seed : CellId) (all reached : Library) (owned : OwnedLibrary)
    (h : ownedExact seed all reached = .ok owned) :
    owned.kind = seed ∧ owned.cells = all ∧ all = reached := by
  unfold ownedExact at h
  split at h
  · rename_i same
    cases h
    exact ⟨rfl,rfl,same⟩
  · contradiction

mutual
private def librarySourceData : Value → Bool
  | .cell _ | .blob _ => true
  | .list xs => librarySourceItems xs
  | .record fields =>
    let k := (Value.record fields).kind?
    !(k == some Kinds.portableLibraryDescriptor || k == some Kinds.portableLibraryRef ||
      (fields.get? Kinds.portableLibraryRoot).isSome ||
      (fields.get? Kinds.portableLibraries).isSome ||
      (fields.get? Kinds.libraries).isSome || (fields.get? Kinds.staticLibraries).isSome ||
      (k != some Kinds.def_ && (fields.get? Kinds.projectionProfile).isSome)) &&
      librarySourceFields fields

private def librarySourceItems {allows : Position → Prop} : Items allows → Bool
  | .nil => true
  | .cons _ _ v rest => librarySourceData v && librarySourceItems rest

private def librarySourceFields {allows : CellId → Prop} : Fields allows → Bool
  | .nil => true
  | .cons _ _ v rest => librarySourceData v && librarySourceFields rest
end

/-- A source capsule accepts one marked actual root kind and exactly
its local raw closure. An extra dormant definition, nested descriptor,
unknown profile, unresolved reference or builtin collision is not
permission. Typed acceptance belongs to the separate portable intake. -/
def certifyDescriptor (d : Document) : Except String OwnedLibrary := do
  let seed ← descriptorSeed d
  let _ ← checkRawDocument d
  let all := Library.ofDocument d
  let reserved := Builtin.library.foldl (fun ids entry => ids.insert entry.1)
    ({} : Std.TreeSet CellId)
  for (id,v) in all do
    if reserved.contains id then throw s!"Portable library cell {id.short} collides with a builtin"
    unless librarySourceData v do
      throw "Nested portable library descriptor, reference or dependency is not source data"
  let scope := classify d Builtin.library
  if let some e := scope.problem then throw e
  unless scope.snapshots.length == 1 do throw "Portable library requires one actual marked kind"
  let some source := scope.snapshot? seed |
    throw "Portable library root is not the marked kind"
  if let some e := source.problem then throw e
  ownedExact seed all (Library.ofDocument source.source)

/-- The persisted reference describes a source's identity, not permission
to run native code. Only the validated host binding below supplies source. -/
structure Reference where
  path : String
  kind : CellId
  deriving DecidableEq

def Reference.value (r : Reference) : Value :=
  Value.ofKind Kinds.portableLibraryRef [
    (Kinds.portableLibraryPath,.text r.path),
    (Kinds.portableLibraryRoot,.cell r.kind),
    (Kinds.projectionProfile,.cell Kinds.portableProjectionV1)]

def isPortablePath (path : String) : Bool := path.endsWith ".portable.gid"

def Reference.read (v : Value) : Except String Reference := do
  let some path := (v.field? Kinds.portableLibraryPath).bind Value.text? |
    throw "Portable library path must be exact nonempty text"
  let some (.cell kind) := v.field? Kinds.portableLibraryRoot |
    throw "Portable library reference must name an exact root kind"
  let ref : Reference := ⟨path,kind⟩
  unless !path.isEmpty && !path.contains '\x00' && path.utf8ByteSize ≤ 4096 && isPortablePath path && v == ref.value do
    throw "Unknown or malformed portable library reference"
  return ref

def hasReferences (d : Document) : Bool :=
  (d.root.bind (·.field? Kinds.portableLibraries)).isSome

private def referenceItems (d : Document) : Except String Elements :=
  match d.root.bind (·.field? Kinds.portableLibraries) with
  | none => .ok .nil
  | some (.list items) => .ok items
  | _ => .error "Portable library references must be a list"

private def readReferences {allows : Position → Prop} : Nat → Items allows → Except String (List Reference)
  | _, .nil => .ok []
  | 0, .cons .. => .error "Portable library reference count exceeds host limit"
  | left+1, .cons _ _ v rest => do
    let ref ← Reference.read v
    return ref :: (← readReferences left rest)

def references (d : Document) : Except String (List Reference) := do
  let items ← referenceItems d
  let refs ← readReferences 8 items
  unless (refs.map (·.path)).eraseDups.length == refs.length &&
      (refs.map (·.kind)).eraseDups.length == refs.length do
    throw "Duplicate portable library path or root identity"
  return refs

def appendReference (d : Document) (ref : Reference) : Except String Document := do
  let _ ← Reference.read ref.value
  let refs ← references d
  unless refs.length < 8 &&
      !refs.any (fun old => old.path == ref.path || old.kind == ref.kind) do
    throw "Portable library is already attached or the host limit is reached"
  let items ← referenceItems d
  let p := Position.between (items.toList.getLast?.map Prod.fst) none
  let next := items.set p trivial ref.value
  unless next.toList == items.toList ++ [(p,ref.value)] do
    throw "Could not allocate a fresh portable library reference"
  match d.root with
  | none =>
    return {d with root := some (Value.ofKind Kinds.notebook [
      (Kinds.entries,Value.listOf []), (Kinds.portableLibraries,.list next)])}
  | some (.record fs) =>
    return {d with root := some (.record (fs.set Kinds.portableLibraries trivial (.list next)))}
  | _ => throw "Attach a library to a record or notebook"

structure Binding where
  private mk ::
  private ref : Reference
  private capsule : OwnedLibrary
  deriving DecidableEq

def Binding.reference (b : Binding) : Reference := b.ref
def Binding.source (b : Binding) : OwnedLibrary := b.capsule

def bindSource (ref : Reference) (source : OwnedLibrary) : Except String Binding := do
  let _ ← Reference.read ref.value
  unless ref.kind == source.kind do throw "Portable library root identity changed"
  return ⟨ref,source⟩

/-- The immutable accepted capsules must match the exact current flattened
library, with each owned id present once, never shadowed by a local cell
or another library. A renamed/edited persisted reference cannot create
host provenance. Unmatched legacy markers still block all native work. -/
def classifyWithSources (doc : Document) (lib : Library) (bindings : List Binding) : Scope := Id.run do
  let blocked (reason : String) : Scope := ⟨doc,lib,{},[],some reason⟩
  let refs ← match references doc with
    | .error e => return blocked e
    | .ok xs => pure xs
  unless refs == bindings.map Binding.reference do
    return blocked "Portable library references changed; reload the exact sources first"
  if bindings.isEmpty then return classify doc lib
  let mut permitted : Std.TreeSet CellId := {}
  let mut cells : CellTable := {}
  let mut sourceSnaps : List Snapshot := []
  for b in bindings do
    let source := b.source
    if permitted.contains source.kind then return blocked "Duplicate portable root ownership"
    permitted := permitted.insert source.kind
    for (id,v) in source.cells do
      if cells.size ≥ 8192 || (cells[id]?).isSome || (doc.definition? id).isSome then
        return blocked "Portable library identity collision or total source cell cap exceeded"
      cells := cells.insert id v
    sourceSnaps := ⟨source.kind,.cell Kinds.portableProjectionV1,source.source,none⟩ :: sourceSnaps
  let mut seen : Std.TreeSet CellId := {}
  for (id,v) in lib do
    if let some expected := cells[id]? then
      if seen.contains id || v != expected then
        return blocked "Portable library provenance differs from the exact installed source"
      seen := seen.insert id
  unless seen.size == cells.size do return blocked "Portable library source cell is missing"
  let localScope := classifyLocal doc lib permitted
  if let some e := localScope.problem then return blocked e
  if localScope.snapshots.length + sourceSnaps.length > 8 then
    return blocked "Portable marked kind count exceeds the current host profile"
  let owned := cells.toList.foldl (fun ids (id,_) => ids.insert id) localScope.owned
  return ⟨doc,lib,owned,localScope.snapshots ++ sourceSnaps.reverse,none⟩

end Progred.PortableOwnership
