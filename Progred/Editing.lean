import Progred.Reference
import Progred.GidText
import Progred.GraphClosure
import Progred.StaticLibrary
import Progred.KindAuthoring
import Progred.ProjectionStarter
import Progred.ListReorder
import Deui.App
import Deui.Breaks

/-!
Editing: what keys, typing and clicks do to the model. A place with no
value takes what's typed as a query, answered by offers: a number or text
the query reads as, a list, a record or a new cell, a new record of a kind,
or a cell by name. A value drawn as a line (text, a number, a name) is typed
in place. Enter adds a peer, Tab goes to the next place a value can go,
Backspace leaves a hole and then removes it.
-/

namespace Progred.Model

open Progred

/-- What the picker does with a matching name. A definition reference
and a record made from it share a spelling but have distinct actions. -/
inductive OfferAction where
  | insert
  | create
  | construct (kind : CellId)
  | call (function : CellId)
  | field
  | namedCell
  | definition
  deriving DecidableEq, BEq

/-- One way to fill the place being typed into. -/
structure Offer where
  text : String
  detail : String := ""
  action : OfferAction := .insert
  reference : Option CellId := none
  /-- The model with the offer taken at the selection. -/
  take : Model → Model

def Offer.isNew (o : Offer) : Bool :=
  o.action matches .create | .construct _ | .namedCell

/-- Keep the query separate from what surrounds it on screen. The same
prefix positions the underline in the shaped label. -/
def Offer.labelPrefix (o : Offer) : String :=
  match o.action with
  | .create | .construct _ => "new "
  | .namedCell => "new cell “"
  | _ => ""

def Offer.label (o : Offer) : String :=
  o.labelPrefix ++ o.text ++ (if o.action == .namedCell then "”" else "")

def picker (text : String := "") : Editing := .query (.of text)

/-- The model with a selection, and with folds: changes the view reads. -/
def selecting (m : Model) (s : Option Selection) : Model := m.change (.select s)

def folding (m : Model) (fs : List (Path × Bool)) : Model :=
  let folds := if m.onRight then { m.folds with right := fs } else { m.folds with left := fs }
  m.change (.folds folds)

theorem folding_current (m : Model) (fs : List (Path × Bool)) : (m.folding fs).paneFolds = fs := by
  let folds := if m.onRight then { m.folds with right := fs } else { m.folds with left := fs }
  change (if m.onRight then folds.right else folds.left) = fs
  unfold folds
  cases m.onRight <;> rfl

/-- The model resting on the value at a path. -/
def rest (m : Model) (path : Path) : Model :=
  { m.selecting (some { path }) with typingRun := false }

/-- The model with a hole open at a path, to be typed into. -/
def openAt (m : Model) (path : Path) (stage : Stage := .pending) (text : String := "")
    (label : Option String := none) (insertedBefore := false) : Model :=
  let anchor := if stage == .pending then m.anchorFor path else none
  let newLabel := if stage == .pending then label <|> m.selection.bind (·.labelAt path) else none
  { m.selecting (some { path, stage, editing := some (picker text), anchor, newLabel, insertedBefore }) with typingRun := false }

/-- Accepting a fresh label only opens the value slot. -/
def beginField (m : Model) (path : Path) (name : String) : Model :=
  m.withFresh fun id m =>
  m.openAt (path ++ [.key id]) (label := some name)

/-- A label definition is part of the write that supplies its first value. -/
def labelWrites (m : Model) (path : Path) : List Write :=
  match path.getLast? with
  | some (.key k) =>
    match m.selection.bind (·.labelAt path) with
    | some name => if m.doc.cells.contains k then [] else [.define k (Builtin.named name)]
    | none => []
  | _ => []

/-- The fields a kind's records show. -/
def fieldsOf (m : Model) (k : CellId) : List CellId :=
  match (m.doc.lookup? m.library k).bind (·.field? Kinds.fields) with
  | some (.list items) => items.toList.filterMap fun (_, v) => match v with | .cell c => some c | _ => none
  | _ => []

/-- A call's function's parameters. -/
def paramsOf (m : Model) (v : Value) : List CellId :=
  match v.field? Kinds.function with
  | some (.cell c) =>
    Derived.cellsOf ((m.doc.lookup? m.library c).bind (·.field? Kinds.params))
  | _ => []

/-- The fields a record has places for: its kind's, and a call's
parameters. -/
def places (m : Model) (v : Value) : List CellId :=
  match v.kind? with
  | some k => if k == Kinds.call then [Kinds.function] ++ paramsOf m v else fieldsOf m k
  | none => []

/-- On a directly readable authored layout, enter the visible parts
first rather than the schema's independent declaration order. A computed
projection needs the actual instance's answer; while that is unavailable,
and for plain/raw or hidden projections, keep the ordinary order. -/
def entryPlaces (m : Model) (v : Value) : List CellId :=
  let fields := m.places v
  if !m.preset.projected then fields
  else (do
    let kind ← v.kind?
    guard (!m.preset.hiddenKinds.contains kind)
    let look := m.doc.lookup? m.library
    let projection ← declaredProjection look kind
    let source := match projection with
      | .cell c => (look c).getD projection
      | _ => projection
    let layout ← Node.readProjection source
    return KindAuthoring.preferParts fields layout.fieldKeys).getD fields

/-- After a value is written at a path, where the selection goes: into its
first empty place, if it has one, else resting on it. Bounded by `fuel`
so a cyclic cell definition never loops. -/
def settle (m : Model) (path : Path) (fuel : Nat := 32) : Model :=
  match fuel with
  | 0 => m.rest path
  | fuel + 1 =>
    match m.at? path with
    | some (.cell c) =>
      if (m.doc.definition? c).isSome then settle (m.folding ((path, false) :: m.paneFolds)) (path ++ [.follow]) fuel
      else m.rest path
    | some (.list .nil) => m.openAt (path ++ [.element (Position.between none none)])
    | some v@(.record fields) =>
      match v.kind? with
      | some _ =>
        match (entryPlaces m v).find? fun l => (v.field? l).isNone with
        | some l => m.openAt (path ++ [.key l])
        | none =>
          -- A place that's there but empty: a list to fill, as a lambda's body isn't.
          match (entryPlaces m v).find? fun l => v.field? l == some (.list .nil) && l != Kinds.params with
          | some l => settle m (path ++ [.key l]) fuel
          | none =>
            -- A root notebook draws its entries directly, with no mark for the book.
            let first := if path.isEmpty then
                (Display.notebookEntries? (some v)).bind (·.nth? 0)
              else none
            m.rest (first.map (fun (p, _) => Display.entryAt p) |>.getD path)
      | none => if fields.size == 0 then m.openAt path .label else m.rest path
    | _ => m.rest path

/-- The model with the cell drawn open whose definition a path is to: a
definition just given is shown, wherever its cell is drawn. For any
other path, the model as it is. -/
def unfolded (m : Model) (path : Path) : Model :=
  if path.getLast? == some .follow then
    m.folding ((path.dropLast, false) :: m.paneFolds.filter (·.1 != path.dropLast))
  else m

/-- The model with a value written at a path, the selection settled in it.
A record given its kind is drawn as that kind, which may not draw the kind
as a field at all: there the selection settles in the record, in the first
place its kind has for it. -/
def put (m : Model) (path : Path) (v : Value) : Model :=
  match m.write (m.labelWrites path ++ [.set path v]) with
  | some made =>
    (made.unfolded path).settle (if path.getLast? == some (.key Kinds.isa) then path.dropLast else path)
  | none => m

/-- The list slots of a new container are ready to receive their first
item. An existing record is never filled in by this constructor. -/
def initialRecord (kind : CellId) : Value :=
  let extra : List (CellId × Value) :=
    if kind == Kinds.notebook then [(Kinds.entries, .list .nil)]
    else if kind == Kinds.section_ then [(Kinds.sectionBody, .list .nil)]
    else if kind == Kinds.lambda then [(Kinds.params, .list .nil)]
    else if kind == Kinds.library then [(Kinds.defs, .list .nil), (Kinds.functions, .list .nil)]
    else if kind == Kinds.def_ then [(Kinds.fields, .list .nil)]
    else []
  Value.ofKind kind extra

/-- A new record of a kind at a path. A kind that's referred to by name, a
lambda, a value wrapper, a def or a starting point, is a new cell with the record as its
definition. -/
def putNew (m : Model) (path : Path) (kind : CellId) : Model :=
  let record := initialRecord kind
  if kind == Kinds.lambda || kind == Kinds.valueWrapper || kind == Kinds.def_ ||
      kind == Kinds.startingPoint then
    m.withFresh fun id m =>
    match m.write (m.labelWrites path ++ [.define id record, .set path (.cell id)]) with
    | some made => (made.unfolded path).settle path
    | none => m
  else m.put path record

/-- Only integers that fit the document's eight bytes are offered or written. -/
def parseNat? (s : String) : Option Nat :=
  s.toNat?.filter (· < UInt64.size)

/-- A finite number with a point or a minus sign. At least one digit
is required, so a bare point is still an unfinished edit. -/
def parseFloat? (s : String) : Option Float := do
  let (negative, body) := if s.startsWith "-" then (true, (s.drop 1).toString) else (false, s)
  let x ← match body.splitOn "." with
    | [whole] => if negative then whole.toNat?.map (·.toFloat) else none
    | [whole, fraction] =>
      (whole ++ fraction).toNat?.map fun n => Float.ofScientific n true fraction.length
    | _ => none
  guard x.isFinite
  return if negative then -x else x

private def readFloat? (s : String) : Option Float :=
  (parseFloat? s).orElse fun _ => (s.toNat?.map (·.toFloat)).filter (·.isFinite)

/-- A contiguous match, or the positions of the letters of an abbreviation.
Positions index the original name, without the picker's prefix or quotes. -/
inductive NameMatch where
  | contiguous (first count : Nat)
  | scattered (positions : List Nat)

def NameMatch.positions : NameMatch → List Nat
  | .contiguous first count => List.range' first count
  | .scattered positions => positions

def NameMatch.rank : NameMatch → Nat
  | .contiguous 0 _ => 0
  | .contiguous _ _ => 1
  | .scattered _ => 2

/-- Consume the earliest possible occurrence of each remaining letter. -/
def subsequence : List Char → List Char → Nat → List Nat → Option NameMatch
  | [], _, _, found => some (.scattered found.reverse)
  | _ :: _, [], _, _ => none
  | q :: qs, c :: cs, i, found =>
    if q = c then subsequence qs cs (i + 1) (i :: found)
    else subsequence (q :: qs) cs (i + 1) found

/-- Prefer adjacent letters even when a scattered match starts earlier. -/
def nameMatch? (query text : String) : Option NameMatch :=
  if query.isEmpty then none else
  let q := query.toLower
  let t := text.toLower
  match t.splitOn q with
  | before :: _ :: _ => some (.contiguous before.length q.length)
  | _ => subsequence q.toList t.toList 0 []

/-- A blank search leaves every offer in its original order. -/
def matchRank (query text : String) : Option Nat :=
  if query.isEmpty then some 1 else (nameMatch? query text).map NameMatch.rank

/-- Visit only the definitions that win lookup, before filtering by kind.
Two different cells with the same name are both candidates. -/
private def visibleCells (m : Model) (lib : Library) : Library := Id.run do
  let mut seen : Std.TreeSet CellId := {}
  let mut visible := #[]
  for (c, v) in lib do
    if m.doc.cells.contains c || seen.contains c then continue
    seen := seen.insert c
    visible := visible.push (c, v)
  return visible.toList

private def builtinVisible (m : Model) (c : CellId) : Bool :=
  !m.doc.cells.contains c && !m.extraLib.val.any (·.1 == c)

/-- The document's cells in name order, followed by the library's values,
lambdas and functions in the order the library supplies them. -/
def namedCells (m : Model) : List (CellId × String × Value) :=
  let named (entry : CellId × Value) := do
    let name ← (entry.2.field? Kinds.name).bind Value.text?
    guard (!name.isEmpty)
    return (entry.1, name, entry.2)
  let doc := m.doc.cells.toList.filterMap named
  let lib := (m.visibleCells m.library).filterMap fun (c, v) =>
    if v.kind? == some Kinds.valueWrapper || v.kind? == some Kinds.leanFunction || v.kind? == some Kinds.lambda then
      named (c, v)
    else none
  doc.mergeSort (fun a b => a.2.1 ≤ b.2.1) ++ lib

/-- The kinds a new record can be of, in built-in, imported and document
order after resolving shadowed definitions. -/
def kindsOffered (m : Model) : List (CellId × String) :=
  let builtin := Builtin.kinds.filter (m.builtinVisible ·.1)
  let kinds (cells : Library) := cells.filterMap fun (c, v) =>
    if v.kind? == some Kinds.def_ then some (c, m.doc.shown m.library c) else none
  kinds builtin ++ kinds (m.visibleCells m.extraLib.val) ++ kinds m.doc.cells.toList

/-- Turn a single declared custom offer value (from a field or kind def's
`offers` list) into a picker `Offer` at `path`. -/
def customOfferOf (m : Model) (path : Path) : Value → Offer
  | .cell c =>
    if (m.doc.lookup? m.library c).bind Value.kind? == some Kinds.def_ then
      ⟨m.doc.shown m.library c, "record", .construct c, none, fun m => m.putNew path c⟩
    else
      ⟨m.doc.shown m.library c, "offer", .insert, some c, fun m =>
        match m.write (m.labelWrites path ++ [.set path (.cell c)]) with
        | some made => (made.unfolded path).rest path
        | none => m⟩
  | v =>
    let label :=
      v.text?.getD ((v.u64?.map toString).getD ((v.f64?.map Display.number).getD
        ((v.kind?.map (m.doc.shown m.library)).getD "value")))
    ⟨label, "offer", .insert, none, fun m => m.put path v⟩

/-- Custom offers declared via `Kinds.offers` on the field label's cell or the
enclosing record's kind definition. -/
def customOffers (m : Model) (path : Path) : List Offer :=
  let listFrom (def_ : Option Value) : List Value :=
    match def_.bind (·.field? Kinds.offers) with
    | some (.list items) => items.toList.map (·.2)
    | _ => []
  let fieldItems :=
    match path.getLast? with
    | some (.key l) => listFrom (m.doc.lookup? m.library l)
    | _ => []
  let kindItems :=
    match (m.at? path.dropLast).bind Value.kind? with
    | some k => listFrom (m.doc.lookup? m.library k)
    | _ => []
  (fieldItems ++ kindItems).map (customOfferOf m path)

/-- Constructors available even without a library. -/
def basicOffers (path : Path) : List Offer := [
  ⟨"list", "[", .create, none, fun m => m.put path (.list .nil)⟩,
  ⟨"record", "{", .create, none, fun m => m.put path (.record .nil)⟩,
  ⟨"cell", "(", .create, none, fun m => m.withFresh fun id m => m.put path (.cell id)⟩]

/-- A library contributes a named starting point by declaring an ordinary
cell with `name` and `value`. Ignore incomplete or shadowed declarations. -/
def startingPoints (m : Model) : List (String × Value) :=
  let lib := m.library
  let candidates := lib.filterMap fun (c, v) =>
    if v.kind? == some Kinds.startingPoint then some c else none
  candidates.eraseDups.filterMap fun c => do
    guard (m.doc.definition? c).isNone
    let v ← lib.lookup c
    guard (v.kind? == some Kinds.startingPoint)
    let name ← (v.field? Kinds.name).bind Value.text?
    guard (!name.isEmpty)
    return (name, ← v.field? Kinds.value)

/-- A template inserts its value into the document, leaving the library
declaration alone. -/
def templateOffer (name : String) (value : Value) : Offer :=
  ⟨name, "template", .create, none, fun m => m.put [] value⟩

def templates (m : Model) : List Offer :=
  m.startingPoints.map fun (name, value) => templateOffer name value

/-- An empty root has no enclosing field to suggest what goes there. -/
def starting (m : Model) (path : Path) : Bool :=
  path.isEmpty && m.doc.root.isNone && m.preset != .raw

/-- The short list before typing. A notebook and a library are ordinary
kind constructors. A library can also provide a whole initial value. -/
def startOffers (m : Model) : List Offer :=
  [⟨"notebook", "record", .construct Kinds.notebook, none, fun m => m.putNew [] Kinds.notebook⟩,
   ⟨"library", "record", .construct Kinds.library, none, fun m => m.putNew [] Kinds.library⟩] ++
    m.templates ++ basicOffers []

/-- Names in scope at the insertion point, innermost first. As in Skinny,
a let binds only in its body. Following a named function or value starts
its own scope, independent of the caller. -/
def bindingsAt (m : Model) (path : Path) : List (CellId × String) :=
  (go m.doc.root path []).eraseDups.filterMap fun c =>
    (m.doc.name? m.library c).map (c, ·)
where
  go : Option Value → Path → List CellId → List CellId
    | some (.cell c), .follow :: rest, bound =>
      let d := m.doc.lookup? m.library c
      let k := d.bind Value.kind?
      go d rest (if k == some Kinds.lambda || k == some Kinds.valueWrapper then [] else bound)
    | some v, step :: rest, bound =>
      let next := if step != .key Kinds.body then bound
        else if v.kind? == some Kinds.lambda then Derived.cellsOf (v.field? Kinds.params) ++ bound
        else if v.kind? == some Kinds.let_ then
          match v.field? Kinds.binding with
          | some (.cell c) => c :: bound
          | _ => bound
        else bound
      go (v.pathStep? step) rest next
    | _, _, bound => bound

def referenceOffer (path : Path) (c : CellId) (name detail : String) : Offer :=
  ⟨name, detail, .insert, some c, fun m => match m.write (m.labelWrites path ++ [.set path (.cell c)]) with
    | some made => (made.unfolded path).rest path
    | none => m⟩

/-- A shadowed binding remains available by identity. -/
def bindingOffer (path : Path) (bound : List (CellId × String)) (binding : CellId × String) : Offer :=
  let nearest := bound.find? (·.2 == binding.2)
  referenceOffer path binding.1 binding.2 (if nearest == some binding then "local" else "outer")

/-- The function of an existing call, an argument that takes a function
(such as the combining function of fold), or an ordinary value. -/
inductive FunctionSite where
  | callee
  | argument
  | value
  deriving DecidableEq

def functionSite (m : Model) (path : Path) : FunctionSite := Id.run do
  let some (.key key) := path.getLast? | return .value
  let some parent := m.at? path.dropLast | return .value
  if parent.kind? != some Kinds.call then return .value
  if key == Kinds.function then return .callee
  let some (.cell c) := parent.field? Kinds.function | return .value
  let some f := Builtin.function? c | return .value
  -- Use the builtin parameter's identity, independent of displayed names.
  if f.params.contains (key, "function") then return .argument
  return .value

/-- An operand follows its side of the operator. A stored field under
the new key takes precedence and leaves the old field intact. -/
def moveOperand (path : Path) (call : Value) (src dst : CellId) : List Write :=
  match call.field? src, call.field? dst with
  | some value, none => [.delete (path ++ [.key src]), .set (path ++ [.key dst]) value]
  | _, _ => []

/-- Only the built-in infix notation gives arguments a common meaning
by position. Other calls keep their arguments by key. -/
def operatorMoves (path : Path) (call : Value) (to : CellId) : List Write := Id.run do
  let some (.cell fromId) := call.field? Kinds.function | return []
  let some old := Builtin.function? fromId | return []
  let some new := Builtin.function? to | return []
  if old.symbol.isNone || new.symbol.isNone then return []
  let [(a, _), (b, _)] := old.params | return []
  let [(x, _), (y, _)] := new.params | return []
  return moveOperand path call a x ++ moveOperand path call b y

/-- Fill the existing call in one undo step. Open its first missing
argument or keep the selected function when all arguments are present. -/
def chooseFunction (m : Model) (path : Path) (c : CellId) : Model :=
  let parent := path.dropLast
  let moves := (m.at? parent).map (fun call => operatorMoves parent call c) |>.getD []
  match m.write (.set path (.cell c) :: moves) with
  | none => m
  | some made =>
    let missing := (made.at? parent).bind fun call =>
      (made.paramsOf call).find? fun key => (call.field? key).isNone
    match missing with
    | some key => made.openAt (parent ++ [.key key])
    | none => made.rest path

/-- The definition whose projection contains this slot, including nested
layout calls. A field called "projection" with a different key is unrelated. -/
def projectionOwner? (m : Model) (path : Path) : Option Value := do
  let _ :: parent := path.reverse.dropWhile (· != .key Kinds.projection) | none
  let owner ← m.at? parent.reverse
  guard (owner.kind? == some Kinds.def_)
  return owner

open Builtin.Layout in
/-- A row, column or choice created in a projection starts with an editable
list. Other calls keep an ordinary argument hole for an expression. -/
def newCall (m : Model) (path : Path) (c : CellId) : Value :=
  let children := if c == row then some rowChildren else if c == column then some columnChildren
    else if c == either then some eitherChildren else none
  let extra := match children with
    | some key => if m.preset != .raw && m.builtinVisible c && (m.projectionOwner? path).isSome then
        [(key, Value.list .nil)] else []
    | none => []
  Value.ofKind Kinds.call ((Kinds.function, .cell c) :: extra)

/-- Offer a function itself where one is expected. Elsewhere its first
offer starts a new call. -/
def functionOffers (site : FunctionSite) (path : Path) (c : CellId) (name : String) : List Offer :=
  let reference := referenceOffer path c name "function"
  let call : Offer := ⟨name, "call", .call c, none, fun m => m.put path (m.newCall path c)⟩
  match site with
  | .callee => [⟨name, "function", .insert, none, fun m => m.chooseFunction path c⟩]
  | .argument => [reference, call]
  | .value => [call, reference]

/-- A part needs the identity of a field of this particular definition.
Offer the declared fields even if the library supplies only their names. -/
def projectionFields (m : Model) (path : Path) : List CellId :=
  if m.preset != .raw && (path.getLast? == some (.key Builtin.Layout.partField) ||
      path.getLast? == some (.key Builtin.Layout.fieldLabel)) then
    Derived.cellsOf ((m.projectionOwner? path).bind (·.field? Kinds.fields))
  else []

private def suppliedFunction? (v : Value) (c : CellId) : Option Builtin.Function :=
  if v.kind? == some Kinds.leanFunction then Builtin.function? c else none

/-- Local references precede the remaining named cells. Functions also
offer a call. -/
def cellOffers (m : Model) (path : Path) : List Offer :=
  let site := m.functionSite path
  let bound := m.bindingsAt path
  let fields := (m.projectionFields path).eraseDups.filter fun c => !bound.any (·.1 == c)
  let others := (namedCells m).filter fun (c, _, v) =>
    !bound.any (·.1 == c) && (!fields.contains c || v.kind?.isSome)
  bound.map (bindingOffer path bound) ++
  fields.map (fun c => { referenceOffer path c (m.doc.shown m.library c) "field" with action := .field }) ++
  others.flatMap fun (c, name, v) =>
    let definition := v.kind? == some Kinds.def_
    let detail := if definition then "definition" else (v.kind?.map (m.doc.shown m.library)).getD "cell"
    let reference := { referenceOffer path c name detail with
      action := if definition then .definition else .insert }
    let supplied := suppliedFunction? v c
    if supplied.any (·.params.isEmpty) then
      [{ reference with detail := if supplied.any (·.isType) then "type" else "value" }]
    else if v.kind? == some Kinds.lambda || v.kind? == some Kinds.leanFunction then
      functionOffers site path c name
    else [reference]

/-- Exact names retain the priority of local bindings and other values.
When the same name constructs a record or refers to its definition,
put the constructor first, just as for a prefix. -/
def exactOffers (query : String) (templates makers kinds cells : List Offer) : List Offer :=
  let named := fun o : Offer => o.text == query
  let (definitions, values) := (cells.filter named).partition (·.action == .definition)
  templates.filter named ++ values ++ kinds.filter named ++ definitions ++ makers.filter named

/-- Reordering the exact matches retains every offer with the typed name
and introduces no other offer. -/
theorem mem_exactOffers (query : String) (templates makers kinds cells : List Offer) (o : Offer) :
    o ∈ exactOffers query templates makers kinds cells ↔
      o ∈ (templates ++ cells ++ kinds ++ makers) ∧ o.text = query := by
  simp only [exactOffers, List.partition_eq_filter_filter, List.mem_append, List.mem_filter,
    Function.comp_apply, beq_iff_eq]
  grind

/-- Searching still reaches ordinary values. An exact match precedes
prefixes, then substrings, then abbreviations. -/
def searchOffers (query : String) (templates makers kinds cells : List Offer) : List Offer :=
  let candidates := templates ++ makers ++ kinds ++ cells
  if query.isEmpty then candidates else
  let exact := exactOffers query templates makers kinds cells
  let scored := candidates.map fun o => (o, matchRank query o.text)
  let ranked (rank : Nat) := scored.filterMap fun (o, score) =>
    if score == some rank && o.text != query then some o else none
  exact ++ (ranked 0 ++ ranked 1 ++ ranked 2)

/-- Computing the match once per offer gives the same order as filtering
the original list separately at each rank. -/
theorem searchOffers_eq (query : String) (templates makers kinds cells : List Offer) :
    searchOffers query templates makers kinds cells =
      let candidates := templates ++ makers ++ kinds ++ cells
      if query.isEmpty then candidates else
      let exact := exactOffers query templates makers kinds cells
      let ranked (rank : Nat) := candidates.filter fun o =>
        matchRank query o.text == some rank && o.text != query
      exact ++ (ranked 0 ++ ranked 1 ++ ranked 2) := by
  unfold searchOffers
  dsimp only
  split
  · rfl
  · simp only [List.filterMap_map, Function.comp_def]
    have tier (r : Nat) (os : List Offer) :
        (os.filterMap fun o =>
          if matchRank query o.text == some r && o.text != query then some o else none) =
        os.filter (fun o => matchRank query o.text == some r && o.text != query) := by
      exact congrFun (List.filterMap_eq_filter
        (p := fun o : Offer => matchRank query o.text == some r && o.text != query)) os
    rw [tier, tier, tier]

/-- Apply the same ranking within a group of field names, kinds or custom
values. An empty query preserves the order supplied by the document. -/
def matchingOffers (query : String) (offers : List Offer) : List Offer :=
  if query.isEmpty then offers else searchOffers query [] [] [] offers

/-- The browser and picker accept the same printed and keyboard spellings. -/
private def operatorFor? (m : Model) (query : String) : Option Builtin.Function :=
  let symbol := match query with
    | "*" => "×"
    | "<=" => "≤"
    | "->" => "→"
    | "==" => "="
    | s => s
  Builtin.functions.find? fun f => f.symbol == some symbol && f.name != query && m.builtinVisible f.id

/-- A notebook entry can start a calculation with '='. Inside an
expression the same key denotes equality. Operators can be typed as
drawn or with their keyboard equivalents. -/
def symbolOffers (m : Model) (path : Path) (query : String) : List Offer :=
  if query.isEmpty || m.preset == .raw then []
  else if query == "=" && path.dropLast == Display.entriesPath &&
      (m.doc.root.bind Value.kind?) == some Kinds.notebook then
    [⟨"evaluation", "record", .construct Kinds.evaluation, none, fun m => m.putNew path Kinds.evaluation⟩]
  else
    match m.operatorFor? query with
    | none => []
    | some f => functionOffers (m.functionSite path) path f.id f.name

/-- Which list is receiving an item? Check its owner as well as its key. -/
def listSlot (m : Model) (path : Path) (kind key : CellId) : Bool :=
  (path.getLast? matches some (.element _)) && path.dropLast.getLast? == some (.key key) &&
    (m.at? path.dropLast.dropLast).bind Value.kind? == some kind

open Builtin.Layout in
/-- Give the common constructors priority at their authoring sites.
Choices are identified by cell, independently of what their names say. -/
def preferredAt (m : Model) (path : Path) : Offer → Bool :=
  if m.functionSite path != .value then fun o => o.detail == "function" || o.detail == "local"
  else if m.preset == .raw then fun _ => false
  else if m.listSlot path Kinds.library Kinds.defs then fun o => o.action == .construct Kinds.def_
  else if m.listSlot path Kinds.library Kinds.functions then fun o => o.action == .construct Kinds.lambda
  else if m.listSlot path Kinds.def_ Kinds.fields then fun o => o.reference.isSome && o.detail == "cell"
  else if path.getLast? == some (.key partField) || path.getLast? == some (.key fieldLabel) then
    fun o => o.action == .field
  else if (path.getLast? == some (.key Kinds.projection) ||
      (path.getLast? matches some (.element _)) &&
        [rowChildren, columnChildren, eitherChildren].any (fun k => path.dropLast.getLast? == some (.key k))) &&
      (m.projectionOwner? path).isSome then
    fun o => match o.action with
      | .call c => [row, column, part, words, faint].contains c
      | _ => o.reference == some rule
  else fun _ => false

/-- Give context priority on a blank query. An explicit name, including
a local named like a symbol, wins over a keyboard abbreviation. -/
def contextualOffers (m : Model) (path : Path) (query : String) (matches_ : List Offer) : List Offer :=
  if query.isEmpty then
    let preferred := m.preferredAt path
    matches_.filter preferred ++ matches_.filter (fun o => !(preferred o))
  else matches_ ++ m.symbolOffers path query

/-- A declaration site, where a new name introduces a variable. -/
def bindingSite (path : Path) : Bool :=
  path.dropLast.getLast? == some (.key Kinds.params) || path.getLast? == some (.key Kinds.binding)

/-- An oversized decimal integer in a value slot should not silently
turn into a new cell. Names and binding sites still accept those digits. -/
def oversizedInteger (path : Path) (query : String) : Bool :=
  query.length ≥ 20 && path.getLast? != some (.key Kinds.name) && !bindingSite path &&
    query.toNat?.any (· ≥ UInt64.size)

/-- A blob is written as in a GID file, with two hex digits per byte. -/
def parseBlob? (s : String) : Option (List UInt8) :=
  match s.toList with
  | '0' :: 'x' :: digits => Hex.bytes? digits
  | _ => none

def blobQuery (path : Path) (query : String) : Bool :=
  query.startsWith "0x" && !bindingSite path && path.getLast? != some (.key Kinds.name)

/-- The offers for a value at a path, answering a query. -/
def queriedOffers (m : Model) (path : Path) (query : String) : List Offer :=
  let text (s : String) : Offer := ⟨"\"" ++ s ++ "\"", "text", .insert, none, fun m => m.put path (Value.text s)⟩
  if path.getLast? == some (.key Kinds.name) then [text query]
  else if query.startsWith "\"" then
    let inner := (query.drop 1).toString
    [text (if inner.endsWith "\"" then (inner.dropEnd 1).toString else inner)]
  else if path.getLast? == some (.key Kinds.isa) then
    matchingOffers query <| (kindsOffered m).map fun (k, name) =>
      ⟨name, "kind", .insert, none, fun m => m.put path (.cell k)⟩
  else
    let custom := matchingOffers query (customOffers m path)
    let readings : List Offer :=
      (match parseNat? query with
        | some n => [⟨query, "u64", .insert, none, fun m => m.put path (Value.u64 n.toUInt64)⟩]
        | none => []) ++
      (match parseFloat? query with
        | some x => [⟨query, "f64", .insert, none, fun m => m.put path (Value.f64 x)⟩]
        | none => []) ++
      (match parseBlob? query with
        | some b => [⟨query, "bytes", .insert, none, fun m => m.put path (.blob b)⟩]
        | none => [])
    let makers := basicOffers path
    let kinds : List Offer := (kindsOffered m).map fun (k, name) =>
      ⟨name, "record", .construct k, none, fun m => m.putNew path k⟩
    let cells := cellOffers m path
    let choices := m.contextualOffers path query <|
      searchOffers query (if m.starting path then m.templates else []) makers kinds cells
    -- A new cell with the query as its name: how a parameter is made.
    let noFallback := query.isEmpty || oversizedInteger path query || blobQuery path query
    let named : List Offer :=
      if noFallback then []
      else [⟨query, "", .namedCell, none, fun m =>
        m.withFresh fun id m =>
        match m.write (m.labelWrites path ++ [.define id (Builtin.named query), .set path (.cell id)]) with
        | some made => (made.unfolded path).rest path
        | none => m⟩]
    -- A declaration starts a fresh identity. Existing names remain available.
    (if bindingSite path || (m.preset != .raw && m.listSlot path Kinds.def_ Kinds.fields) then named ++ custom ++ choices
      else readings ++ custom ++ choices ++ named) ++
      (if noFallback then [] else [text query])

/-- Only a blank query at an empty document starts with the short list. -/
def valueOffers (m : Model) (path : Path) (query : String) : List Offer :=
  if m.starting path && query.isEmpty then m.startOffers else m.queriedOffers path query

/-- The offers for a new field's label on the record at a path: its kind's
fields it lacks, the document's cells that are only names, and a new label
named as typed. -/
def labelOffers (m : Model) (path : Path) (query : String) : List Offer :=
  match m.at? path with
  | some v@(.record fields) =>
    let lacks (l : CellId) := (fields.get? l).isNone
    let offer (l : CellId) (detail : String) : Offer :=
      ⟨m.doc.shown m.library l, detail, .insert, none, fun m => m.openAt (path ++ [.key l])⟩
    let declared := (places m v).filter lacks |>.map (offer · "field")
    let labels := m.doc.cells.toList.filterMap fun (c, d) =>
      match d with
      | .record (.cons l _ _ .nil) => if l == Kinds.name && lacks c && !(places m v).contains c then some (offer c "label") else none
      | _ => none
    let keys := if path.isEmpty then [Kinds.name, Kinds.isa, Kinds.libraries] else [Kinds.name, Kinds.isa]
    let common := (keys.filter fun l => lacks l && !(places m v).contains l).map fun l =>
      offer l (if l == Kinds.libraries then "legacy paths · reopen to load" else "field")
    let new : List Offer :=
      if query.isEmpty then []
      else [⟨query, "label", .create, none, fun m => m.beginField path query⟩]
    matchingOffers query (declared ++ labels ++ common) ++ new
  | _ => []

/-- Only an offer inserting a reference receives its hint.
Making a call to the very same function is a different offer. -/
def Offer.hint? (o : Offer) (hints : PickerHints) : Option ReferenceHint :=
  o.reference.bind fun c => hints.references.get? c

def Offer.preferred (hints : PickerHints) (o : Offer) : Bool :=
  (o.hint? hints).any (·.preferred)

/-- At a blank query put preferred offers first, preserving the order of
both groups. As soon as the user types, the name search takes precedence. -/
def rankedOffers (hints : Option PickerHints) (query : String) (os : List Offer) : List Offer :=
  match hints with
  | none => os
  | some answer =>
    if query.isEmpty then os.filter (Offer.preferred answer) ++ os.filter (!Offer.preferred answer ·)
    else os

/-- Every offer keeps its original edit. Hints can never rule one out. -/
theorem rankedOffers_perm (hints : Option PickerHints) (query : String) (os : List Offer) :
    (rankedOffers hints query os).Perm os := by
  cases hints with
  | none => exact .refl _
  | some answer =>
    simp only [rankedOffers]
    split
    · exact List.filter_append_perm _ _
    · exact .refl _

/-- Typing even one character restores the entire name search order,
including exact matches and the precedence of local bindings. -/
theorem rankedOffers_typed (hints : Option PickerHints) (query : String) (os : List Offer)
    (typed : query.isEmpty = false) : rankedOffers hints query os = os := by
  cases hints <;> simp [rankedOffers, typed]

/-- Without an answer, even a blank list keeps its ordinary order. -/
theorem rankedOffers_unknown (query : String) (os : List Offer) :
    rankedOffers none query os = os := rfl

/-- Both groups retain their previous order and every preferred offer
precedes every other offer on an empty search. -/
theorem rankedOffers_blank (answer : PickerHints) (os : List Offer) :
    rankedOffers (some answer) "" os =
      os.filter (Offer.preferred answer) ++ os.filter (!Offer.preferred answer ·) := rfl

def pickerHints (m : Model) : Option PickerHints := do
  let sel ← m.selection
  guard (!sel.path.isEmpty && sel.stage != .label)
  return ← m.pickerReply.hints

/-- The offers for what's being typed, if it's a query. -/
def offers (m : Model) : List Offer :=
  match m.selection with
  | some sel =>
    match sel.editing with
    | some (.query typed _) =>
      if sel.stage == .label then labelOffers m sel.path typed.text
      else rankedOffers m.pickerHints typed.text (valueOffers m sel.path typed.text)
    | _ => []
  | none => []

/-- An empty query outside the starting picker has no implicit choice.
Once a row is chosen, even row zero, Return takes it. -/
def highlighted (m : Model) (e : Editing) : Bool :=
  match e with
  | .query typed choice => choice.isSome || !typed.text.isEmpty || m.selection.any (m.starting ·.path)
  | _ => false

/-- The chosen offer taken. -/
def commit (m : Model) : Model :=
  match m.selection with
  | some { editing := some e, .. } =>
    match (offers m)[e.choice]? with
    | some o => o.take m
    | none => m
  | _ => m

/-! ## Lines -/

/-- A number can acquire a decimal point or a minus sign in place. Change
its kind and bytes together so the evaluation sees the same number as
the editor. Existing floating-point values keep their kind. -/
def lineWrites (path : Path) (v : Value) (text : String) : Option (List Write) :=
  let payload := fun bytes => Write.set (path ++ [.key Kinds.bytes]) (.blob bytes)
  let stored := v.text?
  if stored.isSome then
    if stored == some text then none else some [payload text.toUTF8.toList]
  else if let some n := v.u64? then
    match parseNat? text with
    | some i => if i == n then none else some [payload (Value.bytes8 i.toUInt64)]
    | none => (parseFloat? text).map fun x =>
      [.set (path ++ [.key Kinds.isa]) (.cell Kinds.f64), payload (Value.bytes8 x.toBits)]
  else if let some x := v.f64? then
    ((readFloat? text).filter (·.toBits != x.toBits)).map fun y => [payload (Value.bytes8 y.toBits)]
  else if let .blob old := v then
    ((parseBlob? text).filter (· != old)).map fun b => [.set path (.blob b)]
  else none

def writeLine (m : Model) (path : Path) (text : String) : Model :=
  let writes := (m.at? path).bind fun v => lineWrites path v text
  (writes.bind fun ws => m.write ws (typing := true)).getD m

/-- A draft may be a valid spelling such as 3.00, or it may not yet
represent a number. In the latter case show what the document still uses. -/
def draftProblem? (m : Model) (e : Editing) : Option String := do
  let sel ← m.selection
  if let .query f _ := e then
    guard (sel.stage != .label)
    if blobQuery sel.path f.text && (parseBlob? f.text).isNone then
      return "Use two hex digits per byte after 0x"
    guard (oversizedInteger sel.path f.text)
    return "Integer too large · use quotes for text"
  let .draft f := e | none
  let v ← m.at? sel.path
  if let .blob _ := v then
    guard (parseBlob? f.text).isNone
    return "Use two hex digits per byte after 0x"
  let stored ← lineOf v
  if v.u64?.isSome then
    guard ((parseNat? f.text).isNone && (parseFloat? f.text).isNone)
  else
    guard (v.f64?.isSome && (readFloat? f.text).isNone)
  let why := if f.text.toNat?.isSome then "Number too large" else "Incomplete number"
  return why ++ " · using " ++ stored

/-- The model with the text being typed changed to a field's. A query's
is kept, and its choice starts again. A line's is written through: if the
document then has it as typed, only where the caret is in it is kept, the
text being the document's; if it doesn't (a number that doesn't read as
one), what's typed is kept as a draft, to draw in the document's place. -/
def retype (m : Model) (sel : Selection) (f : Deui.Field) (query : Bool := false) : Model :=
  if query then m.selecting (some { sel with editing := some (.query f) })
  else
    let m := writeLine m sel.path f.text
    let written := ((m.at? sel.path).bind lineOf) == some f.text
    m.selecting (some { sel with editing := some (if written then .line f.caret f.anchor else .draft f) })

/-- Nothing typed is lost, and nothing's shown that wasn't typed: after the
text being typed is changed, the text the caret is in, the document's, a
draft's or a query's, is the text typed, with the caret where it was put. -/
theorem retype_typed (m : Model) (sel : Selection) (f : Deui.Field) (query : Bool) (h : f.ok) :
    ((retype m sel f query).selection.bind fun s => s.editing.map ((retype m sel f query).typedIn s)) =
      some f := by
  unfold retype
  cases query with
  | true => rfl
  | false =>
    by_cases w : (((writeLine m sel.path f.text).at? sel.path).bind lineOf) == some f.text
    · have text : (((writeLine m sel.path f.text).at? sel.path).bind lineOf) = some f.text := by simpa using w
      simp only [Bool.false_eq_true, ite_false, w, ite_true]
      show some (Model.typedIn (writeLine m sel.path f.text) sel (.line f.caret f.anchor)) = some f
      simp only [Model.typedIn, text, Option.getD_some, Nat.min_eq_left h.1, Nat.min_eq_left h.2]
    · simp only [Bool.false_eq_true, ite_false, w]
      rfl

/-- A model whose selection, if it rests on a line, has the caret in it
(`withCaret`): what a handler leaves resting is made so after it. -/
def caretIn (m : Model) : Model :=
  match m.selection with
  | some sel =>
    let made := m.withCaret sel
    if made.editing.isSome && sel.editing.isNone then m.selecting (some made) else m
  | none => m

/-- A model about to move on from where it's typing. A line the document
has as typed is left as it is, for the selection made next to take its
place; a query, a label, or a line the document doesn't have ends first. -/
def leaving (m : Model) (sel : Selection) (stop : Model → Selection → Model) : Model :=
  if sel.stage == .edge && sel.editing.any (·.inLine) then m else stop m sel

/-! ## Keys -/

def toggleFold (m : Model) (path : Path) (c : CellId) : Model :=
  let plain := ((m.at? path.dropLast).bind (·.kind?)).isNone
  let closed := Display.isOpen m.shown path c plain
  (m.folding ((path, closed) :: m.paneFolds.filter (·.1 != path)))

/-- Space folds the standard containers and the section projection.
Other kinds decide their own presentation. -/
def foldable (preset : Preset) : Value → Bool
  | .list _ => true
  | .record fields =>
    let kind := (Value.record fields).kind?
    preset == .raw || kind.isNone || (preset.projected && kind == some Kinds.section_ &&
      !preset.hiddenKinds.contains Kinds.section_)
  | _ => false

/-- Standard containers and layouts with an actual owner-scoped
disclosure use the same pane-local folding commands. -/
def foldableHere (m : Model) (v : Value) : Bool :=
  match v with
  | .record _ =>
    let authored := m.preset.projected && (v.kind?.any fun k =>
      !m.preset.hiddenKinds.contains k &&
        (declaredProjection (m.doc.lookup? m.library) k).isSome)
    if authored then m.projectedDisclosure v
    else foldable m.preset v || m.projectedDisclosure v
  | .list _ => true
  | _ => false

/-- Toggle the contents as displayed, including a temporarily revealed fold. -/
def toggleContainer (m : Model) (path : Path) : Model :=
  let closed := Display.containerClosed m.seen.folds path
  m.folding ((path, !closed) :: m.paneFolds.filter (·.1 != path))

/-- A fold belongs to this pane and this occurrence. A text caret,
a picker and a parameter drawn just for its type have no disclosure. -/
def foldTarget? (m : Model) (closed : Bool) : Option Path := do
  let sel ← m.selection
  guard (sel.editing.isNone && sel.stage == .edge)
  let v ← m.at? sel.path
  let alreadyClosed ← match v with
    | .cell c => do
      guard (!bindingSite sel.path && (m.doc.lookup? m.library c).isSome)
      let plain := ((m.at? sel.path.dropLast).bind (·.kind?)).isNone
      pure (!Display.isOpen m.shown sel.path c plain)
    | _ => do
      guard (m.foldableHere v)
      pure (Display.containerClosed m.seen.folds sel.path)
  guard (alreadyClosed != closed)
  pure sel.path

def setFold (m : Model) (closed : Bool) : Model :=
  match m.foldTarget? closed with
  | none => m
  | some path => m.folding ((path, closed) :: m.paneFolds.filter (·.1 != path))

/-- The annotation a colon asks for on a cell. After a parameter's
type, a second colon reaches the enclosing function's result type. -/
def annotationAt? (m : Model) (path : Path) : Option Path :=
  if bindingSite path then some (path ++ [.follow, .key Kinds.type_])
  else if ((m.at? (path ++ [.follow])).bind Value.kind?) == some Kinds.lambda then
    some (path ++ [.follow, .key Kinds.returns])
  else do
    guard (m.preset.projected)
    let .key typeKey :: .follow :: .element _ :: .key params :: outer := path.reverse | none
    guard (typeKey == Kinds.type_ && params == Kinds.params)
    let owner := outer.reverse
    guard (((m.at? owner).bind Value.kind?) == some Kinds.lambda)
    return owner ++ [.key Kinds.returns]

/-- A character typed. -/
def typed (m : Model) (c : Char) : Model :=
  match m.selection with
  | none => m
  | some sel =>
    match sel.editing with
    | some e =>
      let f := m.typedIn sel e
      if e.picker && f.text.isEmpty && sel.stage != .label && (c == '[' || c == '{' || c == '(') then
        let name := if c == '[' then "list" else if c == '{' then "record" else "cell"
        -- A template named "list" can't take over the bracket shortcut.
        let choices := if m.starting sel.path then basicOffers sel.path else m.valueOffers sel.path ""
        match choices.find? (·.text == name) with
        | some o => o.take m
        | none => m
      else
        retype m sel (f.put c.toString) e.picker
    | none =>
      match m.at? sel.path with
      | some v =>
        -- A colon on a binding is its type, and on a lambda, or its
        -- parameters, what it returns: the place opens, or is selected.
        let place (path : Path) : Model := if (m.at? path).isSome then m.rest path else m.openAt path
        let lambdaAt (path : Path) : Bool := ((m.at? path).bind (·.kind?)) == some Kinds.lambda
        match v, c with
        | .cell id, ' ' => toggleFold m sel.path id
        | .cell _, ':' =>
          match m.annotationAt? sel.path with
          | some path => place path
          | none => m
        | .list _, ':' =>
          if sel.path.getLast? == some (.key Kinds.params) && lambdaAt sel.path.dropLast then
            place (sel.path.dropLast ++ [.key Kinds.returns])
          else m
        | _, _ =>
          if c == ' ' && m.foldableHere v then m.toggleContainer sel.path else
          if c == ' ' && (lineOf v).isNone then m else
          if c == ':' && lambdaAt sel.path then place (sel.path ++ [.key Kinds.returns]) else
          if !m.doc.writable m.library sel.path then m
          else if !m.allowsLine sel.path then (m.selecting (some { sel with editing := some (picker c.toString) }))
          else match lineOf v with
            | some text =>
              retype m sel (.of (text ++ c.toString))
            | none => (m.selecting (some { sel with editing := some (picker c.toString) }))
      | none =>
        if !m.doc.writable m.library sel.path then m
        else if m.preset != .raw && sel.path.getLast? == some (.key Kinds.name) then
          -- A name is text: the first letter writes it, and the rest type in it.
          match m.write [.set sel.path (Value.text c.toString)] with
          | some made =>
            { (made.unfolded sel.path).selecting (some { path := sel.path, editing := some (.line 1) }) with typingRun := true }
          | none => m
        else m.openAt sel.path sel.stage c.toString

/-- The place of a path in what holds it: the holder's path and the step. -/
def parent? (path : Path) : Option (Path × Step) :=
  path.getLast?.map (path.dropLast, ·)

/-- A list's positions, at a path. -/
def positionsAt (m : Model) (path : Path) : List Position :=
  match m.at? path with
  | some (.list items) => items.toList.map (·.1)
  | _ => []

/-- A place within the selected value: a field on a record, an element at
a list's end, or its start. Bounded by `fuel` so a cyclic cell never loops. -/
def within (m : Model) (path : Path) (first : Bool) (fuel : Nat := 32) : Model :=
  match fuel with
  | 0 => m
  | fuel + 1 =>
    match m.at? path with
    | some (.record _) => m.openAt path .label
    | some (.list items) =>
      let p := if first then Position.between none (items.toList.head?.map (·.1))
        else Position.between (items.toList.getLast?.map (·.1)) none
      m.openAt (path ++ [.element p])
    | some (.cell c) =>
      if (m.doc.lookup? m.library c).isSome then within (m.folding ((path, false) :: m.paneFolds)) (path ++ [.follow]) first fuel
      else m.openAt (path ++ [.follow])
    | _ => m

/-- A peer of the selected value: an element after it in its list, or
before; a field on the plain record holding it. A value held by a record
of a kind, a call's argument or an evaluation's expression, has no peers of
its own: the peer is the record's; and a cell's definition's is the cell's. -/
def peer (m : Model) (path : Path) (before : Bool) : Model :=
  match h : parent? path with
  | some (holder, .element p) =>
    let positions := positionsAt m holder
    let earlier := (positions.filter (Position.lt · p)).getLast?
    let later := (positions.filter (Position.lt p ·)).head?
    let new := if before then Position.between earlier (some p) else Position.between (some p) later
    m.openAt (holder ++ [.element new]) (insertedBefore := before)
  | some (holder, .key _) =>
    have : holder.length < path.length := by
      unfold parent? at h
      cases hp : path.getLast? with
      | none => simp [hp] at h
      | some last =>
        simp [hp] at h
        rw [← h.1, List.length_dropLast]
        cases path with
        | nil => simp at hp
        | cons _ _ => simp
    if ((m.at? holder).bind (·.kind?)).isSome && !holder.isEmpty then peer m holder before
    else m.openAt holder .label
  | some (holder, .follow) =>
    have : holder.length < path.length := by
      unfold parent? at h
      cases hp : path.getLast? with
      | none => simp [hp] at h
      | some last =>
        simp [hp] at h
        rw [← h.1, List.length_dropLast]
        cases path with
        | nil => simp at hp
        | cons _ _ => simp
    peer m holder before
  | none => within m path false
termination_by path.length

/-- Whether a hole is drawn at a path with no value: a kind's field, a
list's element being added, or the definition of a cell that has none. -/
def holeDrawn (m : Model) (path : Path) : Bool :=
  -- The focused value has no container here to draw its missing siblings.
  if m.focus.any (fun f => f.path == path || !f.path.isPrefixOf path) then false else
  match parent? path with
  | some (holder, .key l) =>
    -- Removing the final extra field leaves only the entry control.
    if holder.isEmpty && m.focus.isNone && (Display.notebookEntries? m.doc.root).isSome &&
        !Display.authoredNotebook m.doc m.extraLib.val &&
        (Display.notebookFields m.doc.root matches .nil) then false
    else ((m.at? holder).map fun v => (places m v).contains l || l == Kinds.name).getD false
  | some (_, .element _) => true
  | some (holder, .follow) =>
    match m.at? holder with
    | some (.cell c) => (m.doc.lookup? m.library c).isNone
    | _ => false
  | none => true

/-- What the keys read of what's drawn: whether the selection is drawn
somewhere, where the arrows and Tab take it, and how text is measured. -/
structure Reading where
  /-- Whether a model's selection is drawn. -/
  drawn : Model → Bool
  /-- The selection moved to the next stop, or the one before: a place
  the arrows stop at, or with `tab` one Tab does. Arrived at with
  `start`, a line has its caret at its start. -/
  step : Model → (forward tab start : Bool) → Model
  /-- The selection moved a line down, or up. -/
  line : Model → (down : Bool) → Model
  /-- Where the caret stops of a row are drawn, in pixels. -/
  carets : String → Array Nat

/-- The selection resting on a path, or on the nearest thing above it
that's drawn. With no such place, as when leaving the only hole in an
empty notebook, clear the selection. -/
def restDrawn (r : Reading) (m : Model) (path : Path) : Model :=
  let rested := m.rest path
  if r.drawn rested then rested
  else if path.isEmpty then m.selecting none
  else restDrawn r m path.dropLast
termination_by path.length
decreasing_by
  rename_i h
  cases path with
  | nil => simp at h
  | cons _ _ => simp

/-- Selecting, resting, and putting the caret in a line are changes
noted: the model is still the one taken up, changed. -/
theorem selecting_base (m : Model) (s : Option Selection) : (m.selecting s).base = m.base := rfl

theorem rest_base (m : Model) (path : Path) : (m.rest path).base = m.base := rfl

theorem caretIn_base (m : Model) : (caretIn m).base = m.base := by
  unfold caretIn
  split
  · dsimp only
    split <;> rfl
  · rfl

/-- Resting on what's drawn is a change of the selection, noted: the
model is still the one taken up, changed. -/
theorem restDrawn_base (r : Reading) (m : Model) (path : Path) : (restDrawn r m path).base = m.base := by
  induction h : path.length using Nat.strongRecOn generalizing path with
  | _ n ih =>
    unfold restDrawn
    dsimp only
    split
    · rfl
    split
    · rfl
    · rename_i more
      cases path with
      | nil => simp at more
      | cons step rest => exact ih _ (by subst h; simp) _ rfl

/-- Undo and Redo can reopen a missing place. Keep it if drawn and
clear it otherwise, so Paste can never be redirected from a hole to
its parent. Where a value has returned, rest on the value. -/
def restStepped (r : Reading) (m : Model) : Model :=
  match m.selection with
  | some sel =>
    if sel.stage == .pending then
      if (m.at? sel.path).isSome then restDrawn r m sel.path
      else if r.drawn m then m else m.selecting none
    else if r.drawn m then m else restDrawn r m sel.path
  | none => m

/-- A model with a place opened, if the place is drawn. A selection that
stays where it was is; a list's element being added and a kind's field
have a hole; which records draw a label being typed, and whether a cell's
definition is drawn, is their forms' to say, so there the layout is
asked. Where the place isn't drawn, the model is as it was. -/
def placed (r : Reading) (m opened : Model) : Model :=
  match opened.selection with
  | some sel =>
    if (m.selection.map fun s => (s.path, s.stage)) == some (sel.path, sel.stage) ||
        (sel.stage == .pending && holeDrawn opened sel.path) || r.drawn opened then opened
    else m
  | none => opened

/-- Prefer the requested side of a gap, falling back at either end. -/
def neighbor (positions : List Position) (p : Position) (backward : Bool) : Option Position :=
  let earlier := fun _ : Unit => (positions.filter (Position.lt · p)).getLast?
  let later := fun _ : Unit => (positions.filter (Position.lt p ·)).head?
  if backward then earlier () <|> later () else later () <|> earlier ()

/-- Escape returns to the element that opened the gap. Backspace
and Delete leave a gap towards the previous and next element. -/
def leave (r : Reading) (m : Model) (sel : Selection) (backward := !sel.insertedBefore) : Model :=
  match parent? sel.path with
  | some (holder, step) =>
    if sel.stage == .label then m.rest sel.path
    else
      match step with
      | .element p =>
        match neighbor (positionsAt m holder) p backward with
        -- A projection may show only the fields of the neighboring
        -- element, with no stop for the element itself.
        | some q => restDrawn r m (holder ++ [.element q])
        | none =>
          if holder == Display.entriesPath && !r.drawn (m.rest holder) then m.selecting none
          else restDrawn r m holder
      | _ => restDrawn r m holder
  | none => (m.selecting (none))

/-- Offer the deleted value's exact place to the layout. Even an undeclared
field can be drawn while pending. -/
def vacated (m : Model) (path : Path) : Model :=
  m.selecting (some { path, stage := .pending, anchor := m.anchorFor path })

/-- Keep the hole when visible. If it disappeared, leave no target for
a subsequent paste or replacement. Deleting an existing hole leaves it. -/
def delete (r : Reading) (m : Model) (sel : Selection) (backward := false) : Model :=
  if (m.at? sel.path).isSome && sel.stage == .edge then
    match m.write [.delete sel.path] with
    | some m =>
      let pending := m.vacated sel.path
      if r.drawn pending then pending else m.selecting none
    | none => m
  else leave r m sel backward

/-! ## The clipboard -/

/-- The selected value as a document of its own, as text: the value as the
root, with the definitions it reaches. -/
def clipping (m : Model) : Option String :=
  m.selection.bind fun sel => (m.at? sel.path).map fun v =>
    GidText.write { root := some v, cells := reach m.doc (GidText.mentions v) } m.library

/-- What text that isn't a document is, as a value: a number if it reads
as one, or a text. -/
def plainValue (text : String) : Value :=
  let trimmed := text.trimAscii.toString
  match parseNat? trimmed with
  | some n => Value.u64 n.toUInt64
  | none => match parseFloat? trimmed with
    | some x => Value.f64 x
    | none => Value.text text

/-- Cut and paste each make a step of their own, even between keystrokes. -/
def clipboardEdit (m : Model) (sel : Selection) (f : Deui.Field) (query : Bool) : Model :=
  { retype { m with typingRun := false } sel f query with typingRun := false }

def multiline (m : Model) (sel : Selection) : Bool :=
  sel.stage == .edge && sel.path.getLast? != some (.key Kinds.name) &&
    ((m.at? sel.path).bind Value.text?).isSome && m.doc.writable m.library sel.path

/-- The clipboard's text pasted. Into the line being typed, over what's
selected of it, in full in a text literal and up to the first line end
elsewhere. Single-line plain text edits even a blank query. A whole
value copied as GID can fill a blank place directly, as can a multiline
note. If the text is a document that's more than a line (a record,
a list, a cell), it's a
value, as it is with no line being typed: at the selection, in place of
what's there, the root of the document the text is, with the definitions
it brings that the document doesn't have, or the text itself.

Only a tagged structure supplies a document. -/
def pasted (m : Model) (text : String) (clip : Option Document) : Model :=
  match m.selection with
  | none => m
  | some sel =>
    let typing := match sel.editing with
      | some (.query typed _) =>
        !typed.text.isEmpty || sel.stage == .label ||
          (clip.isNone && !text.contains '\n' && !text.contains '\r')
      | some _ => true
      | none => false
    let built := (clip.bind (·.root)).any fun v => (lineOf v).isNone
    let insertText : String :=
      match (clip.bind (·.root)).bind lineOf with
      | some s => s
      | none => text
    match (if typing && !built then sel.editing else none) with
    | some e =>
      let inserted := if !e.picker && m.multiline sel then insertText
        else String.ofList (insertText.toList.takeWhile fun c => c != '\n' && c != '\r')
      if inserted.isEmpty && !insertText.isEmpty then m
      else clipboardEdit m sel ((m.typedIn sel e).put inserted) e.picker
    | none =>
    if sel.stage == Stage.label || !m.doc.writable m.library sel.path then m
    else
      let (v, cells) : Value × Std.ExtTreeMap CellId Value :=
        match clip.bind fun d => d.root.map (·, d.cells) with
        | some found => found
        | none => (plainValue text, {})
      -- The definitions it brings that the document hasn't, then the value.
      let brought : List Write := cells.foldr (init := m.labelWrites sel.path) fun c d (acc : List Write) =>
        if m.doc.cells.contains c then acc else .define c d :: acc
      if sel.stage == Stage.edge && brought.isEmpty && equal (m.at? sel.path) (some v) then m else
      match m.write (brought ++ [Write.set sel.path v]) with
      | some made => (made.unfolded sel.path).rest sel.path
      | none => m

/-- Typing ended: the line keeps what was written; a query goes, leaving
the value it was over, or the hole. -/
def stopTyping (m : Model) (sel : Selection) : Model :=
  if sel.stage == .label then m.rest sel.path
  else { m.selecting (some { sel with editing := none }) with typingRun := false }

def keyReturn : UInt32 := 13
def keyTab : UInt32 := 9
def keyEscape : UInt32 := 27
def keyBackspace : UInt32 := 127
def keyDelete : UInt32 := 63272
def keyLeft : UInt32 := 63234
def keyRight : UInt32 := 63235
def keyHome : UInt32 := 63273
def keyEnd : UInt32 := 63275

/-- A CR immediately before LF is part of the break. -/
private def rowText (lines : List String) (row : Nat) : String :=
  let line := lines.getD row ""
  if row + 1 < lines.length then (line.dropSuffix "\r").toString else line

def rowBoundary (f : Deui.Field) (last : Bool) : Nat :=
  if !f.text.contains '\n' then if last then f.text.length else 0
  else
    let (row, col) := lineColOf f.text f.caret
    let start := f.caret - col
    if last then start + (rowText (splitLines f.text) row).length else start

/-- Aim at the same horizontal position even after crossing a shorter
row. Choose the closest grapheme boundary on the destination row. -/
def moveToRow (r : Reading) (m : Model) (sel : Selection) (e : Editing)
    (f : Deui.Field) (lines : List String) (row col dest : Nat) (shift : Bool) : Model :=
  let goal := m.columnGoal.getD ((r.carets (rowText lines row)).getD col 0)
  let line := rowText lines dest
  let i := Deui.Breaks.nearest line (r.carets line) goal
  let caret := (lines.take dest).foldl (fun offset s => offset + s.length + 1) i
  let moved := e.moved caret (if shift then f.anchor else caret)
  { m.selecting (some { sel with editing := some moved }) with
    typingRun := false, columnGoal := some goal }

/-- What a key does to a line of text being edited, and what it copies; or
nothing, for a key that isn't the line's, or that would change nothing,
which is then whoever holds the line's to take (an arrow at the line's end
moves on from it). As the Rust version's line does:

- Left and Right step the caret, by a word with Ctrl (or Alt, which is
  Option on a Mac) and to the line's ends with Cmd; with nothing held and
  something selected, they go to that end of it. Home and End go to the
  ends of this row, or of the whole field with Ctrl. With Shift, what's
  selected reaches from where it was anchored.
- Backspace and Delete take away what's selected, or else what's before
  the caret and after: a character, a word with Ctrl or Alt, or to the end of the row
  with Cmd. Neither is the line's when it's empty.
- Ctrl+A selects all, when that's more than is selected; with Shift it
  selects nothing. Ctrl+C copies what's selected and Ctrl+X takes it away
  too, when something is.

Where a caret can stand, and where words are, is ICU's to say
(`Deui/Breaks.lean`). -/
def fieldKey (f : Deui.Field) (code mods : UInt32) : Option (Deui.Field × Option String) :=
  let held (m : UInt32) : Bool := Deui.App.Mods.has mods m
  let shift := held Deui.App.Mods.shift
  let action := held Deui.App.Mods.control || held Deui.App.Mods.super
  let line := held Deui.App.Mods.super
  let word := held Deui.App.Mods.control || held Deui.App.Mods.alt
  -- Where the caret would go back to, and on to: asked of ICU only by a
  -- key that goes there.
  let back (_ : Unit) : Nat :=
    if line then rowBoundary f false else if word then Deui.Breaks.wordStart f.text f.caret
    else Deui.Breaks.prev f.text f.caret
  let on (_ : Unit) : Nat :=
    if line then rowBoundary f true else if word then Deui.Breaks.wordEnd f.text f.caret
    else Deui.Breaks.next f.text f.caret
  let plain := !shift && !line && !word
  let moved (g : Deui.Field) : Option (Deui.Field × Option String) := if g == f then none else some (g, none)
  if code == keyLeft then moved (if f.selecting && plain then f.to f.lo else f.to (back ()) shift)
  else if code == keyRight then moved (if f.selecting && plain then f.to f.hi else f.to (on ()) shift)
  else if code == keyHome then some (f.to (if action then 0 else rowBoundary f false) shift, none)
  else if code == keyEnd then some (f.to (if action then f.text.length else rowBoundary f true) shift, none)
  else if code == keyBackspace then (if f.text.isEmpty then none else some (f.erase (back ()), none))
  else if code == keyDelete then (if f.text.isEmpty then none else some (f.erase (on ()), none))
  else if action && code == 'a'.toNat.toUInt32 then (if shift then moved f.collapse else moved f.all)
  else if action && code == 'c'.toNat.toUInt32 && f.selecting then some (f, some f.selected)
  else if action && code == 'x'.toNat.toUInt32 && f.selecting then some (f.put "", some f.selected)
  else none

/-- A line of text pressed, `x` pixels along it as it's drawn, where
`carets` says its carets stand: the line after the press, and what the
pointer holds while it stays down, the place pressed and which press of a
row it was. The first press puts the caret at the nearest place a caret
can stand, or with Shift reaches what's selected to it; the second selects
the word there, and the third the whole line. -/
def fieldPressed (f : Deui.Field) (carets : Array Nat) (x : Nat) (clicks mods : UInt32) : Deui.Field × (Nat × Nat) :=
  let i := Deui.Breaks.nearest f.text carets x
  (f.pressed i (Deui.Breaks.wordAt f.text i) clicks.toNat (Deui.App.Mods.has mods Deui.App.Mods.shift),
    (i, clicks.toNat))

/-- A line of text with the pointer, held down in it since `drag`, moved
to `x` pixels along it: what's selected reaches to the nearest place, or
after a second press to the end of the word there, the word pressed kept. -/
def fieldDragged (f : Deui.Field) (carets : Array Nat) (x : Nat) (drag : Nat × Nat) : Deui.Field :=
  let i := Deui.Breaks.nearest f.text carets x
  f.dragged (Deui.Breaks.wordAt f.text drag.1) i (Deui.Breaks.wordAt f.text i) drag.2

def keyF10 : UInt32 := 63245

/-! ## The pointer in text -/

/-- A press on something that shows `o`, if it's a line of text's to
take. `along` says of the text at a path, where that's drawn, where its
carets stand and how far along it the press was. On the text
being typed, it's the text's (`fieldPressed`). On a text, a number or a
name that isn't being typed in, it selects that and starts typing in it
with the same press, as a press on a line does in the Rust version: the
caret goes where the press was. A press beside the text, on its quotes,
goes to that end of it. -/
def pressedText (m : Model) (along : Path → String → Option (Array Nat × Nat)) (o : Occ) (clicks mods : UInt32) :
    Option Model :=
  let typed := m.selection.bind fun sel => sel.editing.bind fun e =>
    if sel.path == o.path then some (sel, e) else none
  match typed with
  | some (sel, e) =>
    -- Where the text isn't drawn, the caret stays where it is.
    let f := m.typedIn sel e
    (along sel.path f.text).map fun (carets, x) =>
      let (field, drag) := fieldPressed f carets x clicks mods
      { m.selecting (some { sel with editing := some (e.moved field.caret field.anchor) }) with
        drag := some drag, typingRun := false }
  | none =>
    if o.kind == .value && m.allowsLine o.path && m.doc.writable m.library o.path then
      ((m.at? o.path).bind lineOf).bind fun text =>
        -- Where the text isn't drawn, the caret goes to its end.
        let (field, drag) := match along o.path text with
          | some (carets, x) => fieldPressed ((Deui.Field.of text).to 0) carets x clicks mods
          | none => (.of text, (text.length, 1))
        let m := m.select o
        m.selection.map fun sel =>
          { m.selecting (some { sel with editing := some (.line field.caret field.anchor) }) with
            drag := some drag }
    else none

/-- The pointer moved to `x` pixels along the text being typed, where
`carets` says its carets stand, while it's held down there
(`fieldDragged`). Nothing, if that changes nothing. -/
def draggedTo (m : Model) (carets : Array Nat) (x : Nat) : Option Model :=
  m.drag.bind fun drag => m.selection.bind fun sel => sel.editing.bind fun e =>
    let f := m.typedIn sel e
    let field := fieldDragged f carets x drag
    if field == f then none
    else some (m.selecting (some { sel with editing := some (e.moved field.caret field.anchor) }))

/-- The digits that can be dragged. The preview and the press read
the same value and exclude read-only, raw and nonfinite numbers. -/
def scrubNumber (m : Model) (o : Occ) : Option (UInt64 × Bool) := do
  guard (o.kind == .value && m.preset != .raw)
  let v ← m.at? o.path
  let number ← match v.f64?, v.u64? with
    | some f, _ => if f.isFinite then some (f.toBits, true) else none
    | none, some n => some (n.toUInt64, false)
    | none, none => none
  guard (m.doc.writable m.library o.path)
  return number

/-- Start a 2D number scrub at device coordinates. -/
def scrubStart (m : Model) (o : Occ) (x y : Float) (d : Deui.Density) : Option Model :=
  (m.scrubNumber o).map fun number =>
    { m.selecting (some { path := o.path }) with
      scrub := some (Scrub.beginAt o.path x y d number.1 number.2), drag := none, typingRun := false }

/-- Show the active decimal places while dragging. Keep significant
digits already present when a vertical move makes the next step coarser. -/
private def scrubEditing (sc : Scrub) (motion : ScrubMotion) : Editing :=
  if !sc.isFloat then .line (toString motion.bits).length (rested := true) else
  let digits := Display.number (Float.ofBits motion.bits)
  let fraction := (digits.splitOn ".")[1]?
  let missing := motion.places - (fraction.getD "").length
  if missing == 0 then .line digits.length (rested := true)
  else .draft (.of (digits ++ (if fraction.isNone then "." else "") ++
    String.ofList (List.replicate missing '0')))

def scrubPreview (m : Model) (sc : Scrub) (motion : ScrubMotion) : Model :=
  let sel : Selection := { path := sc.path, editing := some (scrubEditing sc motion) }
  { m.selecting (some sel) with scrub := some { sc with motion } }

/-- A whole path can cross the threshold, change the number, then
return to it. Record that first change even if it happened within a
frame. Further movements that only adjust precision need no write. -/
def scrubCommit (m : Model) (sc : Scrub) (motion : ScrubMotion) : Option Model :=
  if !motion.dragging || !m.doc.writable m.library sc.path then none
  else if motion.bits == sc.motion.bits && motion.changed == sc.motion.changed then
    some (m.scrubPreview sc motion)
  else
    (m.write [.set (sc.path ++ [.key Kinds.bytes]) (.blob (Value.bytes8 motion.bits))]
      (typing := true)).map (·.scrubPreview sc motion)

/-- A batch makes at most one write. The press ended the previous
typing run, so the first write starts a new undo step. -/
def scrubTo (m : Model) (points : List Deui.App.Motion) : Option Model :=
  m.scrub.bind fun sc => m.scrubCommit sc (sc.travel points)

/-- A press in the path a prompt is asking for, `x` pixels along it, and
the pointer moved there while it's held down: as in a line of the
document. -/
def promptFieldPressed (m : Model) (carets : Array Nat) (x : Nat) (clicks mods : UInt32) : Model :=
  match m.prompt with
  | some (.path saving typed problem) =>
    let (field, drag) := fieldPressed typed carets x clicks mods
    { m with prompt := some (.path saving field problem), drag := some drag }
  | some (.browse b) =>
    let (field, drag) := fieldPressed b.query carets x clicks mods
    { m with prompt := some (.browse (b.typed field)), drag := some drag }
  | some (.appendNat draft) =>
    if m.appendAsked.isSome then m else
    let (field, drag) := fieldPressed draft.field carets x clicks mods
    { m with prompt := some (.appendNat (draft.withField field)), drag := some drag }
  | _ => m

def promptFieldDragged (m : Model) (carets : Array Nat) (x : Nat) : Option Model :=
  match m.prompt, m.drag with
  | some (.path saving typed problem), some drag =>
    let field := fieldDragged typed carets x drag
    if field == typed then none else some { m with prompt := some (.path saving field problem) }
  | some (.browse b), some drag =>
    let field := fieldDragged b.query carets x drag
    if field == b.query then none else some { m with prompt := some (.browse (b.typed field)) }
  | some (.appendNat draft), some drag =>
    let field := fieldDragged draft.field carets x drag
    if field == draft.field then none else some { m with prompt := some (.appendNat (draft.withField field)) }
  | _, _ => none

/-! ## Commands -/

/-- What's selected of the text being typed, if any is. -/
def typedSelected (m : Model) : Option String :=
  m.selection.bind fun sel => sel.editing.bind fun e =>
    let f := m.typedIn sel e
    if f.selecting then some f.selected else none

/-- The nearest kind with a projection definition, including one whose
projection failed to run. A missing field still has an enclosing record. -/
def projectionKind? (m : Model) : Option CellId := do
  guard m.preset.projected
  let sel ← m.selection
  go m.library m.doc.root sel.path none
where
  go (lib : Library) (value : Option Value) (path : Path) (outer : Option CellId) : Option CellId :=
    match value with
    | none => outer
    | some v =>
      let here := match v.kind? with
        | none => outer
        | some k =>
          match m.doc.lookup? lib k with
          | some d => if d.kind? == some Kinds.def_ && (d.field? Kinds.projection).isSome then some k else outer
          | none => outer
      match path with
      | [] => here
      | s :: rest =>
        let next := match v, s with
          | .cell c, .follow => m.doc.lookup? lib c
          | _, _ => v.pathStep? s
        go lib next rest here

/-- An explicit whole-record selection can be made into its first kinded
instance. A selected reference may target the record it actually names;
neither an imported record nor a typed value can be retyped by accident. -/
def kindDraft? (m : Model) : Option (Path × Location × Value) := do
  let sel ← m.selection
  guard (sel.stage == .edge && sel.editing.isNone)
  let path := if (m.at? sel.path matches some (.cell _)) then sel.path ++ [.follow] else sel.path
  guard (m.doc.writable m.library path)
  let place ← m.doc.location? path
  let value ← m.at? path
  let _ ← KindAuthoring.fields? value
  return (path, place, value)

/-- From a selected part or whole record, find the nearest authored
kind's real definition. The path through the (possibly not displayed)
`isa` field is an ordinary graph address, not a copy of the definition.
A library definition is deliberately not an editable target. -/
def kindTarget? (m : Model) : Option Display.Focus := do
  let sel ← m.selection
  guard (sel.stage == .edge && !(sel.editing.any (·.picker)))
  let floor := m.focus.map (·.path.length) |>.getD 0
  let candidates := (List.range (sel.path.length + 1 - floor)).map fun i => sel.path.take (sel.path.length - i)
  let (path, kind) ← candidates.findSome? fun path => do
    let path := if m.at? path matches some (.cell _) then path ++ [.follow] else path
    let kind ← (m.at? path).bind Value.kind?
    guard ((m.doc.lookup? m.library kind).bind Value.kind? == some Kinds.def_)
    guard ((m.doc.definition? kind).isSome || m.extraLib.val.any (·.1 == kind))
    return (path, kind)
  let target := path ++ [.key Kinds.isa, .follow]
  guard (m.doc.writable m.library target)
  let place ← m.doc.location? target
  guard (place.start == .cell kind && (m.doc.definition? kind).isSome)
  let focus : Display.Focus := ⟨target, place⟩
  guard (m.focus != some focus)
  return focus

/-- Paired authoring is navigation to the same local kind, not a second
projection designer or a document write. Don't replace an already open
kind pane, or move focus during an unfinished draft or active gesture. -/
def kindBesideTarget? (m : Model) : Option Display.Focus := do
  let sel ← m.selection
  guard (sel.editing.all (·.inLine) && m.prompt.isNone &&
    m.drag.isNone && m.scrub.isNone && m.viewDrag.isNone)
  let target ← m.kindTarget?
  guard (!(m.otherFocus.any fun other =>
    other.place == target.place && m.doc.location? other.path == some other.place))
  return target

/-- A projection can be seeded from either the nearest instance's
authored kind or a selected real kind definition. In both cases the
actual local cell is the target, not an instance or a copied schema. -/
private def writableKindTarget? (m : Model) : Option (Display.Focus × Value) := do
  let sel ← m.selection
  guard (sel.stage == .edge && sel.editing.all (·.inLine) &&
    m.drag.isNone && m.scrub.isNone && m.viewDrag.isNone)
  let floor := m.focus.map (·.path.length) |>.getD 0
  let candidates := (List.range (sel.path.length + 1 - floor)).map fun i => sel.path.take (sel.path.length - i)
  let direct := candidates.findSome? fun path => do
    let path := if m.at? path matches some (.cell _) then path ++ [.follow] else path
    let place ← m.doc.location? path
    let .cell id := place.start | none
    guard place.steps.isEmpty
    let value ← m.doc.definition? id
    guard (value.kind? == some Kinds.def_ && m.at? path == some value)
    return (⟨path,place⟩ : Display.Focus)
  let target ← direct <|> m.kindTarget?
  let .cell id := target.place.start | none
  guard (target.place.steps.isEmpty && m.doc.location? target.path == some target.place &&
    m.doc.writable m.library target.path)
  let definition ← m.doc.definition? id
  guard (m.at? target.path == some definition)
  return (target,definition)

def starterTarget? (m : Model) : Option (Display.Focus × List CellId) := do
  let (target,definition) ← m.writableKindTarget?
  let fields ← ProjectionStarter.declared? definition
  return (target,fields)

/-- The action changes one ordinary field on an actual local kind.
It is not an editor mode or a new syntax. A malformed profile is also
explicitly removable, but never falls back while it remains declared. -/
def portableTarget? (m : Model) (enable : Bool) : Option Display.Focus := do
  guard (m.nativeLibraries && !LeanData.compilerGraphMarked m.doc)
  let (target,definition) ← m.writableKindTarget?
  let marked := (definition.field? Kinds.projectionProfile).isSome
  guard (if enable then !marked && (definition.field? Kinds.projection).isSome else marked)
  return target

def setPortableProjection (r : Reading) (m : Model) (enable : Bool) : Model :=
  match m.portableTarget? enable with
  | none => m
  | some target =>
    let path := target.path ++ [.key Kinds.projectionProfile]
    let edit := if enable then Write.set path (.cell Kinds.portableProjectionV1) else Write.delete path
    match m.write [edit] with
    | none => m
    | some made =>
      match m.selection with
      | some sel => { restDrawn r made sel.path with reveal := true }
      | none => made

/-- Install exactly one ordinary projection field. Selection remains on
the originating occurrence (or its nearest drawn ancestor); all existing
instances and the kind declaration remain intact. -/
def createProjectionStarter (r : Reading) (m : Model) : Model :=
  match m.starterTarget? with
  | none => m
  | some (target, fields) =>
    let layout := ProjectionStarter.layout (m.doc.shown m.library) fields
    match m.write [.set (target.path ++ [.key Kinds.projection]) layout] with
    | none => m
    | some made =>
      match m.selection with
      | some sel => { restDrawn r made sel.path with reveal := true }
      | none => made

theorem starter_noTarget (r : Reading) (m : Model) (h : m.starterTarget? = none) :
    createProjectionStarter r m = m := by
  simp [Model.createProjectionStarter, h]

/-- The nearest list occurrence containing the explicit selection.
An edit cannot escape the focus of either independent pane. -/
structure MoveSite where
  path : Path
  holder : Location
  previous : Position
  entries : Elements
  selected : Path

/-- A generic list edit may operate in ordinary graph data. Compiler
source/AST ownership is different: active command order, syntax, anchors
and every actual local cell that those roots reach belong to the checked
source operations. Refuse aliases to that storage as well as canonical
occurrences. Unknown schema or unclassified paths fail closed. -/
def sourceListAllowed (m : Model) (path : Path) (holder : Location) : Bool :=
  if !LeanData.compilerGraphMarked m.doc then true
  else if !LeanData.isAuthoritative m.doc then false
  else match path.head? with
    | some (.key key) =>
      if LeanData.compilerRootFields.contains key then false
      else if !(m.doc.lookup? Builtin.library key).any (fun v => (v.field? Kinds.name).any (·.text?.isSome)) then false
      else match holder.start with
        | .root => true
        | .cell id =>
          -- A path through an ordinary extra field can still alias a
          -- compiler-owned cell. The common source path rejects above;
          -- only an otherwise-ordinary alias needs this closure walk.
          if !(m.doc.definition? id).isSome ||
              ((m.doc.definition? id).bind Value.kind?).any
                ([LeanData.block, LeanData.node, LeanData.leaf].contains ·) then false
          else
            let roots := LeanData.compilerRootFields.flatMap fun k =>
              k :: ((m.doc.root.bind (·.field? k)).map GidText.mentions).getD []
            !(reach m.doc roots).contains id
    | _ => false

theorem sourceListAllowed_unmarked (m : Model) (path : Path) (holder : Location)
    (h : LeanData.compilerGraphMarked m.doc = false) :
    m.sourceListAllowed path holder = true := by simp [sourceListAllowed, h]

theorem sourceListAllowed_compilerRoot (m : Model) (key : CellId) (rest : Path)
    (holder : Location) (marked : LeanData.compilerGraphMarked m.doc = true)
    (protectedKey : LeanData.compilerRootFields.contains key = true) :
    m.sourceListAllowed (.key key :: rest) holder = false := by
  have mem : key ∈ LeanData.compilerRootFields := List.contains_iff_mem.mp protectedKey
  simp [sourceListAllowed, marked, mem]

def moveSite? (m : Model) (later : Bool) : Option MoveSite := do
  let sel ← m.selection
  guard (sel.stage == .edge && sel.editing.all (·.inLine))
  guard (m.drag.isNone && m.scrub.isNone && m.viewDrag.isNone)
  let _ ← m.at? sel.path
  let (previous, i) ← sel.path.zipIdx.reverse.findSome? fun
    | (.element p, i) => some (p, i)
    | _ => none
  let path := sel.path.take i
  guard (m.focus.all fun f => f.path.isPrefixOf path)
  guard (m.doc.writable m.library path)
  let holder ← m.doc.location? path
  guard (m.sourceListAllowed path holder)
  let some (.list entries) := m.at? path | none
  let index ← entries.indexOf? previous
  guard (if later then index + 1 < entries.size else 0 < index)
  guard (!(m.focus.any fun f => ListReorder.touches m.doc holder previous f.path))
  guard (!(m.otherFocus.any fun f => ListReorder.touches m.doc holder previous f.path))
  return ⟨path, holder, previous, entries, sel.path⟩

/-- A single history step moves only the occurrence, preserving its
contents, selection and explicit disclosure state under the new address. -/
def moveList (r : Reading) (m : Model) (later : Bool) : Model :=
  match m.moveSite? later with
  | none => m
  | some site =>
    match ListReorder.move? site.entries site.previous later with
    | none => m
    | some moved =>
      match m.write [.set site.path (.list moved.entries)] with
      | none => m
      | some made =>
        let folds : PaneFolds := {
          left := ListReorder.moveFolds m.doc site.holder site.previous moved.position m.folds.left
          right := ListReorder.moveFolds m.doc site.holder site.previous moved.position m.folds.right }
        let folded := made.change (.folds folds)
        let path := ListReorder.readdress m.doc site.holder site.previous moved.position site.selected
        { restDrawn r folded path with reveal := true, columnGoal := none }

/-- A new label belongs to the record at the selection itself. The
notebook at the root and its entries list have no enclosing marks. -/
def parentPath? (m : Model) : Option Path := do
  let sel ← m.selection
  guard (sel.stage == .label || !sel.path.isEmpty)
  let parent := if sel.stage == .label then sel.path else sel.path.dropLast
  guard (parent.length ≥ 2 || (Display.notebookEntries? m.doc.root).isNone ||
    Display.authoredNotebook m.doc m.extraLib.val)
  return parent

/-- Inspect a selected value at its original path. On a cell or its name
the interesting part is the definition, even if the cell is folded. -/
def focusTarget? (m : Model) : Option Display.Focus := do
  let sel ← m.selection
  guard (sel.stage == .edge && !(sel.editing.any (·.picker)))
  let v ← m.at? sel.path
  let path := match v with
    | .cell c => if (m.doc.lookup? m.library c).isSome then sel.path ++ [.follow] else sel.path
    | _ => if m.selectedCell.isSome then sel.path.dropLast else sel.path
  guard (!path.isEmpty)
  return ⟨path, ← m.doc.location? path⟩

/-- A newly opened split starts with the same folds on both sides. -/
def splitting (m : Model) : Model :=
  m.change (.folds ⟨m.folds.left, m.folds.left⟩)

/-- Inspect an exact existing focus in the inactive pane. Preserve the
active occurrence, and use the suggested view only for a new split.
An inactive pane has no current selection of its own; a caller may
choose a return path when that path belongs to its old view. -/
def openFocusBeside (m : Model) (f : Display.Focus) (initial : Preset)
    (returnSelection : Option Path) : Model :=
  let opened := if m.split.isNone then m.splitting else m
  { opened with
    split := some (m.split.getD (initial, false)), otherFocus := some f,
    otherTrail := if m.otherFocus == some f then m.otherTrail
      else ⟨m.otherFocus, returnSelection⟩ :: m.otherTrail }

theorem openFocusBeside_identity (m : Model) (f : Display.Focus) (initial : Preset)
    (returnSelection : Option Path) :
    let made := m.openFocusBeside f initial returnSelection
    made.doc = m.doc ∧ made.undo = m.undo ∧ made.redo = m.redo ∧
      made.selection = m.selection ∧ made.focus = m.focus ∧
      made.dirty = m.dirty ∧ made.documentRevision = m.documentRevision := by
  unfold openFocusBeside
  cases hs : m.split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Change the active view without changing the document or its history. -/
def switched (m : Model) (other : Preset) (right : Bool) : Model :=
  { (m.change (.preset other)).change (.focus m.otherFocus) with
    split := some (m.preset, !right), otherFocus := m.focus, trail := m.otherTrail, otherTrail := m.trail }

/-- The current view and its selection, for returning without undoing
anything that happened in the meantime. -/
def here (m : Model) : Visit := ⟨m.focus, m.selection.map (·.path)⟩

def visit (r : Reading) (m : Model) (dest : Visit) (trail : List Visit) : Model :=
  let moved := { m.change (.focus dest.focus) with trail, reveal := true, typingRun := false }
  match dest.selection with
  | some path => restDrawn r moved path
  | none => moved.selecting none

/-- Check a return address against today's document. A focused path
must still lead to its original storage. A selection can survive a
change of value, but its path must still exist. -/
def _root_.Progred.Visit.available (v : Visit) (doc : Document) (extra : Library) : Bool :=
  v.focus.all (fun f => (f.value? doc extra).isSome) &&
    v.selection.all (fun path => (doc.find? (Library.merge extra Builtin.library) path).isSome)

/-- Skip deleted places when going back. Until the jump, undoing a
deletion can make a place available again. A focused pane always
has a way back to the whole document. -/
def backTrail (m : Model) : List Visit :=
  match m.trail.dropWhile (fun v => !v.available m.doc m.extraLib.val) with
  | [] => if m.focus.isSome then [⟨none, none⟩] else []
  | live => live

def goBack (r : Reading) (m : Model) : Model :=
  match m.backTrail with
  | [] => m
  | previous :: trail => visit r m previous trail

/-- A focused definition is itself a place to ask for references, even
when its name is not currently selected. -/
def referenceCell? (m : Model) : Option CellId :=
  m.selectedCell <|> do
    let f ← m.focus
    let .cell c := f.place.start | none
    guard (f.place.steps.isEmpty && (f.value? m.doc m.extraLib.val).isSome)
    return c

def definitionTarget? (m : Model) : Option Display.Focus := do
  let c ← m.selectedCell
  let ref ← m.focusTarget?
  guard (ref.place.start == .cell c)
  let f := (Graph.sourceDeclaration? m c).getD ref
  guard (m.focus != some f)
  return f

/-- The key of the selected field, independent of any cell its value names. -/
def selectedField? (m : Model) : Option CellId := do
  let sel ← m.selection
  guard (sel.stage != .label)
  let some (.key c) := sel.path.getLast? | none
  let some (.record _) := m.at? sel.path.dropLast | none
  guard (m.doc.lookup? m.library c).isSome
  return c

def inspectField (m : Model) (c : CellId) : Model :=
  { m with prompt := some (.browse { view := .definition c }), menu := none,
           drag := none, scrub := none, typingRun := false }

def goDefinition (r : Reading) (m : Model) : Model :=
  match m.definitionTarget? with
  | some f =>
    let selection := if (m.at? f.path).bind Value.kind? == some LeanData.block then none else some f.path
    visit r m ⟨some f, selection⟩ (m.here :: m.trail)
  | none =>
    match m.selectedCell with
    | some c => { m with prompt := some (.browse { view := .definition c }) }
    | none => m

/-- A browser response can update the search or visit a real occurrence.
A jump closes the browser. Nothing here is a document write. -/
structure BrowseReply where
  browser : Browser
  visit : Option Visit := none
  copy : Option String := none
  paste : Bool := false
  source : Option OpenRequest := none
  check : Bool := false
  equationSwap : Option LeanEquationEdit.Request := none
  equationInsert : Option LeanEquationEdit.InsertRequest := none

def browseReply (r : Reading) (m : Model) (answer : BrowseReply) : Model :=
  match answer.visit with
  | some dest =>
    let trail := if answer.browser.view == .outline && m.focus == dest.focus then m.trail
      else m.here :: m.trail
    visit r { m with prompt := none, drag := none } dest trail
  | none =>
    { m with prompt := some (.browse answer.browser), menu := none, drag := none,
             copied := answer.copy.map Clip.plain <|> m.copied, pasteAsked := answer.paste || m.pasteAsked,
             openAsked := answer.source <|> m.openAsked,
             checkAsked := answer.check || m.checkAsked,
             equationSwapAsked := answer.equationSwap <|> m.equationSwapAsked,
             equationInsertAsked := answer.equationInsert <|> m.equationInsertAsked }

def browseRows (m : Model) (b : Browser) : List Graph.Row :=
  if let .equationInsertDraft owner target revision kind := b.view then
    if Graph.draftOwner? m kind == some owner && revision == m.documentRevision &&
      LeanEquationEdit.validFor kind b.query.text &&
      (m.doc.definition? owner).any (fun v => LeanEquationEdit.targetExists v target kind) then
      [⟨if kind == .term then "Replace and check" else "Insert and check",
        if kind == .term then "One complete Lean term" else "One actual Lean equation",
        .insertEquation ⟨owner,target,b.query.text,revision,kind⟩, some owner⟩]
    else []
  else if b.view == .sourceWorkspacePath then
    if m.nativeSource && !b.query.text.trimAscii.isEmpty then
      [⟨"Trust & open folder", "", .openSourceRoot b.query.text, none⟩]
    else []
  else
  let rows := Graph.rows m b.view
  let query := b.query.text
  if query.isEmpty || !b.view.searchable then rows else
    let operator := (m.operatorFor? query).map (·.id)
    let scores := rows.filterMap fun row => do
      if row.name == query || row.cell.any (·.hex == query) then return (row, 0)
      if operator.isSome && row.cell == operator then return (row, 1)
      if let some rank := matchRank query row.name then return (row, rank + 2)
      let q := query.toLower
      let detail := if row.cell.isSome then (row.detail.splitOn "…").headD "" else row.detail
      if let .showUse u := row.target then
        guard ((u.key && "field name".contains q) || (u.preview m).text.toLower.contains q)
        return (row, 5)
      guard (detail.toLower.contains q || (q.length ≥ 5 && row.cell.any (·.hex.contains q)))
      return (row, 5)
    (scores.mergeSort (fun a b => a.2 ≤ b.2)).map Prod.fst

/-- Prefer a use in the whole document. If a projection hides it, show
the containing value in its own view instead. -/
def useVisit (r : Reading) (m : Model) (path : Path) : Visit :=
  let whole := (m.change (.focus none)).rest path
  let holder := path.dropLast
  let focus := if r.drawn whole then none else
    (m.doc.location? holder).map fun place => (⟨holder, place⟩ : Display.Focus)
  ⟨focus, some path⟩

def chooseRow (r : Reading) (m : Model) (b : Browser) (index : Nat) : BrowseReply :=
  match (m.browseRows b)[index]? with
  | none => { browser := b }
  | some row =>
    let b := { b with choice := index }
    match row.target with
    | .inspect (.rename c) =>
      let field := (Deui.Field.of ((Graph.editableName? m c).getD "")).all
      { browser := { b.enter (.rename c) with query := field } }
    | .inspect view => { browser := b.enter view }
    | .openDefinition f =>
      let selection := if b.view == .outline || b.view.isCheck then none else some f.path
      { browser := b, visit := some ⟨some f, selection⟩ }
    | .showUse u => { browser := b, visit := some (useVisit r m u.path) }
    | .copy text => { browser := b, copy := some text }
    | .openSource path => { browser := { b with problem := none }, source := some (.source path) }
    | .openSourceRoot path => { browser := { b with problem := none }, source := some (.sourceRoot path) }
    | .openSourceFile path => { browser := { b with problem := none }, source := some (.sourceFile path) }
    | .runCheck => { browser := b, check := m.nativeCheck && LeanData.isAuthoritative m.doc }
    | .swapEquations req => { browser := { b with problem := none }, equationSwap := some req }
    | .insertEquationBefore owner target kind =>
      let entered := b.enter (.equationInsertDraft owner target m.documentRevision kind)
      let previous := (m.doc.definition? owner).bind (fun v => LeanEquationEdit.findTermSite v target)
      { browser := if kind == .term then {entered with query := (Deui.Field.of (previous.map (·.text) |>.getD "")).all} else entered }
    | .insertEquation req => { browser := { b with problem := none }, equationInsert := some req }
    | .messageLine => { browser := b }

def browserBack : Nat := 3
def browserCatalog : Nat := 4
def browserLibraries : Nat := 5
def browserSourceFolder : Nat := 6
def browserRow : Nat := 10

def sourceFolderBrowser (m : Model) : Browser :=
  { view := .sourceWorkspacePath,
    query := (Deui.Field.of (m.sourceFolder.getD m.sourceBase)).all }

def browsePressed (r : Reading) (m : Model) (b : Browser) (on : Nat) : BrowseReply :=
  if on == browserBack then { browser := b.back }
  else if on == browserCatalog then { browser := b.enter .catalog }
  else if on == browserLibraries then { browser := b.enter .libraries }
  else if on == browserSourceFolder && b.view == .sourceWorkspace && m.nativeSource then
    { browser := m.sourceFolderBrowser }
  else if on >= browserRow then chooseRow r m b (on - browserRow)
  else { browser := b }

/-- Scrolling moves the visible range, keeping the keyboard choice within it. -/
def browseWheel (m : Model) (b : Browser) (capacity : Nat) (dy : Float) : Model :=
  let count := (m.browseRows b).length
  let first := b.firstRow capacity count
  let amount := max 1 (dy.abs * 2).toUInt64.toNat
  let start := if dy > 0 then first - amount else min (count - capacity) (first + amount)
  let choice := min (start + capacity - 1) (max b.choice start)
  { m with prompt := some (.browse { b with choice, start }) }

def browseKey (r : Reading) (m : Model) (b : Browser) (code mods : UInt32) : BrowseReply :=
  let command := Deui.App.Mods.has mods Deui.App.Mods.control || Deui.App.Mods.has mods Deui.App.Mods.super
  let edit (_ : Unit) : BrowseReply :=
    if command && code == 'v'.toNat.toUInt32 then { browser := b, paste := true }
    else match fieldKey b.query code mods with
      | some (field, copy) => { browser := b.typed field, copy }
      | none => { browser := b }
  if b.view matches .sourceLoading _ _ _ | .fileLoading _ _ _ | .equationSwapWorking _ _ | .equationInsertWorking _ _ then { browser := b }
  else if b.view == .checkLean || (b.view matches .sourceFile _) then
    if code == keyReturn then chooseRow r m b b.choice else { browser := b }
  else if b.view == .sourceWorkspacePath then
    if code == keyReturn then chooseRow r m b b.choice else edit ()
  else if b.view matches .rename _ | .defineKind _ _ _ then edit ()
  else if code == keyReturn then chooseRow r m b b.choice
  else if code == keyUp || code == keyDown then
    let last := (m.browseRows b).length - 1
    let choice := if code == keyUp then b.choice - 1 else min last (b.choice + 1)
    { browser := { b with choice } }
  else if code == keyBackspace && b.query.text.isEmpty || command && code == '['.toNat.toUInt32 then
    { browser := b.back }
  else if code == keyTab then
    if b.view == .outline || b.view == .sourceWorkspace || b.view.isCheck || (b.view matches .equationSwap _ | .equationInsert _ _ | .equationInsertDraft _ _ _ _) then
      { browser := { b with choice := min ((m.browseRows b).length - 1) (b.choice + 1) } }
    else { browser := b.enter (if b.view == .libraries then .catalog else .libraries) }
  else if b.view.searchable then edit () else { browser := b }

/-- Select a field first, unless its entire contents are already selected.
An empty field has no text to select. -/
def selectText? (m : Model) : Option Selection := do
  let sel ← m.selection
  let e ← sel.editing
  let field := m.typedIn sel e
  guard (field.lo != 0 || field.hi != field.text.length)
  let all := field.all
  return { sel with editing := some (e.moved all.caret all.anchor) }

def paneRoot (m : Model) : Path := (m.focus.map (·.path)).getD []

/-- Only a native host can offer the checked compiler action. An imported
source snapshot or a focused declaration is not a module-end authoring site. -/
def canAppendNat (m : Model) : Bool :=
  m.nativeAppend && !m.sourceOnly && LeanData.isAuthoritative m.doc && m.focus.isNone

/-- Whether a command would do anything now: a menu shows the ones that
wouldn't dimmed, and doesn't take them. -/
def can (m : Model) : Command → Bool
  | .new | .open_ | .example _ | .save | .saveAs | .quit => true
  | .exportLean => m.nativeExport && !m.sourceOnly && LeanData.isAuthoritative m.doc && m.exportAsked.isNone
  | .exportLibrary => m.exportAsked.isNone && (StaticLibrary.target? m).isSome
  | .undo => !m.undo.isEmpty
  | .redo => !m.redo.isEmpty
  | .copy => (m.selection.bind fun sel => m.at? sel.path).isSome || m.typedSelected.isSome
  | .cut =>
    match m.selection with
    | some sel =>
      match sel.editing with
      | some e =>
        (m.typedIn sel e).selecting ||
          (!e.picker && sel.stage == .edge && m.doc.writable m.library sel.path && (m.at? sel.path).isSome)
      | none => sel.stage == .edge && m.doc.writable m.library sel.path && (m.at? sel.path).isSome
    | none => false
  | .paste => m.selection.isSome
  | .selectParent => m.parentPath?.isSome
  | .selectAll => m.selectText?.isSome || (m.at? m.paneRoot).isSome
  | .collapse => (m.foldTarget? true).isSome
  | .expand => (m.foldTarget? false).isSome
  | .toggleProjection => m.projectionKind?.isSome
  | .presetAll => m.preset != .all
  | .presetPlain => m.preset != .plain
  | .presetRaw => m.preset != .raw
  | .openBeside => m.focusTarget?.isSome
  | .goDefinition => m.selectedCell.isSome
  | .fieldDefinition => m.selectedField?.isSome
  | .goBack => !m.backTrail.isEmpty
  | .findUses => m.referenceCell?.isSome
  | .browseCells => true
  | .splitPane => true
  | .switchPane => m.split.isSome
  | .appendNat => m.canAppendNat && m.appendAsked.isNone
  | .swapEquations => (Graph.equationOwner? m).isSome && m.equationSwapAsked.isNone
  | .insertEquation => (Graph.equationOwner? m).isSome && m.equationInsertAsked.isNone
  | .replaceTerm => (Graph.draftOwner? m .term).isSome && m.equationInsertAsked.isNone
  | .checkLean => m.nativeCheck && !m.sourceOnly && LeanData.isAuthoritative m.doc && !m.checkAsked
  | .sourceWorkspace | .import_ => m.nativeSource
  | .attachLibrary => m.nativeLibraries && !m.sourceOnly && !LeanData.compilerGraphMarked m.doc && m.libraryDraft.isNone
  | .reloadLibraries => m.nativeLibraries && !m.sourceOnly && !LeanData.compilerGraphMarked m.doc && m.libraryDraft.isNone &&
      ((m.doc.root.bind (·.field? Kinds.libraries)).isSome ||
        (m.doc.root.bind (·.field? Kinds.staticLibraries)).isSome ||
        PortableOwnership.hasReferences m.doc || !m.documentSources.isEmpty)
  | .browseOutline => (Display.notebookEntries? m.doc.root).isSome
  | .defineKind => m.kindDraft?.isSome
  | .createProjectionStarter => m.starterTarget?.isSome
  | .makePortableProjection => (m.portableTarget? true).isSome
  | .clearPortableProjection => (m.portableTarget? false).isSome
  | .editKind => m.kindTarget?.isSome
  | .editKindBeside => m.kindBesideTarget?.isSome
  | .moveEarlier => (m.moveSite? false).isSome
  | .moveLater => (m.moveSite? true).isSome

/-- The model asking the platform for a file, to save to or to open,
starting from a folder or file. -/
def askingFile (m : Model) (saving : FileIntent) (from_ : String) : Model :=
  { m with prompt := some (.file saving from_ false) }

/-- The model asking for a file's path in the window instead, with what to
begin from typed in already, and why the platform wasn't asked, if that's
worth saying. -/
def askingPath (m : Model) (saving : FileIntent) (text : String) (problem : Option String := none) : Model :=
  { m with prompt := some (.path saving (.of text) problem) }

/-- A file's name, without the folders it's in. -/
def nameOf (file : String) : String := (file.splitOn "/").getLastD file

/-- The folder a file is in, with the stroke after it; nothing, for a file
that's named without one. -/
def folderOf (file : String) : String :=
  match (file.splitOn "/").dropLast with
  | [] => ""
  | parts => "/".intercalate parts ++ "/"

/-- A command that loses the changes not saved, gone on with: a new
document, opening a file or example, or leaving the editor. -/
def discarding (m : Model) : Command → Model
  | .new => m.opened {} none
  | .example which => { m with openAsked := some (.example which) }
  | .sourceWorkspace =>
    { m with prompt := some (.browse (if m.sourceModules.isEmpty then m.sourceFolderBrowser
      else { view := .sourceWorkspace })) }
  | .open_ => m.askingFile .open_ ((m.file.map folderOf).getD "")
  | .import_ => m.askingFile .import_ ((m.file.map folderOf).getD m.sourceBase)
  | .quit => { m with quitAsked := true }
  | _ => m

/-- In `Raw` preset, clear any active `.line` caret since literals render as
ordinary `{…}` records rather than inline text fields. -/
def dropRawLine (m : Model) : Model :=
  match m.preset, m.selection with
  | .raw, some sel =>
    match sel.editing with
    | some (.line _ _ _) => m.selecting (some { sel with editing := none })
    | _ => m
  | _, _ => m

/-- If a preset change hides the current selection (e.g. an `isa` label when
switching from `Raw` to `All`) or enters `Raw` while a `.line` caret is active,
clear the caret and rest on the nearest drawn ancestor. -/
def restIfHidden (r : Reading) (m : Model) : Model :=
  let m := dropRawLine m
  match m.selection with
  | some sel => if r.drawn m then m else restDrawn r m sel.path
  | none => m

/-- Offer the imported module's ordinary graph filename. An unsaved
compiler graph should not start the Save dialog at an extension it
cannot use; no file is assigned or overwritten until Save is confirmed. -/
def suggestedSaveName (m : Model) : String :=
  if LeanData.isAuthoritative m.doc then
    let name := (LeanData.sourcePath? m.doc).map nameOf |>.getD ""
    if name.endsWith ".lean" then name ++ ".gid" else "untitled.lean.gid"
  else if let some source := LeanData.sourcePath? m.doc then
    nameOf source ++ ".snapshot.gid"
  else "untitled.gid"

/-- A command done, whether a key asked for it or a menu. One that would
lose changes not saved asks first. Saving a document that has no file asks
where to, as saving it as another does. -/
def perform (r : Reading) (m : Model) : Command → Model
  | .example which =>
    if m.dirty then { m with prompt := some (.discard (.example which) false) }
    else m.discarding (.example which)
  | .import_ =>
    if !m.can .import_ then m
    else if m.dirty then { m with prompt := some (.discard .import_ false) }
    else m.discarding .import_
  | .attachLibrary =>
    if m.can .attachLibrary then
      { m.askingFile .attachLibrary ((m.file.map folderOf).getD "") with
        libraryDraft := some m.captureLibrary }
    else m
  | .reloadLibraries =>
    if m.can .reloadLibraries then
      { m with openAsked := some .reloadLibraries, libraryDraft := some m.captureLibrary }
    else m
  | .sourceWorkspace =>
    if !m.can .sourceWorkspace then m
    else if m.dirty then { m with prompt := some (.discard .sourceWorkspace false) }
    else m.discarding .sourceWorkspace
  | .browseOutline =>
    if m.can .browseOutline then { m with prompt := some (.browse { view := .outline }) } else m
  | .defineKind =>
    match m.kindDraft? with
    | some (path, place, expected) => {m with prompt := some (.browse {view := .defineKind path place expected})}
    | none => m
  | .createProjectionStarter => createProjectionStarter r m
  | .makePortableProjection => setPortableProjection r m true
  | .clearPortableProjection => setPortableProjection r m false
  | .editKind =>
    match m.kindTarget? with
    | some f => visit r m ⟨some f, none⟩ (m.here :: m.trail)
    | none => m
  | .editKindBeside =>
    match m.kindBesideTarget? with
    | some f => m.openFocusBeside f .all none
    | none => m
  | .moveEarlier => moveList r m false
  | .moveLater => moveList r m true
  | .new => if m.dirty then { m with prompt := some (.discard .new false) } else m.discarding .new
  | .open_ => if m.dirty then { m with prompt := some (.discard .open_ false) } else m.discarding .open_
  | .quit => if m.dirty then { m with prompt := some (.discard .quit false) } else m.discarding .quit
  | .save =>
    match m.file with
    | some file => { m with saveAsked := some file }
    | none => m.askingFile .save m.suggestedSaveName
  | .saveAs => m.askingFile .save (m.file.getD m.suggestedSaveName)
  | .exportLibrary =>
    if m.can .exportLibrary then
      match StaticLibrary.target? m with
      | none => m
      | some id =>
        let name := StaticLibrary.suggestedName m id
        let portable := m.sourceOnly || (m.doc.definition? id).any (fun d =>
          (PortableOwnership.profile? d).isSome)
        let kind := if portable then ExportKind.portableLibrary id else .staticLibrary id
        let name := if portable then (name.dropEnd 12).toString ++ ".portable.gid" else name
        m.askingFile (.export_ kind m.documentRevision)
          ((m.file.map folderOf).getD "" ++ name)
    else m
  | .exportLean =>
    if m.can .exportLean then
      let imported := (LeanData.sourcePath? m.doc).map nameOf |>.getD "untitled.lean"
      let stem := if imported.endsWith ".lean" then (imported.dropEnd 5).toString else imported
      m.askingFile (.export_ .leanSource m.documentRevision) ((m.file.map folderOf).getD "" ++ stem ++ ".export.lean")
    else m
  | .undo => restStepped r m.undone
  | .redo => restStepped r m.redone
  -- With some of the text being typed selected, that's what's copied or
  -- cut; else the value at the selection, a line being typed in too.
  | .copy => { m with copied := m.typedSelected.map Clip.plain <|> (clipping m).map Clip.gid }
  | .paste => { m with pasteAsked := true }
  | .selectAll =>
    match m.selectText? with
    | some sel => { m.selecting (some sel) with typingRun := false }
    | none =>
      let root := m.rest m.paneRoot
      if (m.at? m.paneRoot).isSome && r.drawn root then root else m
  | .selectParent =>
    match m.parentPath? with
    | none => m
    | some path =>
      let parent := restDrawn r m path
      if parent.selection.isSome then parent else m
  | .collapse => m.setFold true
  | .expand => m.setFold false
  | .toggleProjection =>
    match m.projectionKind? with
    | none => m
    | some k => restIfHidden r (m.change (.preset (m.preset.toggle k)))
  | .presetAll => restIfHidden r (m.change (.preset .all))
  | .presetPlain => restIfHidden r (m.change (.preset .plain))
  | .presetRaw => restIfHidden r (m.change (.preset .raw))
  | .goBack => goBack r m
  | .goDefinition => goDefinition r m
  | .fieldDefinition =>
    match m.selectedField? with
    | some c => m.inspectField c
    | none => m
  | .browseCells => { m with prompt := some (.browse {}) }
  | .appendNat => if m.can .appendNat then { m with prompt := some (.appendNat {}) } else m
  | .swapEquations =>
    match Graph.equationOwner? m with
    | some owner => if m.can .swapEquations then {m with prompt := some (.browse {view := .equationSwap owner})} else m
    | none => m
  | .insertEquation =>
    match Graph.equationOwner? m with
    | some owner => if m.can .insertEquation then {m with prompt := some (.browse {view := .equationInsert owner .equation})} else m
    | none => m
  | .replaceTerm =>
    match Graph.draftOwner? m .term with
    | some owner => if m.can .replaceTerm then {m with prompt := some (.browse {view := .equationInsert owner .term})} else m
    | none => m
  | .checkLean => if m.can .checkLean then { m with prompt := some (.browse { view := .checkLean }) } else m
  | .findUses =>
    match m.referenceCell? with
    | none => m
    | some c => { m with prompt := some (.browse { view := .references c }) }
  | .openBeside =>
    match m.focusTarget? with
    | none => m
    | some f =>
      m.openFocusBeside f m.preset m.here.selection
  | .splitPane =>
    match m.split with
    | none => { m.splitting with split := some (if m.preset == .raw then .all else .raw, false) }
    | some _ => { m.change (.focus none) with split := none, otherFocus := none, trail := [], otherTrail := [] }
  | .switchPane =>
    match m.split with
    | some (other, right) => restIfHidden r (m.switched other right)
    | none => m
  | .cut =>
    match m.selection with
    | some sel =>
      match sel.editing with
      | some e =>
        let f := m.typedIn sel e
        if f.selecting then clipboardEdit { m with copied := some (.plain f.selected) } sel (f.put "") e.picker
        else if !e.picker && sel.stage == .edge && m.doc.writable m.library sel.path then
          delete r { m with copied := (clipping m).map Clip.gid } { sel with editing := none }
        else m
      | none =>
        if sel.stage == .edge && m.doc.writable m.library sel.path then
          delete r { m with copied := (clipping m).map Clip.gid } sel
        else m
    | none => m

/-! ## The menu bar -/

/-- Group only commands legal at the current selection, omitting empty
groups. Separators carry no action identity. -/
def contextEntries (m : Model) : List Menu.Entry :=
  let groups := (Menu.contextGroups.map (fun group => (group.filter m.can).map Menu.Entry.command))
    |>.filter (!·.isEmpty)
  (groups.intersperse [.separator]).flatten

private theorem command_mem_groups (c : Command) (groups : List (List Menu.Entry))
    (h : Menu.Entry.command c ∈ (groups.intersperse [.separator]).flatten) :
    ∃ group ∈ groups, Menu.Entry.command c ∈ group := by
  induction groups with
  | nil => simp at h
  | cons head tail ih =>
    cases tail with
    | nil => exact ⟨head, by simp, by simpa using h⟩
    | cons next rest =>
      simp only [List.intersperse_cons_cons, List.flatten_cons, List.mem_append, List.mem_cons, List.mem_nil_iff,
        or_false] at h
      rcases h with hh | hr
      · exact ⟨head, by simp, hh⟩
      · rcases hr with he | hr
        · cases he
        · obtain ⟨g, hg, hc⟩ := ih hr
          exact ⟨g, List.mem_cons_of_mem _ hg, hc⟩

private theorem command_in_groups (c : Command) (groups : List (List Menu.Entry))
    (h : ∃ group ∈ groups, Menu.Entry.command c ∈ group) :
    Menu.Entry.command c ∈ (groups.intersperse [.separator]).flatten := by
  induction groups with
  | nil => simp at h
  | cons head tail ih =>
    obtain ⟨group, hg, hc⟩ := h
    rcases List.mem_cons.mp hg with rfl | hg
    · cases tail with
      | nil => simpa using hc
      | cons next rest => simp [hc]
    · cases tail with
      | nil => cases hg
      | cons next rest =>
        have kept := ih ⟨group, hg, hc⟩
        simp only [List.intersperse_cons_cons, List.flatten_cons, List.mem_append,
          List.mem_cons, List.mem_nil_iff, or_false]
        exact Or.inr (Or.inr kept)

theorem contextEntries_complete (m : Model) (c : Command)
    (member : c ∈ Menu.contextGroups.flatten) (legal : m.can c = true) :
    Menu.Entry.command c ∈ m.contextEntries := by
  unfold contextEntries
  obtain ⟨source, hs, hc⟩ := List.mem_flatten.mp member
  let group := (source.filter m.can).map Menu.Entry.command
  have entry : Menu.Entry.command c ∈ group :=
    List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, legal⟩, rfl⟩
  have hne : group.isEmpty = false := by
    cases hg : group with
    | nil => simp [hg] at entry
    | cons _ _ => rfl
  exact command_in_groups c _ ⟨group,
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨source, hs, rfl⟩, by simp [hne]⟩, entry⟩

/-- Filtering the contextual menu never introduces a disabled action,
and the displayed action is one of the universal structural commands. -/
theorem contextEntries_legal (m : Model) (c : Command)
    (h : Menu.Entry.command c ∈ m.contextEntries) : m.can c = true := by
  unfold contextEntries at h
  obtain ⟨group, hg, hc⟩ := command_mem_groups c _ h
  obtain ⟨source, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hg).1
  obtain ⟨chosen, hm, he⟩ := List.mem_map.mp hc
  cases he
  exact (List.mem_filter.mp hm).2

/-- A pending query, uncommitted hole, or active drag is not a graph
action site. Both the visibility check and menu use the same gate. -/
def contextSite? (m : Model) : Option Selection := do
  let selected ← m.selection
  guard (selected.stage == .edge && selected.editing.all (·.inLine) &&
    m.drag.isNone && m.scrub.isNone && m.viewDrag.isNone)
  let _ ← m.at? selected.path
  return selected

/-- For an unopened chip ask for only the existence of an action, not the
whole menu on every frame. Inspection is almost always available for a
non-root occurrence; short-circuit before the more expensive list and
reference tests. The command must still belong to the same groups. -/
def contextAvailable (m : Model) : Bool :=
  m.contextSite?.isSome &&
    let commands := Menu.contextGroups.flatten
    ((commands.contains .openBeside && m.can .openBeside) || commands.any m.can)

/-- Only actions legal at the actual current graph occurrence. -/
def contextMenu? (m : Model) : Option Menu := do
  let _ ← m.contextSite?
  let entries := m.contextEntries
  guard (!entries.isEmpty)
  return ⟨"Actions", entries⟩

theorem contextMenu_legal (m : Model) (menu : Menu) (h : m.contextMenu? = some menu)
    (c : Command) (hc : c ∈ menu.commands) : m.can c = true := by
  have hm : menu.entries = m.contextEntries := by
    unfold contextMenu? at h
    cases hs : m.contextSite? with
    | none => simp_all
    | some sel =>
      simp only [hs, Option.bind, bind, guard] at h
      split at h
      · cases h
      · cases h
        rfl
  simp only [Menu.commands, hm] at hc
  have he := List.mem_filterMap.mp hc
  obtain ⟨entry, he, hcmd⟩ := he
  cases entry with
  | separator => cases hcmd
  | command cmd =>
    have eq : cmd = c := Option.some.inj hcmd
    subst cmd
    exact contextEntries_legal m c he

/-- The contextual checked source action has exactly the normal
source-owner/revision-request applicability; it is not another dispatcher. -/
theorem contextSwap_legal (m : Model) (menu : Menu) (h : m.contextMenu? = some menu)
    (hc : Command.swapEquations ∈ menu.commands) :
    (Graph.equationOwner? m).isSome = true ∧ m.equationSwapAsked.isNone = true := by
  have legal := contextMenu_legal m menu h .swapEquations hc
  change ((Graph.equationOwner? m).isSome && m.equationSwapAsked.isNone) = true at legal
  simpa only [Bool.and_eq_true] using legal

/-- The inexpensive unopened-chip test cannot advertise an empty menu.
Both branches are membership witnesses of the same legal command set. -/
theorem contextAvailable_sound (m : Model) (h : m.contextAvailable = true) :
    m.contextMenu?.isSome = true := by
  unfold contextAvailable at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at h
  obtain ⟨site, actions⟩ := h
  obtain ⟨c, hc, legal⟩ : ∃ c ∈ Menu.contextGroups.flatten, m.can c = true := by
    rcases actions with ⟨member, allowed⟩ | any
    · exact ⟨.openBeside, member, allowed⟩
    · exact any
  have entry := contextEntries_complete m c hc legal
  have hne : m.contextEntries.isEmpty = false := by
    cases hg : m.contextEntries with
    | nil => simp [hg] at entry
    | cons _ _ => rfl
  unfold contextMenu?
  cases hs : m.contextSite? with
  | none => simp_all
  | some sel => simp [hne, guard]

def menuAt? (m : Model) (index : Nat) : Option Menu :=
  if index == Menu.contextIndex then m.contextMenu? else Menu.all[index]?

/-- Which of a menu's commands can be done now. -/
def menuEnabled (m : Model) (menu : Nat) : List Bool :=
  ((m.menuAt? menu).map fun x => x.commands.map m.can).getD []

/-- The model with a menu open, on an entry or none. -/
def menuOpened (m : Model) (menu : Nat) (cursor : Option Nat) : Model :=
  { m with menu := some (menu, cursor) }

def menuClosed (m : Model) : Model := { m with menu := none }

/-- A shortcut and an entry use the same enablement and dismissal rules. -/
def menuCommand (r : Reading) (m : Model) (c : Command) : Model :=
  if m.can c then { perform r (menuClosed m) c with reveal := true } else m

/-- An entry of the open menu taken: the menu closes, and its command is
done, if it can be. -/
def menuTaken (r : Reading) (m : Model) (menu entry : Nat) : Model :=
  match (m.menuAt? menu).bind fun x => x.commands[entry]? with
  | some c => menuCommand r m c
  | none => m

def shortcut? (code mods : UInt32) : Option Command :=
  if Deui.App.Mods.has mods Deui.App.Mods.control || Deui.App.Mods.has mods Deui.App.Mods.super
  then Menu.keyed? code (Deui.App.Mods.has mods Deui.App.Mods.shift) else none

/-- Shift+F10 is the keyboard equivalent of the occurrence chip.
An absent occurrence falls back to the ordinary File menu. -/
def menuStart (m : Model) (mods : UInt32) : Nat :=
  if Deui.App.Mods.has mods Deui.App.Mods.shift && m.contextAvailable then Menu.contextIndex else 0

/-- A key, if the menu bar takes it. F10 opens the first menu, on its
first entry, or closes the one that's open. Shortcuts still work.
Home and End go to the first and last enabled entries. Up and Down go over the entries that can be done, going round;
Left and Right to the menus beside; Return takes the entry; Escape and
Tab close it. -/
def menuKey (r : Reading) (m : Model) (code mods : UInt32) : Option Model :=
  match m.menu with
  | none => if code == keyF10 then
      let index := m.menuStart mods
      some (menuOpened m index (Menu.step (menuEnabled m index) none true))
    else none
  | some (menu, cursor) =>
    let enabled := menuEnabled m menu
    let count := Menu.all.length
    some <|
      if code == keyF10 || code == keyEscape || code == keyTab then menuClosed m
      else if let some c := shortcut? code mods then menuCommand r m c
      else if code == keyDown || code == keyHome then
        menuOpened m menu (Menu.step enabled (if code == keyHome then none else cursor) true)
      else if code == keyUp || code == keyEnd then
        menuOpened m menu (Menu.step enabled (if code == keyEnd then none else cursor) false)
      else if code == keyRight || code == keyLeft then
        let next := (if code == keyRight then menu + 1 else menu + count - 1) % count
        menuOpened m next (Menu.step (menuEnabled m next) none true)
      else if code == keyReturn then
        match cursor with
        | some entry => menuTaken r m menu entry
        | none => m
      else m

/-- A press on the bar or the open menu, by what it's on: a heading opens
its menu, or closes it if it's the one open; an entry is taken; the bar
elsewhere closes what's open; the menu elsewhere does nothing. -/
def menuPressed (r : Reading) (m : Model) (on : Nat) : Model :=
  if on ≥ Menu.entryTag then
    match m.menu with
    | some (menu, _) => menuTaken r m menu (on - Menu.entryTag)
    | none => m
  else if on ≥ Menu.pageTag then
    match m.menu with
    | some (menu, _) => menuOpened m menu (some (on - Menu.pageTag))
    | none => m
  else if on ≥ Menu.switchTag then menuOpened m (on - Menu.switchTag) none
  else if on < Menu.all.length then
    if m.menu.map (·.1) == some on then menuClosed m else menuOpened m on none
  else if on == Menu.contextIndex then
    if m.menu.map (·.1) == some on then menuClosed m
    else if m.contextMenu?.isSome then menuOpened m on none else m
  else if on == Menu.backTag then perform r (menuClosed m) .goBack
  else if on == Menu.popupTag then m
  else menuClosed m

/-- The pointer moved while a menu is open, to what it's on, if it's on
the bar or the menu: over another heading, that menu opens instead; over
an entry that can be done, it's the one the keys are on too. -/
def menuMoved (m : Model) (on : Option Nat) : Model :=
  match m.menu, on with
  | some (menu, _), some on =>
    if on ≥ Menu.entryTag then
      if (menuEnabled m menu).getD (on - Menu.entryTag) false then menuOpened m menu (some (on - Menu.entryTag)) else m
    else if on < Menu.all.length && on != menu then menuOpened m on none
    else m
  | _, _ => m

/-! ## A prompt -/

/-- Text put into the path a prompt is asking for, where its caret is: what
was typed, or pasted, up to the end of its first line. -/
def promptTyped (m : Model) (t : String) : Model :=
  match m.prompt with
  | some (.path saving typed _) =>
    let t := String.ofList (t.toList.takeWhile fun c => c != '\n' && c != '\r')
    if t.isEmpty then m else { m with prompt := some (.path saving (typed.put t) none) }
  | some (.browse b) =>
    if !b.view.searchable then m else
    let t := String.ofList (t.toList.takeWhile fun c => c != '\n' && c != '\r')
    { m with prompt := some (.browse (b.typed (b.query.put t))) }
  | some (.appendNat draft) =>
    if m.appendAsked.isSome then m else
    let t := String.ofList (t.toList.takeWhile fun c => c != '\n' && c != '\r')
    { m with prompt := some (.appendNat (draft.withField (draft.field.put t))) }
  | _ => m

/-- Replace only the bytes of the definition's existing name. -/
def renamed? (m : Model) (c : CellId) (name : String) : Option Value := do
  let old ← Graph.editableName? m c
  guard (name != old && !name.trimAscii.isEmpty)
  let definition ← m.doc.definition? c
  definition.set [.key Kinds.name, .key Kinds.bytes] (.blob name.toUTF8.toList)

def renameDefinition (m : Model) (c : CellId) (name : String) : Model :=
  if name.trimAscii.isEmpty then m else
    let made := ((m.renamed? c name).bind fun d => m.write [.define c d]).getD m
    { made with prompt := none, drag := none, typingRun := false }

/-- The allocation must be new to the document, including bare references
and labels. Do not resolve an old, unrelated bare cell by coincidence. -/
def freshKind (m : Model) (id : CellId) : Bool :=
  !(m.doc.root.any (fun v => (GidText.mentions v).contains id)) &&
  !(m.doc.cells.toList.any (fun (c,v) => c == id || (GidText.mentions v).contains id)) &&
  !(m.library.any (fun (c,v) => c == id || (GidText.mentions v).contains id))

/-- Construct one ordinary definition and assign its ID to exactly the
captured record. Its storage location, value and writability guards prevent
a stale draft from altering a different instance, even an equal-valued one. Both changes use one write. -/
def defineKind (m : Model) (b : Browser) (path : Path) (place : Location) (expected : Value) : Model :=
  let name := b.query.text.trimAscii.toString
  let refuse (message : String) := {m with prompt := some (.browse {b with problem := some message})}
  if name.isEmpty then refuse "Enter a name for the new kind"
  else if m.doc.location? path != some place || m.at? path != some expected ||
      !m.doc.writable m.library path then
    refuse "This record changed; cancel and select it again"
  else match KindAuthoring.fields? expected with
  | none => refuse "Select a populated record without a kind"
  | some fields => m.withFresh fun id m =>
    if !m.freshKind id then m
    else
      let definition := KindAuthoring.definition (m.doc.lookup? m.library) name fields
      match m.write [.define id definition, .set path (KindAuthoring.firstInstance fields id)] with
      | none => m
      | some made =>
        -- A selected cell may be folded. Its definition is the write
        -- target, but the selected occurrence itself remains drawn.
        let here := if path.getLast? == some .follow &&
            m.selection.map (·.path) == some path.dropLast then path.dropLast else path
        { made.rest here with prompt := none, drag := none }

/-- Accepting a stale kind draft is a prompt-only operation. -/
theorem defineKind_stale (m : Model) (b : Browser) (path : Path) (place : Location) (expected : Value)
    (h : m.at? path ≠ some expected) :
    (m.defineKind b path place expected).doc = m.doc := by
  simp [Model.defineKind, h]
  split <;> rfl

/-- A kind draft cannot write into an imported definition. -/
theorem defineKind_readOnly (m : Model) (b : Browser) (path : Path) (place : Location) (expected : Value)
    (h : m.doc.writable m.library path = false) :
    (m.defineKind b path place expected).doc = m.doc := by
  simp [Model.defineKind, h]
  split <;> rfl

/-- Retargeting a reference invalidates its draft, even when its new
definition has exactly the same value as the original. -/
theorem defineKind_retargeted (m : Model) (b : Browser) (path : Path) (place : Location) (expected : Value)
    (h : m.doc.location? path ≠ some place) :
    (m.defineKind b path place expected).doc = m.doc := by
  simp [Model.defineKind, h]
  split <;> rfl

/-- A prompt answered: the path it has is asked to be saved to or opened,
and the prompt stays till that's done, or says what went wrong; or the
command that loses changes is gone on with. The platform's dialog is
answered in the dialog, not here. -/
def promptAccepted (m : Model) : Prompt → Model
  | .browse b =>
    match b.view with
    | .rename c => m.renameDefinition c b.query.text
    | .defineKind path place expected => m.defineKind b path place expected
    | _ => m
  | .file _ _ _ => m
  | .path saving typed _ =>
    if typed.text.isEmpty then m
    else match saving with
    | .save => { m with saveAsked := some typed.text }
    | .open_ => { m with openAsked := some (.file typed.text) }
    | .import_ => { m with openAsked := some (.importFile typed.text) }
    | .attachLibrary => { m with openAsked := some (.attachLibrary typed.text) }
    | .export_ kind revision => { m with exportAsked := some ⟨kind,revision,typed.text⟩ }
  | .discard then_ _ => ({ m with prompt := none } : Model).discarding then_
  | .appendNat draft =>
    if !m.can .appendNat then m else
    match draft.request with
    | .error e => { m with prompt := some (.appendNat { draft with problem := some e }) }
    | .ok req => { m with appendAsked := some req, prompt := some (.appendNat { draft with problem := none }), drag := none }

/-- A file the platform's dialog gave: it's saved to, or opened. -/
def fileChosen (m : Model) (intent : FileIntent) (path : String) : Model :=
  match intent with
  | .save => { m with prompt := none, saveAsked := some path }
  | .open_ => { m with prompt := none, openAsked := some (.file path) }
  | .import_ => { m with prompt := none, openAsked := some (.importFile path) }
  | .attachLibrary => { m with prompt := none, openAsked := some (.attachLibrary path) }
  | .export_ kind revision => { m with prompt := none, exportAsked := some ⟨kind,revision,path⟩ }

def promptClosed (m : Model) : Model :=
  { m with prompt := none,
           libraryDraft := if m.prompt matches some (.path .attachLibrary ..) | some (.file .attachLibrary ..) then none else m.libraryDraft,
           exportAsked := if m.prompt matches some (.file (.export_ _ _) _ _) | some (.path (.export_ _ _) _ _) then none else m.exportAsked,
           equationSwapAsked := if m.prompt.any (fun
             | .browse b => (b.view matches .equationSwap _ | .equationSwapWorking _ _)
             | _ => false) then none else m.equationSwapAsked,
           equationInsertAsked := if m.prompt.any (fun
             | .browse b => (b.view matches .equationInsert _ _ | .equationInsertDraft _ _ _ _ | .equationInsertWorking _ _)
             | _ => false) then none else m.equationInsertAsked,
           appendAsked := if m.prompt matches some (.appendNat _) then none else m.appendAsked,
           checkAsked := if m.prompt.any (fun
             | .browse b => b.view.isCheck
             | _ => false) then false else m.checkAsked }

/-- A draft is a pair of small fields and a typed body choice. Return or
Tab moves between its fields; only Ctrl/Cmd+Return or the labelled trusted
append button submits the request. No field edit changes the document. -/
def promptAppendKey (m : Model) (draft : AppendNatDraft) (code mods : UInt32) : Model :=
  let command := Deui.App.Mods.has mods Deui.App.Mods.control || Deui.App.Mods.has mods Deui.App.Mods.super
  if m.appendAsked.isSome then m
  else if code == keyReturn && command then promptAccepted m (.appendNat draft)
  else if code == keyTab || code == keyReturn then
    { m with prompt := some (.appendNat draft.otherField), drag := none }
  else if command && code == 'v'.toNat.toUInt32 then { m with pasteAsked := true }
  else match fieldKey draft.field code mods with
    | some (field, copy) => { m with prompt := some (.appendNat (draft.withField field)), copied := copy.map Clip.plain <|> m.copied }
    | none => m

def promptAppendPressed (m : Model) (draft : AppendNatDraft) (on : Nat) : Model :=
  if m.appendAsked.isSome then m else
  let next := if on == Prompt.appendNameTag then some (draft.chooseField .name)
    else if on == Prompt.appendBodyTag then some (draft.chooseField .body)
    else if on == Prompt.appendNumberTag then some (draft.chooseMode .number)
    else if on == Prompt.appendSuccessorTag then some (draft.chooseMode .successor)
    else none
  match next with
  | none => m
  | some next => { m with prompt := some (.appendNat next), drag := none }

/-- A key, while a prompt is asking: Return answers it and Escape leaves
it. A path is a line of text, with a line's keys (`fieldKey`), and Ctrl+V
pastes. While the platform's dialog is asking, Escape stops waiting for
it. -/
def promptKey (r : Reading) (m : Model) (p : Prompt) (code mods : UInt32) : Model :=
  let command := Deui.App.Mods.has mods Deui.App.Mods.control || Deui.App.Mods.has mods Deui.App.Mods.super
  if code == keyEscape then promptClosed m
  else if let .appendNat draft := p then promptAppendKey m draft code mods
  else if let .browse b := p then
    if code == keyReturn && (b.view matches .rename _ | .defineKind _ _ _) then promptAccepted m p
    else browseReply r m (browseKey r m b code mods)
  else if code == keyReturn then promptAccepted m p
  else
    match p with
    | .path saving typed _ =>
      if command && code == 'v'.toNat.toUInt32 then { m with pasteAsked := true }
      else match fieldKey typed code mods with
        | some (typed, copy) => { m with prompt := some (.path saving typed none), copied := copy.map Clip.plain <|> m.copied }
        | none => m
    | .browse _ | .discard _ _ | .file _ _ _ | .appendNat _ => m

/-- A press on one of a prompt's buttons. -/
def promptPressed (r : Reading) (m : Model) (p : Prompt) (on : Nat) : Model :=
  if on == Prompt.acceptTag then promptAccepted m p
  else if on == Prompt.cancelTag then promptClosed m
  else if let .browse b := p then browseReply r m (browsePressed r m b on)
  else if let .appendNat draft := p then promptAppendPressed m draft on
  else m

/-- A commit that opened a picker has already moved to the next place.
Otherwise Tab moves on from the committed value, keeping it selected
if there is nowhere else to go. -/
def tabAfterCommit (r : Reading) (made : Model) (forward : Bool) : Model :=
  if made.selection.any (fun s => s.editing.any (·.picker)) && r.drawn made then made
  else
    let next := r.step made forward true false
    if next.selection.isNone && r.drawn made then made else next

/-- A key pressed. -/
def key (r : Reading) (m : Model) (code mods : UInt32) : Model :=
  let shift := Deui.App.Mods.has mods Deui.App.Mods.shift
  let command := Deui.App.Mods.has mods Deui.App.Mods.control || Deui.App.Mods.has mods Deui.App.Mods.super
  -- A command's key, as the menus show it; and Ctrl+Y, which is redo too.
  match shortcut? code mods with
  | some c => perform r m c
  | none =>
  match m.selection with
  | none =>
    let enter := code == keyReturn && !command && !shift &&
      (m.doc.root.isNone || (Display.notebookEntries? m.doc.root).any (·.size == 0))
    if enter || code == keyDown || code == keyRight || code == keyTab || code == keyLeft || code == keyUp then
      let forward := if code == keyTab then !shift else enter || code == keyDown || code == keyRight
      r.step m forward (enter || code == keyTab) (code == keyRight)
    else m
  | some sel =>
    match sel.editing with
    | some e =>
      let typed := m.typedIn sel e
      match fieldKey typed code mods with
      | some (f, _) =>
        -- A line's own keys: the caret moved, or the text changed, which
        -- is written through.
        if f.text == typed.text then
          { m.selecting (some { sel with editing := some (e.moved f.caret f.anchor) }) with typingRun := false }
        else retype m sel f e.picker
      | none =>
      -- Not the line's: an arrow that would go off its start or its end
      -- leaves it, and Backspace or Delete on a line with nothing in it
      -- takes away what's there.
      -- Arrived at a line from its left, the caret is at the line's start;
      -- from anywhere else, at its end.
      if code == keyLeft then (if shift then m else r.step (leaving m sel stopTyping) false false false)
      else if code == keyRight then (if shift then m else r.step (leaving m sel stopTyping) true false true)
      else if (code == keyBackspace || code == keyDelete) && typed.text.isEmpty then
        delete r m { sel with editing := none } (code == keyBackspace)
      else if code == keyUp then
        if e.picker && !(offers m).isEmpty then
          (m.selecting (some { sel with editing := some (e.choosing (e.choice - 1)) }))
        else if !e.picker && typed.text.contains '\n' then
          let (row, col) := lineColOf typed.text typed.caret
          if row > 0 then
            moveToRow r m sel e typed (splitLines typed.text) row col (row - 1) shift
          else r.line (leaving m sel stopTyping) false
        else r.line (leaving m sel stopTyping) false
      else if code == keyDown then
        if e.picker && !(offers m).isEmpty then
          (m.selecting (some { sel with editing := some (e.choosing (min (if m.highlighted e then e.choice + 1 else 0) ((offers m).length - 1))) }))
        else if !e.picker && typed.text.contains '\n' then
          let lines := splitLines typed.text
          let (row, col) := lineColOf typed.text typed.caret
          if row + 1 < lines.length then
            moveToRow r m sel e typed lines row col (row + 1) shift
          else r.line (leaving m sel stopTyping) true
        else r.line (leaving m sel stopTyping) true
      else if code == keyReturn then
        if e.picker then
          if command then m
          else if !m.highlighted e then stopTyping m sel
          else commit m
        -- Shift+Return inside a text literal inserts a newline (except in record names).
        else if shift && !command && m.multiline sel then
          retype m sel (typed.put "\n") false
        -- On a line with nothing done in it, as on any value: a peer after
        -- it, or within it. After typing or moving in it, Return ends that:
        -- the caret goes to the end, and a number reads as it was written.
        else if (m.draftProblem? e).isSome then m
        else if (e.rested || command) && sel.stage == .edge && m.doc.writable m.library sel.path then
          placed r m (if command then within m sel.path shift else peer m sel.path shift)
        else stopTyping m sel
      else if code == keyTab then
        if e.picker && !typed.text.isEmpty then tabAfterCommit r (commit m) (!shift)
        else r.step (if sel.stage == .label then m else stopTyping m sel) (!shift) true false
      else if code == keyEscape then
        -- A query over a value gives the value back; a line is let go of,
        -- with nothing selected, as any value is.
        if sel.stage == .edge && (m.at? sel.path).isSome then
          (if e.picker then stopTyping m sel else m.selecting none)
        else leave r m sel
      else m
    | none =>
      if code == keyLeft then r.step m false false false
      else if code == keyRight then r.step m true false true
      else if code == keyUp then r.line m false
      else if code == keyDown then r.line m true
      else if code == keyTab then r.step m (!shift) true false
      else if code == keyEscape then (m.selecting (none))
      else if code == keyBackspace || code == keyDelete then
        if m.doc.writable m.library sel.path then delete r m sel (code == keyBackspace) else m
      else if code == keyReturn then
        if !m.doc.writable m.library sel.path then m
        else if sel.stage == .pending then m.openAt sel.path
        else placed r m (if command then within m sel.path shift else peer m sel.path shift)
      else m

/-- The value a press with the command key picks at an occurrence: the
value there, or for a label, the label's cell. -/
def pickAt (m : Model) (o : Occ) : Option Value :=
  match o.kind with
  | .label => o.cell.map .cell
  | .value => m.at? o.path
  | _ => none

/-- A value picked into the place that's open for one, as a press with the
command key does (the Rust version's Cmd+click): it goes there as an
offer's would. A new field's label takes only a cell: a field the record
lacks is opened for its value, and one it has is selected. Nothing, with
no place open, or a value that can't go there. -/
def picked (m : Model) (v : Value) : Option Model :=
  match m.selection with
  | some sel =>
    match sel.stage, v with
    | .pending, _ => if (m.doc.set sel.path v).isSome then some (m.put sel.path v) else none
    | .label, .cell l =>
      let field := sel.path ++ [.key l]
      some (if (m.at? field).isSome then m.rest field else m.openAt field)
    | _, _ => none
  | none => none

/-- A click on an offer takes it. -/
def clickedOffer (m : Model) (index : Nat) : Model :=
  match m.selection with
  | some sel =>
    match sel.editing with
    | some e => commit (m.selecting (some { sel with editing := some (e.choosing index) }))
    | none => m
  | none => m

end Progred.Model
