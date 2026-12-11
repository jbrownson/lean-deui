import Progred.Derived.Links

/-!
A node's own doc, for the view drawn by derivative: every form, drawn from
the node's label and what its keys look up, its kids in the doc's slots.
A slot is the kid's place among the value's own elements or fields; where
a value has none, the node draws the hole itself.

A node reads the definitions only through `look`, which answers for its
keys and no others (`Tree.reading2`): the cells its own value names, and
the cells their definitions name. So a definition written draws again the
nodes with that key, and that needs no proof form by form.

-/

open Deui

namespace Progred.Derived

open Display (Hint emptied shallow container)

/-- What a node sees besides its label and the definitions: the selection,
where it's at the node or a step in; for an evaluation, what its
expression gave; for a record of a kind a function may draw, what
functions gave for it. -/
structure View where
  selection : Option Selection := none
  /-- The values an evaluation's error is about, of the node's own and
  those a step in. -/
  failing : List Path := []
  outcome : Option Outcome := none
  /-- The function, the record, and its layout. -/
  layouts : List (Value × Value × Value) := []
  deriving DecidableEq

section forms

variable (look : CellId → Option Value) (w : View)

/-- A cell's name, if its definition has one that isn't empty. -/
def name? (c : CellId) : Option String :=
  match ((look c).bind (·.field? Kinds.name)).bind Value.text? with
  | some "" => none
  | n => n

def shown (c : CellId) : String := (name? look c).getD c.short

/-- A doc, as an occurrence: a value an error is about is marked so. -/
def occ (path : Path) (kind : OccKind) (d : Doc) (cell : Option CellId := none) : Doc :=
  Doc.marked ⟨path, kind, kind == .value && w.failing.contains path, cell⟩ d

/-- What's typed at a path that the document hasn't, and whether it's a
query, if the selection is typing there in `stage`. -/
def editingAt (path : Path) (stage : Stage) : Option (String × Bool) :=
  match w.selection with
  | some s => if s.path == path && s.stage == stage then s.editing.bind (·.typed?) else none
  | none => none

/-- Whether a pending selection sits at a path. -/
def pendingAt (path : Path) : Bool :=
  match w.selection with
  | some s => s.path == path && s.stage == .pending
  | none => false

/-- The step a pending selection is at, one step in from a path. -/
def pendingIn (path : Path) : Option Step :=
  match w.selection with
  | some s => if s.stage == .pending && s.path.dropLast == path then s.path.getLast? else none
  | none => none

/-- A hole: a place with no value, or the query being typed into it. -/
def hole (path : Path) : Doc :=
  match editingAt w path .pending with
  | some (typed, _) => occ w path .hole (Display.querying typed .ink)
  | none =>
    match editingAt w path .edge with
    | some (typed, _) => occ w path .hole (Display.querying typed .ink)
    | none => occ w path .hole frame

/-- A record's name where it has none: `missing`, or what's being typed. -/
def nameHole (path : Path) (missing : String) : Doc :=
  match editingAt w path .edge, editingAt w path .pending with
  | some (typed, _), _ => occ w path .value (Display.typing typed .name)
  | _, some (typed, _) => occ w path .hole (Display.typing typed .name)
  | none, none => occ w path .hole (dim missing)

/-- A field's value, among a record's fields as a list. -/
def valueOf (fields : List (CellId × Value)) (l : CellId) : Option Value := (fields.find? (·.1 == l)).map (·.2)

/-- Where a field's value is among a record's kids. -/
def slotOf (fields : List (CellId × Value)) (l : CellId) : Option Nat := fields.findIdx? (·.1 == l)

/-- A field's value: its kid's slot, or the hole where it has none. -/
def at_ (path : Path) (fields : List (CellId × Value)) (l : CellId) : Doc :=
  match slotOf fields l with
  | some i => .slot i
  | none => hole w (path ++ [.key l])

/-- A record's name: its kid's slot, or `missing` where it has none. -/
def nameAt (path : Path) (fields : List (CellId × Value)) (missing : String) : Doc :=
  match slotOf fields Kinds.name with
  | some i => .slot i
  | none => nameHole w (path ++ [.key Kinds.name]) missing

/-- A field: its label, then its value beside it. -/
def field (path : Path) (fields : List (CellId × Value)) (l : CellId) : Doc :=
  .row [occ w (path ++ [.key l]) .label (t (shown look l) .label) (some l), dim ": ", at_ w path fields l]

/-- A record's fields in the order raw shows them: named labels by name,
then the rest. Each label's name is looked up once. -/
def ordered (fields : List (CellId × Value)) : List (CellId × Value) :=
  let withNames := fields.map fun f => (name? look f.1, f)
  let named := withNames.filter (·.1.isSome)
  let unnamed := withNames.filter (·.1.isNone)
  ((named.toArray.qsort (fun a b => a.1.getD "" < b.1.getD "")).toList ++ unnamed).map (·.2)

/-- A cell: open, its definition, hung under it, in parentheses; closed,
its name, or its kind and short id. One with no definition has nothing
hung under it, and is drawn open on a hole, where a definition is
given. -/
def cell (path : Path) (opened : Bool) (c : CellId) : Doc :=
  if opened then .row [delim "(", .slot 0, delim ")"]
  else if (look c).isNone then .row [delim "(", hole w (path ++ [.follow]), delim ")"]
  else
  match name? look c with
  | some n => t n .name
  | none =>
    match (look c).bind (·.kind?) with
    | some k => .row [delim "(", t (shown look k) .name, dim (" " ++ c.short), delim ")"]
    | none => dim c.short

def insertion (path : Path) (before after : Option Position) : Doc :=
  occ w (path ++ [.element (Position.between before after)]) .insertion (point .ink)

/-- A list's elements, each in its slot, with a place to insert before each
and after the last. `places` are the positions in order, each with whether
an element is there: one that isn't is the hole of an element being added,
which is its own place, with no insertion point beside it. -/
def elementsFrom (path : Path) : Option (Position × Bool) → List (Position × Bool) → Nat → List Doc
  | _, [], _ => []
  | prev, (p, there) :: rest, i =>
    let beside := !there || (prev.map (·.2)).getD false
    let point : Doc := if beside then .row [] else insertion w path (prev.map (·.1)) (some p)
    let item : Doc := if there then .slot i else hole w (path ++ [.element p])
    let last : Doc := if rest.isEmpty && there then insertion w path (some p) none else .row []
    .row [point, item, last] :: elementsFrom path (some (p, !there)) rest (if there then i + 1 else i)

def elements (path : Path) (items : List (Position × Value)) : List Doc :=
  -- The element being added, if the selection is pending in this list.
  let pending : Option Position :=
    match pendingIn w path with
    | some (.element p) => if items.any (·.1 == p) then none else some p
    | _ => none
  let places : List (Position × Bool) :=
    match pending with
    | some p =>
      (items.filter fun (q, _) => Position.lt q p).map (fun (q, _) => (q, true)) ++ [(p, false)] ++
        (items.filter fun (q, _) => !Position.lt q p).map fun (q, _) => (q, true)
    | none => items.map fun (q, _) => (q, true)
  if places.isEmpty then [insertion w path none none] else elementsFrom w path none places 0

def list (path : Path) (items : List (Position × Value)) : Doc :=
  let parts := elements w path items
  container "[" "]" parts parts

/-- The label being typed for a new field, if the selection is adding one
to the record at a path. -/
def newLabel (path : Path) : List Doc :=
  match editingAt w path .label with
  | some (typed, _) => [.row [occ w path .fieldEnd (Display.querying typed .label), dim ": ", frame]]
  | none => []

/-- The field whose value is being given, if the selection is pending at a
field the record at a path doesn't have yet: its label, and the hole. -/
def pendingField (path : Path) (fields : List (CellId × Value)) : List Doc :=
  match pendingIn w path with
  | some (.key l) => if fields.any (·.1 == l) then [] else [field look w path fields l]
  | _ => []

/-- Whether the selection is at one of some fields of the record at a path. -/
def selectedAmong (path : Path) (labels : List CellId) : Bool :=
  labels.any fun l => w.selection.any fun s => s.path == path ++ [.key l]

/-- A raw record: `{label: value, …}`, with a place at its end to add a
field. -/
def record (path : Path) (fields : List (CellId × Value)) : Doc :=
  let adding := pendingField look w path fields ++ newLabel w path
  let parts := ((ordered look fields).map fun (l, _) => field look w path fields l) ++ adding
  let end_ := if adding.isEmpty then [occ w path .fieldEnd (point .ink)] else []
  let flat : Doc := .row ([delim "{"] ++ Doc.sep (dim ", ") parts ++ end_ ++ [delim "}"])
  -- Stacked, the place to add a field rides at the end of the last field's line.
  let lines : List Doc := match parts.reverse with
    | last :: before => before.reverse ++ [.row (last :: end_)]
    | [] => end_
  .alt flat (.col [delim "{", .indent inset (.col lines), delim "}"])

/-- The cells a list of cells holds. -/
def cellsOf : Option Value → List CellId
  | some (.list items) => items.toList.filterMap fun (_, v) => match v with | .cell c => some c | _ => none
  | _ => []

/-- The fields a kind's records show: its definition's, in order. -/
def fieldsOf (k : CellId) : List CellId := cellsOf ((look k).bind (·.field? Kinds.fields))

/-- A record of a kind: `kind name {fields}`, its kind's fields first, each
a hole where missing, then the rest. -/
def kinded (path : Path) (k : CellId) (fields : List (CellId × Value)) : Doc :=
  let declared := (fieldsOf look k).filter (· != Kinds.name)
  let hasName := (fieldsOf look k).contains Kinds.name || (slotOf fields Kinds.name).isSome
  let rest := (ordered look fields).filter fun (l, _) =>
    l != Kinds.isa && l != Kinds.name && !declared.contains l
  let pending := if selectedAmong w path declared then [] else pendingField look w path fields
  let parts := declared.map (field look w path fields) ++ (rest.map fun (l, _) => field look w path fields l) ++
    pending ++ newLabel w path
  let name := if hasName then [t " ", nameAt w path fields "name"] else []
  let head := [t (shown look k) .name] ++ name
  let flat : Doc := .row (head ++ [delim " {"] ++ Doc.sep (dim ", ") parts ++ [delim "}"])
  let stacked : Doc := .col [.row (head ++ [delim " {"]), .indent inset (.col parts), delim "}"]
  if parts.isEmpty then .row head else .alt flat stacked

/-- A notebook: its entries; one with no list of them, as a field. -/
def notebook (path : Path) (fields : List (CellId × Value)) : Doc :=
  match valueOf fields Kinds.entries with
  | some (.list _) => at_ w path fields Kinds.entries
  | _ => .row [t "notebook " .name, field look w path fields Kinds.entries]

/-- A section: its name over its body, indented. -/
def section_ (path : Path) (fields : List (CellId × Value)) : Doc :=
  .col [.row [dim "▾ ", nameAt w path fields "section"], .indent inset (at_ w path fields Kinds.sectionBody)]

/-- An evaluation: its expression, then what it gives. -/
def evaluation (path : Path) (fields : List (CellId × Value)) (outcome : Option Outcome) : Doc :=
  let expression := at_ w path fields Kinds.expression
  let result : Doc :=
    match outcome with
    | some (.value shown type) =>
      if shown.isEmpty then .row [t type .dim] else .row [t shown .result, t (" : " ++ type) .dim]
    | some (.failed message _) => t (Display.brief message) .error
    | none => dim "…"
  let marked := occ w (path ++ [.key Kinds.evaluation]) .computed result
  .alt (.row [expression, dim " → ", marked]) (.col [expression, .indent inset (.row [dim "→ ", marked])])

/-- A lambda: `name [params] → body`, with what it returns after the
parameters if it says, or is being told. -/
def lambda (path : Path) (fields : List (CellId × Value)) : Doc :=
  let returns :=
    if (slotOf fields Kinds.returns).isSome || pendingAt w (path ++ [.key Kinds.returns]) then
      [dim " : ", at_ w path fields Kinds.returns]
    else []
  let body := at_ w path fields Kinds.body
  let head := [nameAt w path fields "λ", t " ", at_ w path fields Kinds.params] ++ returns
  .alt (.row (head ++ [dim " → ", body])) (.col [.row (head ++ [dim " →"]), .indent inset body])

/-- A call: the function, then its arguments by parameter; a function
written between two arguments goes between them. -/
def call (path : Path) (fields : List (CellId × Value)) : Doc :=
  let fn := valueOf fields Kinds.function
  let params : List CellId :=
    match fn with
    | some (.cell c) => cellsOf ((look c).bind (·.field? Kinds.params))
    | _ => []
  let symbol := match fn with
    | some (.cell c) => (Builtin.function? c).bind (·.symbol)
    | _ => none
  match symbol, params with
  | some sym, [a, b] =>
    let op := occ w (path ++ [.key Kinds.function]) .value (dim (" " ++ sym ++ " "))
    .row [delim "(", at_ w path fields a, op, at_ w path fields b, delim ")"]
  | _, _ =>
    let head := at_ w path fields Kinds.function
    let extra := (ordered look fields).filter fun (l, _) =>
      l != Kinds.isa && l != Kinds.function && !params.contains l
    let pending := if selectedAmong w path params then [] else pendingField look w path fields
    let parts := params.map (field look w path fields) ++ (extra.map fun (l, _) => field look w path fields l) ++
      pending ++ newLabel w path
    let flat : Doc := .row ([head, delim " {"] ++ Doc.sep (dim ", ") parts ++ [delim "}"])
    let stacked : Doc := .col [.row [head, delim " {"], .indent inset (.col parts), delim "}"]
    if parts.isEmpty then .row [head, delim " {}"] else .alt flat stacked

/-- A record, drawn by a layout: its parts are the record's own, at their
fields. -/
partial def layout (path : Path) (fields : List (CellId × Value)) : Node → Doc
  | .row children => .row (children.map (layout path fields))
  | .column children => .col (children.map (layout path fields))
  | .indent child => .indent inset (layout path fields child)
  | .either children =>
    match (children.map (layout path fields)).reverse with
    | [] => .row []
    | last :: before => before.foldl (fun rest d => .alt d rest) last
  | .words content => t content
  | .faint content => dim content
  | .part field => at_ w path fields field

/-- The layout a kind's records are drawn with, for a record: its def's
projection, if that's a layout, or a function that has given this record
one; `layouts` are what functions gave for the record. -/
def projection (layouts : List (Value × Value × Value)) (k : CellId) : Option Node :=
  match look k with
  | some d =>
    if d.kind? != some Kinds.def_ then none
    else
      (d.field? Kinds.projection).bind fun p =>
        let source := match p with
          | .cell c => (look c).getD p
          | _ => p
        (Node.read source).orElse fun _ =>
          (layouts.find? fun l => l.1 == source).bind fun l => Node.read l.2.2
  | none => none

/-- A value, by the first form that takes it. -/
def drawn (l : Label) : Doc :=
  match l.value with
  | .cell c => cell look w l.path l.opened c
  | .blob b => t (GidText.hex b) .number (mono := true)
  | .list items => list w l.path items.toList
  | .record held =>
    let v := l.value
    let fields := held.toList
    if (v.text?.isSome || v.u64?.isSome || v.f64?.isSome) && fields.length == 2 then Display.line v none
    else if v.literal? Kinds.bool == some [1] then t "true" .name
    else if v.literal? Kinds.bool == some [0] then t "false" .name
    else
      match v.kind? with
      | some k =>
        if k == Kinds.notebook then notebook look w l.path fields
        else if k == Kinds.section_ then section_ w l.path fields
        else if k == Kinds.evaluation then
          evaluation w l.path fields
            w.outcome
        else if k == Kinds.lambda then lambda w l.path fields
        else if k == Kinds.call then call look w l.path fields
        else if k == Kinds.valueWrapper then
          .row [nameAt w l.path fields "name", t " = ", at_ w l.path fields Kinds.value]
        else
          match projection look w.layouts k with
          | some node => layout w l.path fields node
          | none => kinded look w l.path k fields
      | none => record look w l.path fields

/-- A value at its path, as an occurrence; one being typed over shows
what's typed in its place: a picker's query, or its own line. -/
def value (l : Label) : Doc :=
  let cell := match l.value with
    | .cell c => some c
    | _ => none
  match editingAt w l.path .edge with
  | some (typed, query) =>
    if query then occ w l.path .value (Display.querying typed .ink) cell
    else occ w l.path .value (Display.line l.value (some typed)) cell
  | none => occ w l.path .value (drawn look w l) cell

/-- The hole of an entry being added before the entry at a path, or at the
entries' end for their path: the selection is pending and anchored there. -/
def adding (at_ : Path) : Option Path :=
  match w.selection with
  | some s => if s.stage == .pending && s.anchor == some at_ then some s.path else none
  | none => none

/-- A node's own doc, as its place asks. -/
def shape (l : Label) : Doc :=
  match l.hint with
  | .value _ => value look w l
  | .name missing =>
    let bare (typed : Option String) (shown : String) : Doc :=
      match typed with
      | some typed => Display.typing typed .name
      | none => t shown .name
    match editingAt w l.path .edge, editingAt w l.path .pending with
    | some (typed, _), _ => occ w l.path .value (bare (some typed) "")
    | _, some (typed, _) => occ w l.path .hole (bare (some typed) "")
    | none, none =>
      match l.value.text? with
      | some n => if n.isEmpty then occ w l.path .value (dim missing) else occ w l.path .value (bare none n)
      | none => occ w l.path .hole (dim missing)
  | .param =>
    match l.value, editingAt w l.path .edge with
    | .cell c, none =>
      occ w l.path .value (.row [t (shown look c) .name, if l.opened then .slot 0 else .row []]) (some c)
    | _, _ => value look w l
  | .entries =>
    match l.value with
    | .list items =>
      let parts := elements w l.path items.toList
      let numbered := (List.range parts.length).zip parts |>.map fun (i, d) =>
        (.row [dim (toString (i + 1) ++ (if i < 9 then "  " else " ")), d] : Doc)
      .col (Doc.sep (t "") numbered)
    | _ => value look w l
  | .body =>
    match l.value with
    | .list items => .col (elements w l.path items.toList)
    | _ => value look w l
  | .entry p =>
    match adding w (Display.entryAt p) with
    | some at_ => .col [hole w at_, t "", .slot 0, t ""]
    | none => .col [.row [occ w (Display.entryAt p) .entryPoint (point .ink), .slot 0], t ""]
  | .end_ =>
    match adding w Display.entriesPath with
    | some at_ => hole w at_
    | none => occ w Display.entriesPath .entryPoint (point .ink)
  | .label =>
    -- Where there's no value at all: the root of a document with none.
    hole w l.path
  | .params => value look w l
  | .paramType =>
    -- A parameter's definition, as its type: drawn if it has one, or one is being given.
    match l.value with
    | .record record =>
      let fields := record.toList
      if (slotOf fields Kinds.type_).isSome || pendingAt w (l.path ++ [.key Kinds.type_]) then
        .row [dim ": ", at_ w l.path fields Kinds.type_]
      else .row []
    | _ => .row []

end forms

/-! ## What a node looks up -/

/-- The cell a value is, if it's one. -/
def cellOf : Option Value → List CellId
  | some (.cell c) => [c]
  | _ => []

/-- The cells a node's own value names, whose definitions it may read:
itself if it's a cell; a record's labels, for their names, and the cells
its fields hold. A literal reads none. -/
def stored (l : Label) : List CellId :=
  match l.value with
  | .cell c => [c]
  | .record fields =>
    if l.leaf then []
    else fields.toList.map (·.1) ++ fields.toList.filterMap fun (_, x) => match x with | .cell c => some c | _ => none
  | _ => []

/-- The label of a field the selection is adding to a record, which the
record doesn't hold yet. -/
def pending (sel : Option Selection) (l : Label) : List CellId :=
  match l.value with
  | .record _ =>
    if l.leaf then []
    else
      match pendingIn { selection := sel } l.path with
      | some (.key k) => [k]
      | _ => []
  | _ => []

/-- A node's first keys: what its value names, and what the selection adds. -/
def keys1 (sel : Option Selection) (l : Label) : List CellId := pending sel l ++ stored l

/-- The cells a definition names, in its fields and the lists they hold. -/
def mentions : Value → List CellId
  | .record fields => fields.toList.flatMap fun (_, x) => match x with
    | .cell c => [c]
    | .list items => items.toList.filterMap fun (_, y) => match y with | .cell c => some c | _ => none
    | _ => []
  | _ => []

/-- The cells whose definitions a node reads further into than a name: a
cell itself, for its kind; a record's kind, for its fields and its
projection; a call's function, for its parameters. -/
def through (l : Label) : List CellId :=
  match l.value with
  | .cell c => [c]
  | .record _ =>
    if l.leaf then [] else cellOf (l.value.field? Kinds.isa) ++ cellOf (l.value.field? Kinds.function)
  | _ => []

/-- The cells those definitions name. -/
def keys2 (l : Label) (look : CellId → Option Value) : List CellId :=
  (through l).flatMap fun k => match look k with
    | some d => mentions d
    | none => []

/-! ## Under the definitions -/

/-- A cell's definition, under what a part is drawn under. -/
def get (u : Under.Value) (c : CellId) : Option Value := lookup u.2 c

def touches (d : Under.Edit) (c : CellId) : Bool := d.2.any (writes c)

/-- A cell no edit of a run writes has the definition it had. -/
theorem get_untouched (u : Under.Value) (d : Under.Edit) (c : CellId) (h : touches d c = false) :
    get (Under.apply d u) c = get u c := by
  show ((run cellsEdits d.2 u.2)[c]?).orElse _ = (u.2[c]?).orElse _
  rw [cells_untouched d.2 u.2 c h]

/-- Whether a path is one step in from another. -/
def stepIn : Path → Path → Bool
  | [_], [] => true
  | a :: as, b :: bs => a == b && stepIn as bs
  | _, _ => false

/-- Whether a selection is at a node, or one step in. `depth` is how long
the selection's path is, worked out once for a walk: most nodes are at
another depth, by their labels, and are told so by two comparisons of
numbers. -/
def near (depth : Nat) (sel : Option Selection) (l : Label) : Bool :=
  match sel with
  | some s => (depth == l.depth && s.path == l.path) || (depth == l.depth + 1 && stepIn s.path l.path)
  | none => false

/-- The selection, as a node sees it: only if it's at the node, or one step
in, and as deep as the node's label says that is. One step in, at a kid
the node has, the kid shows what's typed, and the node sees only that
something is. -/
def seenBy (l : Label) (sel : Option Selection) : Option Selection :=
  match sel with
  | some s =>
    if s.path.length == l.depth && s.path == l.path then some s
    else if s.path.length == l.depth + 1 && stepIn s.path l.path then
      match s.path.getLast? with
      | some step =>
        if (l.value.pathStep? step).isSome then
          some { s with editing := s.editing.map (·.blank) }
        else some s
      | none => none
    else none
  | none => none

/-- How long a selection's path is. -/
def depthOf (sel : Option Selection) : Nat := (sel.map (·.path.length)).getD 0

theorem seenBy_far (l : Label) (sel : Option Selection) (h : near (depthOf sel) sel l = false) :
    seenBy l sel = none := by
  cases sel with
  | none => rfl
  | some s =>
    simp only [near, depthOf, Option.map_some, Option.getD_some, Bool.or_eq_false_iff] at h
    simp only [seenBy, h.1, h.2, Bool.false_eq_true, ite_false]

/-- What an evaluation's expression gave, for an evaluation's node. -/
def outcomeFor (results : List (Value × Outcome)) (l : Label) : Option Outcome :=
  match l.deep with
  | some v =>
    if v.kind? == some Kinds.evaluation then
      (v.field? Kinds.expression).bind fun e => (results.find? (·.1 == e)).map (·.2)
    else none
  | none => none

/-- What functions gave for a record, for the node of a record of a kind
a function may draw. -/
def layoutsFor (layouts : List (Value × Value × Value)) (l : Label) : List (Value × Value × Value) :=
  match l.deep with
  | some v => if v.kind? == some Kinds.evaluation then [] else layouts.filter (·.2.1 == v)
  | none => []

/-- The values errors are about, as a node sees them: its own, and those a
step in, which it may draw a mark for. -/
def failingFor (failing : List Path) (l : Label) : List Path :=
  failing.filter fun p => p == l.path || stepIn p l.path

/-- What a node sees of what a part is drawn with. -/
def view (seen : Display.Seen) (l : Label) : View :=
  ⟨seenBy l seen.selection, failingFor seen.failing l, outcomeFor seen.results l, layoutsFor seen.layouts.val l⟩

/-- What an edit of what a part is drawn under is, worked out once for a
walk: the states before and after, how deep each one's selection is,
whether what evaluations and functions gave, and what errors are about,
is the very same, whether any definition is written, whether the
selection is another, and whether the folds are. -/
structure Edited where
  before : Under.Value
  edit : Under.Edit
  depth : Nat
  depth' : Nat
  same : Bool
  sameFailing : Bool
  written : Bool
  moved : Bool
  refolded : Bool

def edited (c : Under.Value) (d : Under.Edit) : Edited :=
  ⟨c, d, depthOf c.1.selection, depthOf d.1.selection,
    equal d.1.results c.1.results && equal d.1.layouts c.1.layouts, equal d.1.failing c.1.failing, !d.2.isEmpty,
    decide (d.1.selection ≠ c.1.selection), !equal d.1.folds c.1.folds⟩

/-- Whether what a node sees could differ across an edit. A node nowhere
near either selection sees neither; one not drawn from its whole value
sees no result; and where the results and what functions gave are the very
same, no node sees them differ. -/
def differs (p : Edited) (l : Label) : Bool :=
  ((near p.depth p.before.1.selection l || near p.depth' p.edit.1.selection l) &&
      decide (seenBy l p.edit.1.selection ≠ seenBy l p.before.1.selection)) ||
    (!p.sameFailing && decide (failingFor p.edit.1.failing l ≠ failingFor p.before.1.failing l)) ||
    (l.deep.isSome && !p.same &&
      (decide (outcomeFor p.edit.1.results l ≠ outcomeFor p.before.1.results l) ||
        decide (layoutsFor p.edit.1.layouts.val l ≠ layoutsFor p.before.1.layouts.val l)))

theorem same_of_decide {α : Type} [DecidableEq α] (a b : α) (h : decide (a ≠ b) = false) : a = b :=
  Decidable.not_not.mp (of_decide_eq_false h)

theorem view_of_not_differs (c : Under.Value) (d : Under.Edit) (l : Label) (h : differs (edited c d) l = false) :
    view d.1 l = view c.1 l := by
  simp only [differs, edited, Bool.or_eq_false_iff] at h
  obtain ⟨⟨hsel, hfail⟩, hdeep⟩ := h
  have e0 : failingFor d.1.failing l = failingFor c.1.failing l := by
    cases he : equal d.1.failing c.1.failing with
    | true => rw [equal_sound _ _ he]
    | false =>
      have := hfail
      simp only [he, Bool.not_false, Bool.true_and] at this
      exact same_of_decide _ _ this
  have e1 : seenBy l d.1.selection = seenBy l c.1.selection := by
    cases hn : (near (depthOf c.1.selection) c.1.selection l || near (depthOf d.1.selection) d.1.selection l) with
    | false =>
      simp only [Bool.or_eq_false_iff] at hn
      rw [seenBy_far l _ hn.1, seenBy_far l _ hn.2]
    | true =>
      have := hsel
      simp only [hn, Bool.true_and] at this
      exact same_of_decide _ _ this
  have e23 : outcomeFor d.1.results l = outcomeFor c.1.results l ∧
      layoutsFor d.1.layouts.val l = layoutsFor c.1.layouts.val l := by
    cases hd : l.deep with
    | none => simp [outcomeFor, layoutsFor, hd]
    | some v =>
      cases he : (equal d.1.results c.1.results && equal d.1.layouts c.1.layouts) with
      | true =>
        simp only [Bool.and_eq_true] at he
        rw [equal_sound _ _ he.1, equal_sound _ _ he.2]
        exact ⟨rfl, rfl⟩
      | false =>
        have := hdeep
        simp only [hd, he, Option.isSome_some, Bool.not_false, Bool.true_and, Bool.or_eq_false_iff] at this
        exact ⟨same_of_decide _ _ this.1, same_of_decide _ _ this.2⟩
  simp only [view, e0, e1, e23.1, e23.2]

variable {D : Type} (shape : (CellId → Option Value) → View → Label → D)

/-- A node's own, by `shape`, from what nodes see by `seen`, under the
definitions of `u`: it reads those through its keys. `shape` is the
forms: a node's own from a lookup, what the node sees, and its label. -/
def ownBy (seen : Display.Seen) (u : Under.Value) (l : Label) : D :=
  Tree.reading2 get (fun l' => keys1 (seenBy l' seen.selection) l') keys2
    (fun l' look => shape look (view seen l') l') u l

/-- A node's own, under what a part is drawn under. -/
def own (u : Under.Value) (l : Label) : D := ownBy shape u.1 u l

/-! ## Where the selection is

A node sees the selection only where it's at the node or a step in, so the
nodes an edit of the selection can change are on the way to it: at paths
the selection's starts with. A node's path says so, and every node under
it is at a path that goes on from its own (`tree_nested`); so a walk for
the selection enters only the nodes on the way, to where it was and to
where it is, and none when it hasn't moved. -/

/-- Whether a node is on the way to a selection: the selection's path
starts with the node's. -/
def onWay (sel : Option Selection) (l : Label) : Bool :=
  match sel with
  | some s => l.path.isPrefixOf s.path
  | none => false

/-- Whether a node is on the way to the selection before an edit, or to
the one after, where they're not the same. -/
def enters (p : Edited) (l : Label) : Bool :=
  p.moved && (onWay p.before.1.selection l || onWay p.edit.1.selection l)

theorem stepIn_prefix (a b : Path) (h : stepIn a b = true) : b <+: a := by
  induction a generalizing b with
  | nil => cases b <;> simp [stepIn] at h
  | cons x xs ih =>
    cases b with
    | nil => exact List.nil_prefix
    | cons y ys =>
      simp only [stepIn, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1]
      exact List.cons_prefix_cons.mpr ⟨rfl, ih ys h.2⟩

/-- A node that isn't on the way to a selection isn't near it. -/
theorem near_off (depth : Nat) (sel : Option Selection) (x : Label) (h : onWay sel x = false) :
    near depth sel x = false := by
  cases sel with
  | none => rfl
  | some s =>
    simp only [onWay] at h
    have off : ¬ x.path <+: s.path := fun hp => by simp [List.isPrefixOf_iff_prefix.mpr hp] at h
    have at_ : (s.path == x.path) = false :=
      Bool.eq_false_iff.mpr fun e => off (by rw [eq_of_beq e]; exact List.prefix_refl _)
    have in_ : stepIn s.path x.path = false := Bool.eq_false_iff.mpr fun e => off (stepIn_prefix _ _ e)
    simp only [near, at_, in_, Bool.and_false, Bool.or_self]

/-- Nor is any node under it on the way. -/
theorem onWay_under (sel : Option Selection) (l x : Label) (h : l.path <+: x.path) (hl : onWay sel l = false) :
    onWay sel x = false := by
  cases sel with
  | none => rfl
  | some s =>
    simp only [onWay] at hl ⊢
    refine Bool.eq_false_iff.mpr fun hx => ?_
    have on : l.path <+: s.path := h.trans (List.isPrefixOf_iff_prefix.mp hx)
    simp [List.isPrefixOf_iff_prefix.mpr on] at hl

/-- Nor is a node under one that isn't entered. -/
theorem enters_under (p : Edited) (l x : Label) (h : l.path <+: x.path) (hl : enters p l = false) :
    enters p x = false := by
  simp only [enters, Bool.and_eq_false_iff, Bool.or_eq_false_iff] at hl ⊢
  rcases hl with hl | hl
  · exact Or.inl hl
  · exact Or.inr ⟨onWay_under _ l x h hl.1, onWay_under _ l x h hl.2⟩

/-- Whether a node is on the way to a fold, one set before an edit or one
set after, where the folds aren't the very same. -/
def folded (p : Edited) (l : Label) : Bool :=
  p.refolded &&
    (p.before.1.folds.any (fun f => l.path.isPrefixOf f.1) || p.edit.1.folds.any (fun f => l.path.isPrefixOf f.1))

/-- No fold is set at a path under one that's on the way to none. -/
theorem find_off (folds : List (Path × Bool)) (l x : Path) (h : l <+: x)
    (hl : folds.any (fun f => l.isPrefixOf f.1) = false) : folds.find? (·.1 == x) = none := by
  rw [List.find?_eq_none]
  intro f hf hx
  have e : f.1 = x := by simpa using hx
  have on : l.isPrefixOf f.1 = true := List.isPrefixOf_iff_prefix.mpr (e ▸ h)
  simp only [List.any_eq_false] at hl
  exact hl f hf on

/-- A node under one that's on the way to no fold has the fold it had,
set or not. -/
theorem folded_off (c : Under.Value) (d : Under.Edit) (l x : Label) (h : l.path <+: x.path)
    (hl : folded (edited c d) l = false) :
    d.1.folds.find? (·.1 == x.path) = c.1.folds.find? (·.1 == x.path) := by
  simp only [folded, Bool.and_eq_false_iff, Bool.or_eq_false_iff] at hl
  rcases hl with hl | hl
  · have same : d.1.folds = c.1.folds := equal_sound _ _ (by simpa [edited] using hl)
    rw [same]
  · have before := find_off c.1.folds _ _ h hl.1
    have after := find_off d.1.folds _ _ h hl.2
    rw [before, after]

/-- Where what evaluations and functions gave and what errors are about
is the same, a node that isn't entered sees what it saw. -/
theorem differs_off (c : Under.Value) (d : Under.Edit) (hs : (edited c d).same = true)
    (hf : (edited c d).sameFailing = true) (x : Label) (h : enters (edited c d) x = false) :
    differs (edited c d) x = false := by
  simp only [enters, Bool.and_eq_false_iff, Bool.or_eq_false_iff] at h
  rcases h with h | h
  · have same : d.1.selection = c.1.selection := by simpa [edited] using h
    simp only [edited, Bool.and_eq_true] at hs hf
    simp [differs, edited, same, hs.1, hs.2, hf]
  · simp [differs, near_off _ _ x h.1, near_off _ _ x h.2, hs, hf]

/-- Whether an edit could change a node's own doc: it changes what the
node sees, or writes one of its keys. -/
def stale (p : Edited) (l : Label) : Bool :=
  differs p l ||
    (p.written &&
      Tree.touched2 get touches (fun l' => keys1 (seenBy l' p.before.1.selection) l') keys2 p.before p.edit l)

/-- A node that sees the same by two states is drawn the same by them,
under the same definitions. -/
theorem ownBy_view (seen seen' : Display.Seen) (u : Under.Value) (l : Label) (h : view seen' l = view seen l) :
    ownBy shape seen' u l = ownBy shape seen u l := by
  have hs : seenBy l seen'.selection = seenBy l seen.selection := congrArg View.selection h
  simp only [ownBy, Tree.reading2, h, hs]

/-- A node's doc depends on what it's under only by the definitions. -/
theorem ownBy_cells (seen : Display.Seen) (u u' : Under.Value) (l : Label) (h : u'.2 = u.2) :
    ownBy shape seen u' l = ownBy shape seen u l := by
  have same : ∀ ks, Tree.only get ks u' = Tree.only get ks u := fun ks => by
    funext k
    simp only [Tree.only, get, h]
  simp only [ownBy, Tree.reading2, same]

/-- A node none of whose keys an edit writes is drawn, by what it saw, as
it was. -/
theorem own_untouched (c : Under.Value) (d : Under.Edit) (l : Label)
    (h : Tree.touched2 get touches (fun l' => keys1 (seenBy l' c.1.selection) l') keys2 c d l = false) :
    ownBy shape c.1 (Under.apply d c) l = ownBy shape c.1 c l :=
  Tree.reading2_touched get _ keys2 _ touches get_untouched c d l h

/-- A node that isn't stale is drawn as it was. -/
theorem own_stale (c : Under.Value) (d : Under.Edit) (l : Label) (hs : stale (edited c d) l = false) :
    own shape (Under.apply d c) l = own shape c l := by
  simp only [stale, Bool.or_eq_false_iff] at hs
  show ownBy shape d.1 (Under.apply d c) l = ownBy shape c.1 c l
  rw [ownBy_view shape c.1 d.1 _ l (view_of_not_differs c d l hs.1)]
  -- With no definition written, no key is touched.
  have untouched : Tree.touched2 get touches (fun l' => keys1 (seenBy l' c.1.selection) l') keys2 c d l = false := by
    cases he : d.2.isEmpty with
    | false => simpa [edited, he] using hs.2
    | true =>
      have none_ : d.2 = [] := by simpa using he
      simp [Tree.touched2, touches, none_]
  exact own_untouched shape c d l untouched

/-! ## Which cells a tree reads

A node's note is a few bits, one for each cell it reads, by the cell's id;
a tree's notes add them up (`Deui/Tree.lean`). So the note at a subtree's
top says of every node in it at once whether a definition written could
be one it reads, and a walk for a definition written goes only where the
notes say it could be: a part that reads none of them is told so by one
test. Two cells may share a bit, and then a walk reaches a node that
needn't have been asked; none is ever passed by that reads the cell. -/

/-- A cell's bit. -/
def bit (c : CellId) : Nat := 1 <<< (c.lo % 62).toNat

/-- The bits of some cells. -/
def maskOf (cs : List CellId) : Nat := cs.foldl (fun m c => m ||| bit c) 0

/-- Notes joined: either's bits. -/
def join (a b : Nat) : Nat := a ||| b

/-- Whether two sets of bits share none. -/
def miss (m w : Nat) : Bool := m &&& w == 0

theorem miss_join (w a b : Nat) (h : miss (join a b) w = true) : miss a w = true ∧ miss b w = true := by
  simp only [miss, join, beq_iff_eq] at h ⊢
  rw [Nat.and_or_distrib_right] at h
  exact Nat.or_eq_zero_iff.mp h

theorem miss_of_join (a x y : Nat) (h : miss a (x ||| y) = true) : miss a x = true ∧ miss a y = true := by
  simp only [miss, beq_iff_eq] at h ⊢
  rw [Nat.and_or_distrib_left] at h
  exact Nat.or_eq_zero_iff.mp h

theorem miss_bit (c : CellId) : miss (bit c) (bit c) = false := by
  simp only [miss, bit, Nat.and_self, Nat.one_shiftLeft]
  exact beq_false_of_ne (Nat.ne_of_gt (Nat.two_pow_pos _))

theorem miss_fold (w : Nat) : ∀ (cs : List CellId) (acc : Nat),
    miss (cs.foldl (fun m c => m ||| bit c) acc) w = true → miss acc w = true ∧ ∀ c ∈ cs, miss (bit c) w = true
  | [], _, h => ⟨h, fun _ hc => by simp at hc⟩
  | c :: cs, acc, h => by
    obtain ⟨h1, h2⟩ := miss_fold w cs (acc ||| bit c) h
    obtain ⟨h3, h4⟩ := miss_join w acc (bit c) h1
    refine ⟨h3, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h4
    · exact h2 x hx

theorem miss_of_fold (a : Nat) : ∀ (cs : List CellId) (acc : Nat),
    miss a (cs.foldl (fun m c => m ||| bit c) acc) = true → miss a acc = true ∧ ∀ c ∈ cs, miss a (bit c) = true
  | [], _, h => ⟨h, fun _ hc => by simp at hc⟩
  | c :: cs, acc, h => by
    obtain ⟨h1, h2⟩ := miss_of_fold a cs (acc ||| bit c) h
    obtain ⟨h3, h4⟩ := miss_of_join a acc (bit c) h1
    refine ⟨h3, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h4
    · exact h2 x hx

/-- Cells whose bits miss some others' aren't among them. -/
theorem miss_mem (ks ws : List CellId) (h : miss (maskOf ks) (maskOf ws) = true) : ∀ k ∈ ks, k ∉ ws := by
  intro k hk hw
  have h1 := (miss_fold (maskOf ws) ks 0 h).2 k hk
  have h2 := (miss_of_fold (bit k) ws 0 h1).2 k hw
  rw [miss_bit] at h2
  cases h2

/-- A node's note: the bits of the cells it reads, first and second. -/
def note (u : Under.Value) (l : Label) : Nat :=
  join (maskOf (stored l)) (maskOf (keys2 l (Tree.only get (stored l) u)))

/-- The cells a run of edits of the definitions writes one by one. -/
def writtenCells : List Model.CellsEdit → List CellId
  | [] => []
  | .set c _ :: rest => c :: writtenCells rest
  | .within c _ _ :: rest => c :: writtenCells rest
  | .all _ :: rest => writtenCells rest

/-- Whether a run of edits replaces every definition. -/
def anyAll (ces : List Model.CellsEdit) : Bool := ces.any fun
  | .all _ => true
  | .set _ _ => false
  | .within _ _ _ => false

theorem touches_written (d : Under.Edit) (c : CellId) (hall : anyAll d.2 = false) (hc : c ∉ writtenCells d.2) :
    touches d c = false := by
  obtain ⟨seen, ces⟩ := d
  simp only [touches]
  induction ces with
  | nil => rfl
  | cons ce rest ih =>
    simp only [anyAll, List.any_cons, Bool.or_eq_false_iff] at hall
    cases ce with
    | all _ => simp at hall
    | set x v =>
      simp only [writtenCells, List.mem_cons, not_or] at hc
      simp only [List.any_cons, writes, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨fun e => hc.1 e.symm, ih hall.2 hc.2⟩
    | within x steps w =>
      simp only [writtenCells, List.mem_cons, not_or] at hc
      simp only [List.any_cons, writes, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨fun e => hc.1 e.symm, ih hall.2 hc.2⟩

/-- The label a pending selection names, whichever record it's in. -/
def selKey (sel : Option Selection) : List CellId :=
  match sel with
  | some s =>
    if s.stage == .pending then
      match s.path.getLast? with
      | some (.key k) => [k]
      | _ => []
    else []
  | none => []

/-- What an edit writes, worked out once for a walk: the bits of the cells
it writes one by one, and whether every note is to be taken as hit, since
it replaces every definition, or writes the label the selection is adding
(which the record it's added to reads, and no note has). -/
structure Wrote where
  everywhere : Bool
  bits : Nat

def wrote (u : Under.Value) (d : Under.Edit) : Wrote :=
  let bits := maskOf (writtenCells d.2)
  ⟨anyAll d.2 || !miss (maskOf (selKey u.1.selection)) bits, bits⟩

/-- Whether an edit writes none of the cells a note has. -/
def Wrote.miss (w : Wrote) (m : Nat) : Bool := !w.everywhere && Derived.miss m w.bits

theorem Wrote.miss_join (w : Wrote) (a b : Nat) (h : w.miss (join a b) = true) :
    w.miss a = true ∧ w.miss b = true := by
  simp only [Wrote.miss, Bool.and_eq_true] at h ⊢
  obtain ⟨h1, h2⟩ := Derived.miss_join _ _ _ h.2
  exact ⟨⟨h.1, h1⟩, ⟨h.1, h2⟩⟩

/-- Whether an edit writes one of a node's keys. -/
def touched (u : Under.Value) (d : Under.Edit) (l : Label) : Bool :=
  Tree.touched2 get touches (fun l' => keys1 (seenBy l' u.1.selection) l') keys2 u d l

theorem pending_selKey (sel : Option Selection) (l : Label) : ∀ k ∈ pending sel l, k ∈ selKey sel := by
  intro k hk
  cases sel with
  | none =>
    simp only [pending, pendingIn] at hk
    split at hk <;> simp at hk
  | some s =>
    simp only [pending, pendingIn] at hk
    split at hk
    · split at hk
      · simp at hk
      · split at hk
        · next step heq =>
          split at heq
          · next hcond =>
            simp only [Bool.and_eq_true] at hcond
            simp only [List.mem_singleton] at hk
            subst hk
            simp [selKey, hcond.1, heq]
          · cases heq
        · simp at hk
    · simp at hk

theorem selKey_seenBy (sel : Option Selection) (l : Label) : ∀ k ∈ selKey (seenBy l sel), k ∈ selKey sel := by
  intro k hk
  cases sel with
  | none => simp [seenBy, selKey] at hk
  | some s =>
    simp only [seenBy] at hk
    split at hk
    · exact hk
    · split at hk
      · split at hk
        · split at hk
          · exact hk
          · exact hk
        · simp [selKey] at hk
      · simp [selKey] at hk

theorem cellOf_field (fields : Record) (x : CellId) :
    ∀ k ∈ cellOf ((Value.record fields).field? x),
      k ∈ fields.toList.filterMap fun (_, y) => match y with | .cell c => some c | _ => none := by
  intro k hk
  simp only [Value.field?, Ordered.get?_eq] at hk
  cases hf : fields.toList.find? (·.1 == x) with
  | none => simp [hf, cellOf] at hk
  | some f =>
    obtain ⟨l, y⟩ := f
    have hm : (l, y) ∈ fields.toList := List.mem_of_find?_eq_some hf
    rw [hf] at hk
    cases y with
    | cell c =>
      simp only [Option.map_some, cellOf, List.mem_singleton] at hk
      subst hk
      exact List.mem_filterMap.mpr ⟨(l, .cell k), hm, rfl⟩
    | blob _ => simp [cellOf] at hk
    | list _ => simp [cellOf] at hk
    | record _ => simp [cellOf] at hk

/-- The cells a node reads through are among those its value names. -/
theorem through_stored (l : Label) : ∀ k ∈ through l, k ∈ stored l := by
  intro k hk
  simp only [through] at hk
  simp only [stored]
  split at hk
  · exact hk
  · next fields hv =>
    split at hk
    · simp at hk
    · next hleaf =>
      simp only [hleaf, Bool.false_eq_true, ite_false, List.mem_append]
      rw [hv] at hk
      rcases List.mem_append.mp hk with h | h
      · exact Or.inr (cellOf_field fields _ k h)
      · exact Or.inr (cellOf_field fields _ k h)
  · simp at hk

theorem flatMap_same {α β : Type} (f g : α → List β) : ∀ xs : List α, (∀ x ∈ xs, f x = g x) →
    xs.flatMap f = xs.flatMap g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.flatMap_cons]
    rw [h x (by simp), flatMap_same f g xs fun y hy => h y (by simp [hy])]

/-- A node's second keys are the same looked up through its value's cells
alone: what the selection adds is a label, read for its name. -/
theorem keys2_stored (sel : Option Selection) (u : Under.Value) (l : Label) :
    keys2 l (Tree.only get (keys1 sel l) u) = keys2 l (Tree.only get (stored l) u) := by
  simp only [keys2]
  apply flatMap_same
  intro k hk
  have hs : (stored l).contains k = true := by simpa using through_stored l k hk
  have hk1 : (keys1 sel l).contains k = true := by
    simp only [keys1, List.contains_eq_mem, List.mem_append, decide_eq_true_eq]
    exact Or.inr (by simpa using hs)
  simp only [Tree.only, hs, hk1, ite_true]

/-- What a tree an edit's cells aren't read in has of each of its nodes:
none of the node's keys is written, its note is what it was, and if it's
a cell, the cell isn't written. -/
theorem quiet_node (u : Under.Value) (d : Under.Edit) (l : Label)
    (hsel : ∀ k ∈ selKey u.1.selection, touches d k = false) (hst : ∀ k ∈ stored l, touches d k = false)
    (hk2 : ∀ k ∈ keys2 l (Tree.only get (stored l) u), touches d k = false) :
    touched u d l = false ∧
      note (Under.apply d u) l = note u l ∧ ∀ c, l.value = .cell c → touchedBy d.2 c = false := by
  have stored_any : (stored l).any (touches d) = false := by
    simp only [List.any_eq_false]
    intro k hk
    simp [hst k hk]
  refine ⟨?_, ?_, ?_⟩
  · simp only [touched, Tree.touched2, Bool.or_eq_false_iff, List.any_eq_false]
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · rcases List.mem_append.mp hk with h | h
      · simp [hsel k (selKey_seenBy _ l k (pending_selKey _ l k h))]
      · simp [hst k h]
    · rw [keys2_stored] at hk
      simp [hk2 k hk]
  · simp only [note]
    rw [Tree.only_untouched get touches get_untouched (stored l) u d stored_any]
  · intro c hv
    exact hst c (by simp [stored, hv])

/-- What an edit that writes none of the cells a node's note has leaves
of the node: none of its keys is written, its note is what it was, and if
it's a cell, the cell isn't written. -/
theorem missed_node (u : Under.Value) (d : Under.Edit) (l : Label) (h : (wrote u d).miss (note u l) = true) :
    touched u d l = false ∧ note (Under.apply d u) l = note u l ∧
      ∀ c, l.value = .cell c → touchedBy d.2 c = false := by
  simp only [Wrote.miss, wrote, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    Bool.not_eq_false'] at h
  obtain ⟨⟨hall, hsel⟩, hm⟩ := h
  obtain ⟨h1, h2⟩ := miss_join _ _ _ hm
  exact quiet_node u d l (fun k hk => touches_written d k hall (miss_mem _ _ hsel k hk))
    (fun k hk => touches_written d k hall (miss_mem _ _ h1 k hk))
    (fun k hk => touches_written d k hall (miss_mem _ _ h2 k hk))

/-! ## A part's tree of nodes' own -/

/-- The tree's edit and what's kept after, for an edit of what a part is
drawn under and a run of edits of its seed. The nodes the edit makes
stale are taken again by one walk, which goes two ways at once: along the
selection's path, where it was and where it is, and wherever a note has
a definition that's written. Where what evaluations or functions gave
changed, or what errors are about, every node is asked. The tree's cells
are hung again by a walk beside the notes too: to the folds, where they
changed, and wherever a note has a definition that's written; and the
notes are taken again where a note has one. Then the seed's edits, as
the tree's and the notes'. -/
def owned.df (u : Under.Value) (seed : Seed) (t : Tree Label) (n : Tree Nat) (d : Under.Edit)
    (es : List Seed.Edit) : List (Tree.Edit D) × (Under.Value × Seed × Tree Label × Tree Nat) :=
  let u' := Under.apply d u
  let p := edited u d
  let w := wrote u d
  let made := treed.df (folded p) w.miss u' u seed t n d es
  let first :=
    if p.same && p.sameFailing then Tree.refreshGuided (own shape u') (stale p) (enters p) w.miss t n
    else Tree.refresh (own shape u') (stale p) t
  (first ++ Tree.Edit.mapRun (own shape u') made.1,
    (u', made.2, run (Tree.edits Label) made.1 t,
      Tree.Edit.noteRun (note u') join made.1 t (Tree.renote (note u') join w.miss t n)))

/-- A seed's tree of what's each node's own by `shape`, as an incremental
function of what a part is drawn under and the seed: its tree hung with
definitions, and each node's own. It keeps what it's under, the seed,
the tree, and the tree's notes of which cells its nodes read. -/
def owned : Cached (prod Under (runs Seeds)) (runs (Tree.edits D)) where
  Cache := Under.Value × Seed × Tree Label × Tree Nat
  f a :=
    let t := a.2.tree (linked (links a.1) follows)
    (Tree.map (own shape a.1) t, (a.1, a.2, t, Tree.notes (note a.1) join t))
  df k d := owned.df shape k.1 k.2.1 k.2.2.1 k.2.2.2 d.1 d.2

/-- The tree's derivative is right: its edits take each node's own to
what it is of the seed after its edits, under what it's drawn under
after its edit, and what's kept is what that would keep. -/
theorem owned_ok : (owned shape).ok := by
  intro a d
  obtain ⟨u, seed⟩ := a
  obtain ⟨du, es⟩ := d
  have nested : Tree.nested Label.over (seed.tree (linked (links u) follows)) :=
    tree_nested _ (linked_under (links u) follows) (linked_nested (links u) follows) _ _ _
  generalize ht : seed.tree (linked (links u) follows) = t at nested
  -- The tree's edits: a subtree the relinking passes is hung as it was.
  obtain ⟨t1, t2⟩ := treed_df_ok (folded (edited u du)) (wrote u du).miss (note u) join u seed du es
    (fun n v p h l ks e he hm => by
      have nest : Tree.nested Label.over (tree (linked (links u) n) p h v) :=
        tree_nested _ (linked_under (links u) n) (linked_nested (links u) n) v p h
      rw [e] at nest
      simp only [Tree.nested] at nest
      refine linked_same (links u) (links (Under.apply du u))
        (fun x => (∀ c, x.value = .cell c → touchedBy du.2 c = false) ∧ l.path <+: x.path) ?_ n v p h ?_
      · intro x c hq hv
        exact target_same _ _ _ _ c (folded_off u du l x hq.2 he) (cells_untouched du.2 u.2 c (hq.1 c hv))
      · intro x hx
        rw [e] at hx
        refine ⟨(missed_node u du x
          (Tree.notes_all (note u) join (wrote u du).miss (wrote u du).miss_join _ hm x hx)).2.2, ?_⟩
        rw [Tree.labels_node] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.prefix_refl _
        · exact nest.1 x hx)
  rw [ht] at t1 t2
  -- The nodes' own: the guided walk gives what the walk of every node does.
  have first : run (Tree.edits D)
      (if (edited u du).same && (edited u du).sameFailing then
        Tree.refreshGuided (own shape (Under.apply du u)) (stale (edited u du)) (enters (edited u du))
          (wrote u du).miss t (Tree.notes (note u) join t)
      else Tree.refresh (own shape (Under.apply du u)) (stale (edited u du)) t)
      (Tree.map (own shape u) t) = Tree.map (own shape (Under.apply du u)) t := by
    have whole := Tree.refresh_ok (own shape u) (own shape (Under.apply du u)) (stale (edited u du)) t
      fun l _ h => own_stale shape u du l h
    cases hp : ((edited u du).same && (edited u du).sameFailing) with
    | false => exact whole
    | true =>
      simp only [Bool.and_eq_true] at hp
      simp only [ite_true]
      rw [Tree.refreshGuided_eq _ _ (enters (edited u du)) Label.over (note u) join _ (wrote u du).miss_join
        (fun l x hl hx hm => by
          have off : enters (edited u du) x = false := by
            rcases hx with rfl | hx
            · exact hl
            · exact enters_under _ l x hx hl
          have quiet := (missed_node u du x hm).1
          simp only [touched] at quiet
          simp only [stale, differs_off u du hp.1 hp.2 x off, Bool.false_or, Bool.and_eq_false_iff]
          exact Or.inr quiet) t nested]
      exact whole
  have made := Tree.redrawn_ok (own shape u) (own shape (Under.apply du u)) _ t
    (treed.df (folded (edited u du)) (wrote u du).miss (Under.apply du u) u seed t (Tree.notes (note u) join t)
      du es).1 first
  rw [t2] at made
  -- The notes' edits.
  have notes0 := Tree.renote_ok (note u) (note (Under.apply du u)) join (wrote u du).miss (wrote u du).miss_join
    (fun l h => (missed_node u du l h).2.1) t
  have notes := Tree.Edit.noteRun_run (note (Under.apply du u)) join
    (treed.df (folded (edited u du)) (wrote u du).miss (Under.apply du u) u seed t (Tree.notes (note u) join t)
      du es).1 t
  rw [t2] at notes
  show (run (Tree.edits D) _ _, (Under.apply du u, _, _, _)) = _
  simp only [owned, owned.df, ht, t1, t2, made, notes0, notes]
  rfl

/-! ## A part's lines -/

/-- Frames within their ribbon. -/
abbrev Framed : EditStructure := prod (latest Nat) (runs (Fit.edits Span))

/-- A part's lines, edited line by line. -/
abbrev Lines : EditStructure := runs (Lists.editStructure (Deui.whole (plain Line)))

/-- A seed's frames within the ribbon: each node's own doc, by the forms
for text in lines, as the frames the layout takes. -/
def framed : Cached (prod Under (runs Seeds)) Framed :=
  Cached.carrying (fun u : Under.Value => u.1.ribbon)
    (compose (owned Derived.shape) (cached (lift (Tree.framed id))))

theorem framed_ok : framed.ok :=
  Cached.carrying_ok _ _ (compose_ok _ _ (owned_ok _) (cached_ok _ (lift_ok _ (Tree.framed_ok id))))

/-- Its lines. -/
def lines : Cached (prod Under (runs Seeds)) Lines :=
  compose framed (compose (Fit.fit measure) (Cached.lift (cached Text.rows)))

/-- The lines' derivative is right: its edits take the lines to those of
the seed after its edits, under what it's drawn under after its edit. -/
theorem lines_ok : lines.ok :=
  compose_ok _ _ framed_ok (compose_ok _ _ (Fit.fit_ok measure) (Cached.lift_ok _ (cached_ok _ Text.rows_ok)))

end Progred.Derived
