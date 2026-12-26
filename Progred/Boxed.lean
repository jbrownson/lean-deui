import Progred.Derived.Part
import Progred.Form
import Deui.Nested

/-!
The projection, as boxes, cut per value: each value's own form
(`Progred/Form.lean`), by the first way of drawing that takes it, with a
slot for each thing inside it. A slot is the kid's place among the
value's own elements or fields (`Progred/Derived/Tree.lean`); where a
value has none, the node draws the hole itself. Which occurrence a
thing drawn is, and what of the selection a node reads, are
`Progred/Derived/Own.lean`'s; how it's put together is the Rust
version's: a list, a record or an open cell is between delimiters drawn
as tall as it is, and stacked, its parts are a column between them.

A node's form is from its label, the definitions its keys look up, and
the selection where it's at the node or a step in, so the laws about
which nodes an edit can change (`Derived.owned_ok`) hold of these forms
as they do of any. `forms` is a part's tree of them, kept; `part` and
`page` are its boxes from nothing.
-/

namespace Progred

open Deui Deui.Boxes

namespace Boxed

open Display (Hint)
open Derived (View Label editingAt pendingAt pendingIn name? shown slotOf valueOf ordered cellsOf fieldsOf
  selectedAmong projection adding)
open Form (sep)

def t (s : String) (face : Face := .ink) (mono : Bool := false) : Form := .text s face mono
def dim (s : String) : Form := .text s .dim

/-- Each line of the diagnostic keeps its own indentation, including
lines after a blank line. The first line shares the arrow's baseline. -/
def diagnostic (message : String) : Form :=
  .col ((message.split '\n').toList.map fun line => Form.wrapped line.copy .error) 2

/-- The value at a path drawn as a line: text in quotes, a number as its
digits; or, in its place, what's typed there that the document hasn't. -/
def line (path : Path) (v : Value) (typed : Option String) : Form :=
  let content (face : Face) (shown : String) : Form := .line path (typed.getD shown) face
  match v.text? with
  | some str =>
    let shown := typed.getD str
    let quote := t "\"" .string
    -- A sibling would sit on the first baseline. Include the closing
    -- quote in the last displayed row. Carets still use the field's text.
    if shown.contains '\n' then .row [quote, .line path (shown ++ "\"") .string]
    else .row [quote, .line path shown .string, quote]
  | none =>
    match v.u64? with
    | some n => content .number (toString n)
    | none =>
      match v.f64? with
      | some x => .row [content .number (Display.number x), .space 2, .subscript "f64"]
      | none => content .ink ""

/-- A list's elements as they're drawn: each with the place to insert
before it, where there's one, and the place after the last. -/
structure Elements where
  items : List (Option Occ × Form)
  last : Option Occ

namespace Elements

def place (o : Option Occ) : List Form := (o.map fun o => Form.marked o .point).toList

/-- Each with its place at its start, and the last's at its end: places
that take no room. -/
def beside (e : Elements) : List Form :=
  match e.items.reverse with
  | [] => place e.last
  | (before, item) :: rest =>
    (rest.reverse.map fun (before, item) => (.row (place before ++ [item]) : Form)) ++
      [.row (place before ++ [item] ++ place e.last)]

/-- On one line: the commas between them are the places to insert. -/
def flat (e : Elements) : Form :=
  let comma (o : Option Occ) : Form :=
    match o with
    | some o => .marked o (dim ", ")
    | none => dim ", "
  match e.items with
  | [] => .row (place e.last)
  | (before, item) :: rest =>
    .row (place before ++ item :: (rest.flatMap fun (before, item) => [comma before, item]) ++ place e.last)

/-- One under another: the gaps between them are the places to insert,
across the list's width, with half a gap before the first and after the
last. -/
def stacked (e : Elements) : Form :=
  match e.items with
  | [] => .row (place e.last)
  | (before, item) :: rest =>
    .col (.strip 2 before :: item :: (rest.flatMap fun (before, item) => [.strip 4 before, item]) ++ [.strip 2 e.last])
      0 1

end Elements

/-- A list between its delimiters, on one line if it fits, else its
elements one under another. -/
def container (delim : Delim) (e : Elements) : Form := .around delim (.alt e.flat e.stacked)

/-- A head and what it's the head of: beside it where that fits, else
under it, set in. -/
def hug (head body : Form) : Form :=
  .alt (.row [head, .space 6, body]) (.col [head, .indent body] 2)

/-- A field: its label and its value, to be put together one of two ways. -/
structure Field where
  label : Form
  value : Form

/-- On a line with other fields. -/
def Field.flat (f : Field) : Form := .row [f.label, dim " ", f.value]

/-- On lines of its own. -/
def Field.stacked (f : Field) : Form := hug f.label f.value

/-- Fields between braces: on one line where they fit, else one under
another. `end_`, a place to add one, rides at the end of the last. -/
def braced (shown : List Field) (end_ : List Form := []) : Form :=
  let flat : Form := .row (sep (dim ", ") (shown.map Field.flat) ++ end_)
  let lines : List Form := match (shown.map Field.stacked).reverse with
    | last :: before => before.reverse ++ [.row (last :: end_)]
    | [] => end_
  .around .brace (.alt flat (.col lines 2))

section forms

variable (look : CellId → Option Value) (w : View)

/-- A form, as an occurrence: a value an error is about is marked so. -/
def occ (path : Path) (kind : OccKind) (d : Form) (cell : Option CellId := none) : Form :=
  .marked ⟨path, kind, kind == .value && w.failing.contains path, cell⟩ d

/-- A hole: a place with no value, or the query being typed into it. -/
def hole (path : Path) (empty : Form := .frame) : Form :=
  match editingAt w path .pending with
  | some (typed, _) => occ w path .hole (.line path typed .ink true)
  | none =>
    match editingAt w path .edge with
    | some (typed, _) => occ w path .hole (.line path typed .ink true)
    | none => occ w path .hole empty

/-- A record's name where it has none: `missing`, or what's being typed. -/
def nameHole (path : Path) (missing : String) : Form :=
  match editingAt w path .edge, editingAt w path .pending with
  | some (typed, _), _ => occ w path .value (.line path typed .name)
  | _, some (typed, _) => occ w path .hole (.line path typed .name)
  | none, none => occ w path .hole (dim missing)

/-- A field's value: its kid's slot, or the hole where it has none. -/
def at_ (path : Path) (fields : List (CellId × Value)) (l : CellId) : Form :=
  match slotOf fields l with
  | some i => .slot i
  | none => hole w (path ++ [.key l])

/-- A record's name: its kid's slot, or `missing` where it has none. -/
def nameAt (path : Path) (fields : List (CellId × Value)) (missing : String) : Form :=
  match slotOf fields Kinds.name with
  | some i => .slot i
  | none => nameHole w (path ++ [.key Kinds.name]) missing

/-- A cell: open, its definition, hung under it, in parentheses; closed,
its name, or its kind and short id. One with no definition, the
document's or the library's, has nothing hung under it, and is drawn
open on a hole, where a definition is given. -/
def cell (path : Path) (opened : Bool) (c : CellId) : Form :=
  if opened then .around .paren (.slot 0)
  else if (look c).isNone then .around .paren (hole w (path ++ [.follow]))
  else if w.preset == .raw then dim c.short
  else
    match name? look c with
    | some n => t n .name
    | none =>
      match (look c).bind (·.kind?) with
      | some k => .around .paren (.row [t (shown look k) .name, dim (" " ++ c.short)])
      | none => dim c.short

/-- The place to insert between two of a list's positions. -/
def insertion (path : Path) (before after : Option Position) : Occ :=
  ⟨path ++ [.element (Position.between before after)], .insertion, false, none⟩

/-- A list's elements, each in its slot, with the place to insert before
it. `places` are the positions in order, each with whether an element is
there: one that isn't is the hole of an element being added, which is its
own place, with no place to insert beside it. -/
def elementsFrom (path : Path) : Option (Position × Bool) → List (Position × Bool) → Nat → List (Option Occ × Form)
  | _, [], _ => []
  | prev, (p, there) :: rest, i =>
    let beside := !there || (prev.map (·.2)).getD false
    let place := if beside then none else some (insertion path (prev.map (·.1)) (some p))
    let item : Form := if there then .slot i else hole w (path ++ [.element p])
    (place, item) :: elementsFrom path (some (p, !there)) rest (if there then i + 1 else i)

/-- A list's elements, with a place to insert before each and after the
last, and the hole of an element being added. -/
def elements (path : Path) (items : List (Position × Value)) : Elements :=
  -- The element being added, if the selection is pending in this list.
  let pending : Option Position :=
    match pendingIn w path with
    | some (.element p) => if items.any (·.1 == p) then none else some p
    | _ => none
  -- Each position, and whether an element is there.
  let places : List (Position × Bool) :=
    match pending with
    | some p =>
      (items.filter fun (q, _) => Position.lt q p).map (fun (q, _) => (q, true)) ++ [(p, false)] ++
        (items.filter fun (q, _) => !Position.lt q p).map fun (q, _) => (q, true)
    | none => items.map fun (q, _) => (q, true)
  let last := match places.getLast? with
    | some (p, there) => if there then some (insertion path (some p) none) else none
    | none => some (insertion path none none)
  ⟨elementsFrom w path none places 0, last⟩

def list (path : Path) (items : List (Position × Value)) : Form :=
  if w.containerClosed then .row [.disclosure true, dim "[…]"]
  else container .bracket (elements w path items)

/-- A field: its label, and its value. In `Raw`, labels show short IDs instead of names. -/
def field (path : Path) (fields : List (CellId × Value)) (l : CellId) : Field :=
  let fieldPath := path ++ [.key l]
  let name := w.selection.bind (·.labelAt fieldPath)
  let labelForm := if w.preset == .raw && name.isNone then dim l.short
    else t (name.getD (shown look l)) .label
  ⟨occ w fieldPath .label (.row [labelForm, dim ":"]) (some l), at_ w path fields l⟩

/-- The label being typed for a new field, if the selection is adding one
to the record at a path. -/
def newLabel (path : Path) : List Field :=
  match editingAt w path .label with
  | some (typed, _) => [⟨.row [occ w path .fieldEnd (.line path typed .label true), dim ": ", .frame], .row []⟩]
  | none => []

/-- The field whose value is being given, if the selection is pending at a
field the record at a path doesn't have yet: its label, and the hole. -/
def pendingField (path : Path) (fields : List (CellId × Value)) : List Field :=
  match pendingIn w path with
  | some (.key l) => if fields.any (·.1 == l) then [] else [field look w path fields l]
  | _ => []

/-- A raw record: `{label: value, …}`, with a place at its end to add a
field. In `Raw`, fields stay in cell-ID order rather than sorting by name. -/
def record (path : Path) (fields : List (CellId × Value)) : Form :=
  if w.containerClosed then .row [.disclosure true, dim "{…}"] else
  let adding := pendingField look w path fields ++ newLabel w path
  let items := if w.preset == .raw then fields else ordered look fields
  let shown := items.map fun (l, _) => field look w path fields l
  let end_ := if adding.isEmpty then [occ w path .fieldEnd .point] else []
  braced (shown ++ adding) end_

/-- The fields a layout names, across all its alternatives. Each alternative
supplies its own missing parts, so the enclosing form can reserve these keys. -/
def layoutFields : Node → List CellId
  | .panes left right => layoutFields left ++ layoutFields right
  | .part key => [key]
  | .row children | .column children | .either children => children.flatMap layoutFields
  | .indent child | .center child | .pad _ child | .border child => layoutFields child
  | .words _ | .faint _ | .rule | .drawing .. => []

/-- Follow a projection with the record's other fields and the field
being added. A part that's a hole already has a place to type in.
With nothing to add, leave the projection alone. -/
def withFields (path : Path) (fields : List (CellId × Value)) (covered : List CellId) (content : Form) : Form :=
  let rest := (ordered look fields).filter fun x => x.1 != Kinds.isa && !covered.contains x.1
  let pending := if selectedAmong w path covered then [] else pendingField look w path fields
  let extra := rest.map (fun x => field look w path fields x.1) ++ pending ++ newLabel w path
  if extra.isEmpty then content else hug content (braced extra)

/-- A record of a kind: `kind name {fields}`, its kind's fields first, each
a hole where missing, then the rest. A reference preview can use the
kind's slot as its heading to retain the identity of that use. -/
def kinded (path : Path) (k : CellId) (fields : List (CellId × Value))
    (heading : Option Form := none) : Form :=
  let declared := (fieldsOf look k).filter (· != Kinds.name)
  let hasName := (fieldsOf look k).contains Kinds.name || (slotOf fields Kinds.name).isSome
  let rest := (ordered look fields).filter fun (l, _) =>
    l != Kinds.isa && l != Kinds.name && !declared.contains l
  let pending := if selectedAmong w path declared then [] else pendingField look w path fields
  let parts := declared.map (field look w path fields) ++ (rest.map fun (l, _) => field look w path fields l) ++
    pending ++ newLabel w path
  let name := if hasName then [t " ", nameAt w path fields "name"] else []
  let head := [heading.getD (t (shown look k) .name)] ++ name
  if parts.isEmpty then .row head else .row (head ++ [t " ", braced parts])

/-- A notebook: its entries; one with no list of them, as a field. -/
def notebook (path : Path) (fields : List (CellId × Value)) : Form :=
  match valueOf fields Kinds.entries with
  | some (.list _) =>
    -- The root has separate entry parts. An embedded notebook needs
    -- its own selectable mark, including when its entries are empty.
    .col [dim "notebook", .indent (at_ w path fields Kinds.entries)]
  | _ => .row [t "notebook " .name, (field look w path fields Kinds.entries).stacked]

/-- The arrow and name remain when the section hides its body. -/
def section_ (path : Path) (fields : List (CellId × Value)) : Form :=
  let header := Form.row [.disclosure w.containerClosed, nameAt w path fields "section"]
  if w.containerClosed then header else .col [header, .indent (at_ w path fields Kinds.sectionBody)]

/-- A literal shape is available immediately. A request uses only its
own answer in the layouts already narrowed to this kind. -/
def layerResult (answers : List ProjectionAnswer) : DrawingLayer → Option LayerResult
  | .graphic g => some (.ready [g])
  | .request job => answers.findSome? fun
    | .layer _ key result => if key == job then some result else none
    | .computed .. => none

/-- Draw successful layers in document order. A pending or failed layer
leaves the others visible, with one notice inside the canvas. -/
def drawingLayers (answers : List ProjectionAnswer) (width height : Nat)
    (layers : List DrawingLayer) : List Graphic :=
  let results := layers.map (layerResult answers)
  let graphics := results.flatMap fun
    | some (.ready gs) => gs
    | _ => []
  let problem := results.findSome? fun
    | some (.failed message) => some (Display.brief message)
    | _ => none
  if height < 28 || width < 30 || (problem.isNone && results.all Option.isSome) then graphics
  else
    let text := problem.getD "Drawing…"
    let rec fit : Nat → String
      | 0 => "…"
      | n + 1 =>
        let s := (text.take (n + 1)).toString ++ "…"
        if Font.sans.width 13 s + 16 ≤ width then s else fit n
    let notice := if Font.sans.width 13 text + 16 ≤ width then text else fit text.length
    if graphics.isEmpty && problem.isNone then
      let x := (width - Font.sans.width 13 notice) / 2
      [.label (x * 16) ((height / 2 + 5) * 16) notice 13 0x565962]
    else
      graphics ++ [.rect 0 0 (width * 16) (26 * 16) 0 0xf7f7f7,
        .label (8 * 16) (18 * 16) notice 13 (if problem.isSome then 0xa22b19 else 0x565962)]

/-- Complete a single alternative before fitting it. Fields named only in
other alternatives still use their original child slots. An absent field
needs a label here only while its value is being entered. -/
def completeBranch (path : Path) (fields : List (CellId × Value)) (keys present : List CellId)
    (body : Form) : Form :=
  let missing := fun k => k != Kinds.isa && keys.contains k && !present.contains k
  let rest := (ordered look fields).filter fun x => missing x.1
  let pending := if selectedAmong w path keys && !selectedAmong w path present
    then pendingField look w path fields else []
  let extra := rest.map (fun x => field look w path fields x.1) ++ pending
  if extra.isEmpty then body else hug body (braced extra)

/-- The first alternative that fits, falling back to the last one. -/
def alternatives : List Form → Form
  | [] => .row []
  | [f] => f
  | f :: g :: fs => .alt f (alternatives (g :: fs))

/-- A record, drawn by a layout: its parts are the record's own, at their
fields, so they're edited where they're drawn. -/
def layout (path : Path) (fields : List (CellId × Value)) : Node → Form
  | .panes left right => .panes (layout path fields left) (layout path fields right)
  | .row children => .row (children.map (layout path fields))
  | .column children => .col (children.map (layout path fields))
  | .indent child => .indent (layout path fields child)
  | .either children =>
    let keys := children.flatMap layoutFields
    alternatives (children.map fun child =>
      completeBranch look w path fields keys (layoutFields child) (layout path fields child))
  | .words content => .caption content .ink
  | .faint content => .caption content .dim
  | .center child => .center (layout path fields child)
  | .rule => .rule
  | .pad amount child => .pad amount (layout path fields child)
  | .border child => .border (layout path fields child)
  | .drawing width height layers => .drawing width height (drawingLayers w.layouts width height layers)
  | .part field => at_ w path fields field

/-- An evaluation and the fields it draws. A computed layout can
show fields of the evaluation record alongside the expression. -/
def evaluationWithFields (path : Path) (fields : List (CellId × Value)) (outcome : Option Outcome) :
    Form × List CellId :=
  let expression := at_ w path fields Kinds.expression
  let result : Form × List CellId :=
    match outcome with
    | some (.value shown type) =>
      let text := if shown.isEmpty then t type .dim else .row [t shown .result, t (" : " ++ type) .dim]
      (text, [])
    | some (.layout val _) =>
      match Node.read val with
      | some node => (layout look w path fields node, layoutFields node)
      | none => (dim "…", [])
    | some (.failed message _) => (diagnostic message, [])
    | none => (dim "…", [])
  let marked := match outcome with
    | some (.failed _ (some rel)) => occ w (Derived.diagnosticPath path rel) .diagnostic result.1
    | _ => occ w (path ++ [.key Kinds.evaluation]) .computed result.1
  (.alt (.row [expression, dim " → ", marked]) (.col [expression, .indent (.row [dim "→ ", marked])]),
    Kinds.expression :: result.2)

/-- An evaluation: its expression, then what it gives. -/
def evaluation (path : Path) (fields : List (CellId × Value)) (outcome : Option Outcome) : Form :=
  (evaluationWithFields look w path fields outcome).1

/-- A lambda: `name [params] → body`, with what it returns after the
parameters if it says, or is being told. -/
def lambda (path : Path) (fields : List (CellId × Value)) : Form :=
  let returns :=
    if (slotOf fields Kinds.returns).isSome || pendingAt w (path ++ [.key Kinds.returns]) then
      [dim " : ", at_ w path fields Kinds.returns]
    else []
  let body := at_ w path fields Kinds.body
  let slim := w.preset == .slim
  let named := slim && (slotOf fields Kinds.name).isSome
  let head := (if named then [t "def " .label] else []) ++
    [nameAt w path fields "λ", t " ", at_ w path fields Kinds.params] ++ returns
  let arrow := if named then " :=" else " →"
  .alt (.row (head ++ [dim (arrow ++ " "), body])) (.col [.row (head ++ [dim arrow]), .indent body])

/-- A local binding: `let x = val in body`, or stacked with `body` indented under it. -/
def let_ (path : Path) (fields : List (CellId × Value)) : Form :=
  let head := .row [t "let " .name, at_ w path fields Kinds.binding, dim " = ", at_ w path fields Kinds.value]
  let body := at_ w path fields Kinds.body
  .alt (.row [head, t " in " .name, body]) (.col [head, if w.preset == .slim then body else .indent body] 2)

/-- A call: the function, then its arguments by parameter; a function
written between two arguments goes between them. -/
def call (path : Path) (fields : List (CellId × Value)) : Form :=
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
    let fnPath := path ++ [.key Kinds.function]
    let token := match editingAt w fnPath .edge with
      | some _ => at_ w path fields Kinds.function
      | none => occ w fnPath .value (dim sym)
    let op := Form.row [dim " ", token, dim " "]
    withFields look w path fields [Kinds.function, a, b]
      (.around .paren (.row [at_ w path fields a, op, at_ w path fields b]))
  | _, _ =>
    let head := at_ w path fields Kinds.function
    let known := match fn with
      | some (.cell c) => ((look c).bind (·.field? Kinds.params)).isSome
      | _ => false
    let complete := params.all fun l => (slotOf fields l).isSome
    let labelSelected := params.any fun l => w.selection.any fun sel =>
      sel.path == path ++ [.key l] && sel.stage == .label
    if w.preset == .slim && known && complete && !labelSelected then
      -- The argument identities and order are already known. Do not print
      -- a duplicate record label for each argument. The Plain/Raw views
      -- and incomplete calls still expose the labelled fields.
      let args := params.map (at_ w path fields)
      let shown := if args.isEmpty then .row [head, dim ""]
        else .row [head, dim " ", .around .paren
          (.alt (.row (sep (dim ", ") args)) (.col args 2))]
      withFields look w path fields (Kinds.function :: params) shown
    else
      let extra := (ordered look fields).filter fun (l, _) =>
        l != Kinds.isa && l != Kinds.function && !params.contains l
      let pending := if selectedAmong w path (Kinds.function :: params) then [] else pendingField look w path fields
      let parts := params.map (field look w path fields) ++ (extra.map fun (l, _) => field look w path fields l) ++
        pending ++ newLabel w path
      .row [head, t " ", braced parts]

/-- A value, by the first form that takes it, honoring the active view preset:
- `Raw`: pure GID primitives only (cells by short ID, blobs as hex, lists, and records — including literals).
- `Plain`: names, kinds (`kinded`), and literals (`text`, numbers, `bool`), with all domain/custom projections off.
- `All`: full domain projections and user-defined projections. -/
def drawn (l : Label) (heading : Option Form := none) : Form :=
  match l.value with
  | .cell c => cell look w l.path l.opened c
  | .blob b => .line l.path (GidText.hex b) .number
  | .list items => list w l.path items.toList
  | .record held =>
    let v := l.value
    let fields := held.toList
    if w.preset == .raw then record look w l.path fields
    else if (v.text?.isSome || v.u64?.isSome || v.f64?.isSome) && fields.length == 2 then line l.path v none
    else if v.literal? Kinds.bool == some [1] && fields.length == 2 then t "true" .name
    else if v.literal? Kinds.bool == some [0] && fields.length == 2 then t "false" .name
    else
      match v.kind? with
      | some k =>
        if w.preset == .plain || w.preset.hiddenKinds.contains k then kinded look w l.path k fields heading else
        let project := withFields look w l.path fields
        if k == Kinds.notebook then project [Kinds.entries] (notebook look w l.path fields)
        else if k == Kinds.section_ then project [Kinds.name, Kinds.sectionBody] (section_ w l.path fields)
        else if k == Kinds.evaluation then
          let made := evaluationWithFields look w l.path fields w.outcome
          project made.2 made.1
        else if k == Kinds.lambda then
          project [Kinds.name, Kinds.params, Kinds.returns, Kinds.body] (lambda w l.path fields)
        else if k == Kinds.let_ then
          project [Kinds.binding, Kinds.value, Kinds.body] (let_ w l.path fields)
        else if k == Kinds.call then call look w l.path fields
        else if k == Kinds.valueWrapper then
          project [Kinds.name, Kinds.value]
            (.row [nameAt w l.path fields "name", t " = ", at_ w l.path fields Kinds.value])
        else
          match projection look w.layouts k with
          | some node => project (layoutFields node) (layout look w l.path fields node)
          | none =>
            let base := kinded look w l.path k fields heading
            match w.projectionError with
            | some err => hug base (.row [t "! " .error, diagnostic err])
            | none => base
      | none => record look w l.path fields

/-- A value at its path, as an occurrence; one being typed over shows
what's typed in its place: a picker's query, or its own line. -/
def value (l : Label) : Form :=
  let cell := match l.value with
    | .cell c => some c
    | _ => none
  match editingAt w l.path .edge with
  | some (typed, query) =>
    if query then occ w l.path .value (.line l.path typed .ink true) cell
    else if let .blob _ := l.value then occ w l.path .value (.line l.path typed .number)
    else if w.preset == .raw then occ w l.path .value (drawn look w l) cell
    else occ w l.path .value (line l.path l.value (some typed)) cell
  | none => occ w l.path .value (drawn look w l) cell

/-- A node's own form, as its place asks. -/
def shape (l : Label) : Form :=
  match l.hint with
  | .value _ => value look w l
  | .name missing =>
    if w.preset == .raw then value look w l
    else
      -- A record's name, typed in place; without one, `missing` in its place.
      let bare (text : String) : Form := .line l.path text .name
      match editingAt w l.path .edge, editingAt w l.path .pending with
      | some (typed, _), _ => occ w l.path .value (bare typed)
      | _, some (typed, _) => occ w l.path .hole (bare typed)
      | none, none =>
        match l.value.text? with
        -- A name with nothing in it: its text, where the caret is, is before
        -- what stands for it.
        | some n => occ w l.path .value (if n.isEmpty then .row [bare "", dim missing] else bare n)
        | none => value look w l
  | .param =>
    if !w.preset.projected then value look w l
    else
      -- Keep the parameter itself selectable for structural edits. Its
      -- definition draws the editable name and optional type together.
      match l.value, editingAt w l.path .edge with
      | .cell c, none =>
        let declaration := if l.opened && (look c matches some (.record _)) then .slot 0
          else t (shown look c) .name
        occ w l.path .value declaration (some c)
      | _, _ => value look w l
  | .entries =>
    if !w.preset.projected then value look w l
    else
      -- A notebook's entries, one under another, numbered.
      match l.value with
      | .list items =>
        let parts := (elements w l.path items.toList).beside
        let numbered := (List.range parts.length).zip parts |>.map fun (i, d) =>
          (.row [dim (toString (i + 1) ++ (if i < 9 then "  " else " ")), d] : Form)
        .col (sep (t "") numbered)
      | _ => value look w l
  | .body =>
    if !w.preset.projected then value look w l
    else
      -- A section's body, one under another.
      match l.value with
      | .list items => .col (elements w l.path items.toList).beside
      | _ => value look w l
  | .entry p =>
    -- A part that's an entry of the root notebook: the place to add an
    -- entry before it, and the entry. An entry being added before it is a
    -- line of its own, and takes that place.
    match adding w (Display.entryAt p) with
    | some at_ => .col [hole w at_, t "", .slot 0, t ""]
    | none => .col [.row [occ w (Display.entryAt p) .entryPoint .point, .slot 0], t ""]
  | .end_ =>
    match l.value with
    | .record fields =>
      let values := fields.toList
      let extras := (ordered look values).filter (·.1 != Kinds.entries)
      let shown := extras.map (fun x => field look w l.path values x.1)
      let adding := pendingField look w l.path values ++ newLabel w l.path
      let last := if adding.isEmpty then [occ w l.path .fieldEnd .point] else []
      let entries := at_ w l.path values Kinds.entries
      if extras.isEmpty && adding.isEmpty then entries
      else .col [entries, braced (shown ++ adding) last]
    | _ =>
      match adding w Display.entriesPath with
      | some at_ => hole w at_
      | none => occ w Display.entriesPath .entryPoint (dim "+ Add entry")
  | .label =>
    -- Where there's no value at all: the root of a document with none.
    if l.path.isEmpty then
      hole w l.path (.alt (dim "Click or press Tab to start") (.alt (dim "Click or press Tab") (dim "Start")))
    else dim "This location is no longer available"
  | .params => value look w l
  | .paramType =>
    if !w.preset.projected then value look w l
    else
      match l.value with
      | .record record =>
        let fields := record.toList
        let name := nameAt w l.path fields "name"
        if (slotOf fields Kinds.type_).isSome || pendingAt w (l.path ++ [.key Kinds.type_]) then
          .row [name, dim ": ", at_ w l.path fields Kinds.type_]
        else name
      | _ => .row []

end forms

/-! ## A part's forms, kept -/

/-- A part's tree of forms: each node's own, as an incremental function
of what a part is drawn under and its seed. An edit takes again the forms
of the nodes it could change, and no others. -/
def forms : Cached (prod Derived.Under (runs Derived.Seeds)) (runs (Tree.edits Form)) := Derived.owned shape

theorem forms_ok : forms.ok := Derived.owned_ok shape

def formsU : Lists.UnderCached Derived.Under (runs Derived.Seeds) (runs (Tree.edits Form)) :=
  Derived.ownedU shape

theorem formsU_ok : formsU.ok := Derived.ownedU_ok shape

/-! ## Boxes, from nothing -/

/-- A form's boxes, with its kids' boxes in their slots: what a tree of
forms' boxes are worked out by, from the leaves up. -/
def boxed (l : Look) (form : Form) (kids : List (Box Mark)) : Box Mark := form.box l kids.toArray

/-- A tree of forms' boxes: each node's own form's, with its kids' in
their slots. -/
def boxOf (l : Look) (t : Tree Form) : Box Mark := Tree.top (Tree.folds (boxed l) t)

/-- A form's boxes only put its kids' boxes in places: with a slot for
each kid they have those slots and no others, and filled they're the
form's boxes of the kids'. -/
theorem boxed_plain (l : Look) : Plain (boxed l) where
  fills form kids := by
    refine Form.box_fill l _ _ _ (fun i => ?_) form
    simp only [List.getElem?_toArray, List.getElem?_mapIdx]
    cases hk : kids[i]? with
    | none => simp [Look.line, Box.fill]
    | some k => simp [Box.fill, hk]
  stands form kids := by
    refine Form.box_every l _ _ (fun i => ?_) form
    simp only [List.getElem?_toArray, List.getElem?_mapIdx]
    cases hk : kids[i]? with
    | none => exact Box.every_leaf _ _
    | some k => exact Box.every_slot.mpr ⟨k, hk, rfl, rfl, rfl⟩

/-- A part's forms, from nothing. -/
def partForms (seen : Display.Seen) (cells : Derived.Cells) (e : Display.Entry) : Tree Form :=
  (forms.f ((Derived.narrow e seen, cells), Derived.seed e)).1

/-- A part's boxes. -/
def part (l : Look) (seen : Display.Seen) (cells : Derived.Cells) (e : Display.Entry) : Box Mark :=
  boxOf l (partForms seen cells e)

end Boxed

end Progred
