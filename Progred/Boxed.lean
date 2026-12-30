import Progred.Derived.Part
import Progred.ListAction
import Progred.Form
import Progred.Slim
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

open Display (Hint ValueRole)
open Derived (View Label editingAt pendingAt pendingIn name? shown slotOf valueOf ordered cellsOf fieldsOf
  selectedAmong projection adding)
open Form (sep)

def t (s : String) (face : Face := .ink) (mono : Bool := false) : Form := .text s face mono
def dim (s : String) : Form := .text s .dim

def kw (s : String) : Form := t s .keyword
def op (s : String) : Form := t s .operator

/-- Normal typographic parentheses for a one-line phrase; grow around
it only when a group actually needs multiple lines. -/
def codeGroup (f : Form) : Form :=
  .alt (.row [dim "(", f, dim ")"]) (.around .paren f)

/-- Keep quoted identifiers editable: the quotation marks belong to the
projection, not to the field's text or its caret coordinates. -/
def identifier (name : String) (form : Form) : Form :=
  if Slim.needsQuotes name then .row [dim "«", form, dim "»"] else form

/-- Aliases for the built-ins with well-known Lean names. The graph cell
and its identity stay the same; custom domain functions keep their names. -/
def codeSpelling (name : String) : String :=
  match name with
  | "map" => "List.map" | "filter" => "List.filter"
  | "fold" => "List.foldl" | "range" => "List.range"
  | "length" => "List.length" | "head" => "List.headD"
  | "tail" => "List.tail" | "isEmpty" => "List.isEmpty"
  | "nth" => "List.getD" | "concat" => "List.flatten"
  | "Text" => "String" | "show" => "toString"
  | "absolute" => "Float.abs" | "maximum" => "max" | "minimum" => "min"
  | "sin" => "Float.sin" | "cos" => "Float.cos" | "sqrt" => "Float.sqrt"
  | "pi" => "π"
  | "toFloat" => "Nat.toFloat"
  | "implicit sphere" => "CAD.sphere"
  | "implicit box" => "CAD.cuboid"
  | "implicit union" => "CAD.union"
  | "implicit intersection" => "CAD.intersection"
  | "implicit difference" => "CAD.difference"
  | "implicit translate" => "CAD.translate"
  | "implicit preview" => "implicitPreview"
  | "machining preview" => "machiningPreview"
  | "machining code" => "machiningCode"
  | "maximum of" => "maximumOf"
  | "point 3d" => "CAD.Point.mk"
  | "unit vector" => "CAD.Point.normalized"
  | "diagonal paths" => "diagonalPaths"
  | "knurl preview" => "knurlPreview"
  | "machining code with knurl" => "machiningCodeWithKnurl"
  | "knurled stock preview" => "knurledStockPreview"
  | "random key" => "randomKey"
  | "random between" => "randomBetween"
  | "indexed machining program" => "indexedMachiningProgram"
  | "invalid machining program" => "invalidMachiningProgram"
  | "Machining Program" => "CAD.ProgramResult"
  | "ball tip" => "CAD.ballTip"
  | "checked toolpaths" => "CAD.checkedRows"
  | "invalid toolpaths" => "CAD.invalidRows"
  | "Point 3D" => "CAD.Point"
  | "Toolpaths" => "CAD.PathAnswer"
  | "mono text" => "mono"
  | "Lean source projection" => "leanSourceProjection"
  | _ => name

def monoFace (tone : String) : Face :=
  match tone with
    | "keyword" => Face.keyword
    | "name" => Face.reference
    | "operator" => Face.operator
    | "type" => Face.typeName
    | "number" => Face.number
    | "string" => Face.string
    | "comment" => Face.dim
    | "error" => Face.error
    | "source-heading" => Face.sourceHeading
    | "source-heading-keyword" => Face.sourceHeadingKeyword
    | "source-heading-name" => Face.sourceHeadingName
    | "source-note" => Face.sourceNote
    | "source-proof" => Face.sourceProof
    | _ => Face.code

def monoForm (content tone : String) : Form :=
  .col ((content.splitOn "\n").map (fun line => t (if line.isEmpty then " " else line) (monoFace tone) true))


/-- Each line of the diagnostic keeps its own indentation, including
lines after a blank line. The first line shares the arrow's baseline. -/
def diagnostic (message : String) : Form :=
  .col ((message.split '\n').toList.map fun line => Form.wrapped line.copy .error) 2

/-- The value at a path drawn as a line: text in quotes, a number as its
digits; or, in its place, what's typed there that the document hasn't. -/
def line (path : Path) (v : Value) (typed : Option String) (control : Bool := false) : Form :=
  let numberFace := if control then Face.controlNumber else Face.number
  let textFace := if control then Face.controlText else Face.string
  let content (face : Face) (shown : String) : Form := .line path (typed.getD shown) face
  match v.text? with
  | some str =>
    let shown := typed.getD str
    let quote := t "\"" .delimiter
    -- A sibling would sit on the first baseline. Include the closing
    -- quote in the last displayed row. Carets still use the field's text.
    if shown.contains '\n' then .row [quote, .line path (shown ++ "\"") textFace]
    else .row [quote, .line path shown textFace, quote]
  | none =>
    match v.u64? with
    | some n => content numberFace (toString n)
    | none =>
      match v.f64? with
      | some x => .row [content numberFace (Display.number x), .space 2, .subscript "f64"]
      | none => content .ink ""

/-- Decimal points disambiguate integral Float values in an expression.
The extra `.0` is projection punctuation, not part of the editable line;
while typing it gives way to a small type tag. -/
def codeLine (path : Path) (v : Value) (typed : Option String) : Form :=
  match v.f64? with
  | some x =>
    let text := typed.getD (Display.number x)
    let number := Form.line path text .number
    if text.contains '.' then number
    else if typed.isNone && text.toList.all (fun c => c.isDigit || c == '-') then
      .row [number, t ".0" .number]
    else .row [number, .space 2, .subscript "f64"]
  | none => line path v typed

/-- Authored layouts win over registered native presentation requests,
even when their kind is a built-in. The owner is one of the slot's
proved definition lookup keys. -/
def registeredActive (look : CellId → Option Value) (preset : Preset) (k : CellId) : Bool :=
  preset.projected && !preset.hiddenKinds.contains k && (declaredProjection look k).isNone

def slotRole (look : CellId → Option Value) (preset : Preset) (role : ValueRole) : ValueRole :=
  if role.owner.any (fun k => registeredActive look preset k) then role else .ordinary

/-- A graph-authored replacement (or explicit inspection) can suppress
the registered request. No descendant list remains in the native layout
notation merely because it once appeared in a column. -/
theorem layoutChildren_suppressed (look : CellId → Option Value) (preset : Preset)
    (owner : CellId) (stacked : Bool) (h : registeredActive look preset owner = false) :
    slotRole look preset (.layoutChildren owner stacked) = .ordinary := by
  simp [slotRole, ValueRole.owner, h]

/-- A literal has one ordinary presentation. A registered parent's
expression/prose slot can locally request other punctuation. Custom
record fields or unrelated notebook data never inherit a pane's code
notation. The same request is used when editing the literal. -/
def literalForm (preset : Preset) (role : ValueRole) (path : Path) (v : Value)
    (typed : Option String) : Form :=
  if role.expressionIn preset then codeLine path v typed
  else if role.proseIn preset && v.text?.isSome then
    .line path (typed.getD (v.text?.getD "")) .ink
  else line path v typed (role matches .namedValue _)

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
def codeDefinition (v : Value) : Bool :=
  let k := v.kind?
  k == some Kinds.lambda || k == some Kinds.leanFunction ||
    k == some Kinds.valueWrapper || k == some LeanData.block

/-- A declaration displayed at a document/section entry is not an
anonymous parenthesized expression. Still expose the cell's own occurrence
for navigation. Expanded references in expression operands keep grouping. -/
def declarationSite (path : Path) : Bool :=
  !(path.contains .follow) &&
  (path.isEmpty || path.getLast?.any (fun step => match step with | .element _ => true | _ => false))

def codeReference (path : Path) (n : String) (c : CellId) : Form :=
  let supplied := Builtin.function? c
  let name := if supplied.any (fun f => f.name == n) then codeSpelling n else n
  let face := if supplied.any Builtin.Function.isType then .typeName else .reference
  let asSection := path.getLast? != some (.key Kinds.function) &&
    ["add", "subtract", "multiply", "divide", "remainder", "equals", "and", "or", "append"].contains n
  match Slim.Operator.ofCell c with
  | some info => if asSection then t ("(· " ++ info.glyph ++ " ·)") face else identifier name (t name face)
  | none => identifier name (t name face)

/-- Registered code declarations and imported source blocks are notebook
entries, not anonymous parenthesized expressions. Inspection still
exposes their underlying records. A reference opened inside an expression
keeps its frame. -/
def unframedDefinition (v : Value) : Bool :=
  w.preset.projected && v.kind?.any (fun k => !w.preset.hiddenKinds.contains k) &&
    codeDefinition v

def cell (path : Path) (opened : Bool) (c : CellId) (role : ValueRole := .ordinary) : Form :=
  if opened then
    if declarationSite path && (look c).any (unframedDefinition w) then .pad 2 (.slot 0)
    else .around .paren (.slot 0)
  else if (look c).isNone then .around .paren (hole w (path ++ [.follow]))
  else if w.preset == .raw then dim c.short
  else
    match name? look c with
    | some n => if (slotRole look w.preset role).expressionIn w.preset then codeReference path n c
      else t n (if slotRole look w.preset role == .sourceReference then .sourceMeta else .name)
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

def list (path : Path) (items : List (Position × Value)) (stacked : Bool := false) : Form :=
  if w.containerClosed then .row [.disclosure true, dim "[…]"]
  else if stacked then .around .bracket (elements w path items).stacked
  else container .bracket (elements w path items)

/-- A field: its label, and its value. In `Raw`, labels show short IDs instead of names. -/
def fieldWithTone (path : Path) (fields : List (CellId × Value)) (l : CellId)
    (tone : Face) : Field :=
  let fieldPath := path ++ [.key l]
  let name := w.selection.bind (·.labelAt fieldPath)
  let labelForm := if w.preset == .raw && name.isNone then dim l.short
    else t (name.getD (shown look l)) tone
  ⟨occ w fieldPath .label (.row [labelForm, dim ":"]) (some l), at_ w path fields l⟩

def field (path : Path) (fields : List (CellId × Value)) (l : CellId) : Field :=
  fieldWithTone look w path fields l .label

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
def layoutFields (node : Node) : List CellId := node.fieldKeys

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

/-- The projection field of a kind definition is itself graph source.
Give a present source its own indented block, instead of letting a
tall expression ride in a row of unrelated schema fields. -/
def definitionField (path : Path) (fields : List (CellId × Value)) (key : CellId) : Form :=
  let tone := if key == Kinds.projection || key == Kinds.fields then Face.ink else Face.label
  let f := fieldWithTone look w path fields key tone
  if key == Kinds.projection && (slotOf fields key).isSome then
    .col [f.label, .indent f.value] 5
  else f.stacked

/-- The registered kind-definition presentation: one actual definition
head, with all its ordinary fields below. Extra fields and a pending
field remain editable; there is no duplicate projection heading. -/
def kindDefinition (path : Path) (fields : List (CellId × Value))
    (heading : Option Form := none) : Form :=
  let declared := (fieldsOf look Kinds.def_).filter (· != Kinds.name)
  let hasName := (fieldsOf look Kinds.def_).contains Kinds.name || (slotOf fields Kinds.name).isSome
  let rest := (ordered look fields).filter fun (key, _) =>
    key != Kinds.isa && key != Kinds.name && !declared.contains key
  let pending := if selectedAmong w path declared then [] else pendingField look w path fields
  let parts := declared.map (definitionField look w path fields) ++
    rest.map (fun (key, _) => definitionField look w path fields key) ++
    (pending ++ newLabel w path).map Field.stacked
  let name := if hasName then [t " ", nameAt w path fields "name"] else []
  -- The name is the actual editable spelling line, not a duplicate title.
  -- Quiet the kind token and make the existing name the visual anchor;
  -- its font/advance/caret geometry remains the ordinary editable metric.
  let head := .row ([heading.getD (t (shown look Kinds.def_) .sourceMeta)] ++ name)
  if parts.isEmpty then head else .col [head, .rule, .indent (.col parts 6)] 6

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
  if w.containerClosed then header else .col [header, .rule, .indent (at_ w path fields Kinds.sectionBody)] 4

/-- A literal shape is available immediately. A request uses only its
own answer in the layouts already narrowed to this kind. -/
def layerResult (answers : List ProjectionAnswer) : DrawingLayer → Option LayerResult
  | .graphic g => some (.ready [g])
  | .request job => answers.findSome? fun
    | .layer _ key result => if key == job then some result else none
    | _ => none

/-- Draw successful layers in document order. A pending or failed layer
leaves the others visible, with one notice inside the canvas. -/
def drawingLayers (answers : List ProjectionAnswer) (width height : Nat)
    (layers : List DrawingLayer) : List Graphic :=
  let results := layers.map (layerResult answers)
  let graphics := results.flatMap fun
    | some (.ready gs) => gs
    | some (.progress _ _ _ gs) => gs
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

/-- Bind a drawing's explicit choice to the occurrence of this record.
No computed value is itself a write target. Empty, missing, or out-of-range
choices draw without a control, as do non-field paths. -/
def bindChoice (path : Path) (fields : List (CellId × Value)) (g : Graphic) : Graphic :=
  match g.linkOf with
  | some (.fieldChoice (key :: rest) values) =>
    let current := rest.foldl (fun v k => v.bind (·.field? k)) (valueOf fields key)
    match current with
    | some expected =>
      if (Choice.next values expected).isSome
        then g.withLink (.choice (path ++ (key :: rest).map Step.key) expected values)
        else g.setLink none
    | none => g.setLink none
  | some (.fieldChoice [] _) => g.setLink none
  | _ => g

/-- Bind only the structural append vocabulary; keep the existing choice
logic and its proof dependencies independent. -/
def bindAppend (path : Path) (fields : List (CellId × Value)) (g : Graphic) : Graphic :=
  match g.linkOf with
  | some (.fieldAppend (key :: rest) item) =>
    let current := rest.foldl (fun v k => v.bind (·.field? k)) (valueOf fields key)
    match current with
    | some expected =>
      match ListAction.append? expected item with
      | some next => g.withLink (.choice (path ++ (key :: rest).map Step.key) expected [expected,next])
      | none => g.setLink none
    | none => g.setLink none
  | some (.fieldAppend [] _) => g.setLink none
  | _ => g

/-- Route the unbound description to its appropriate pure binder. -/
def bindControl (path : Path) (fields : List (CellId × Value)) (g : Graphic) : Graphic :=
  match g.linkOf with
  | some (.fieldAppend ..) => bindAppend path fields g
  | _ => bindChoice path fields g

/-- A computed layout already carries the exact record it was computed
for, narrowed to this node by Derived.layoutsFor. The ordinary form's
fields are shallow child slots, not document values. Only a computed
record projection supplies data with which to bind an action. -/
def choiceFields (answers : List ProjectionAnswer) : List (CellId × Value) :=
  (answers.findSome? fun
    | .computed _ (.record fields) _ | .portable _ _ (.record fields) _ _ _ => some fields.toList
    | _ => none).getD []

/-- A record, drawn by a layout: its parts are the record's own, at their
fields, so they're edited where they're drawn. -/
def layout (path : Path) (fields : List (CellId × Value)) : Node → Form
  | .panes left right => .panes (layout path fields left) (layout path fields right)
  | .row children => .row (children.map (layout path fields))
  | .column children => .col (children.map (layout path fields)) 3
  | .indent child => .indent (layout path fields child)
  | .either children =>
    let keys := children.flatMap layoutFields
    alternatives (children.map fun child =>
      completeBranch look w path fields keys (layoutFields child) (layout path fields child))
  | .words content => .caption content .ink
  | .heading content primary => .caption content (if primary then .title else .sectionHeading)
  | .faint content => .caption content .dim
  | .mono content tone => monoForm content tone
  | .linkedMono content tone address =>
    let linked : Option TextLink := do
      let record ← w.layouts.findSome? fun
        | .computed _ (.record fields) _ | .portable _ _ (.record fields) _ _ _ => some (.record fields)
        | _ => none
      guard (!address.steps.isEmpty && record.at? address.steps == some (Value.text content) &&
        !content.isEmpty && !(content.contains '\n') && !(content.toList.any Char.isWhitespace))
      return ⟨path,address,content,record⟩
    match linked with
    | some link => .linkedText link (monoFace tone)
    | none => monoForm content tone
  | .disclose title body =>
    if body.fieldKeys.isEmpty then
      let head := Form.row [.disclosure w.containerClosed, .caption title .dim]
      if w.containerClosed then head else .col [head, .indent (layout path fields body)]
    else
      -- A derived-content fold must never remove a real editable slot.
      .col [.caption title .dim, layout path fields body]
  | .center child => .center (layout path fields child)
  | .rule => .rule
  | .pad amount child => .pad amount (layout path fields child)
  | .border child => .border (layout path fields child)
  | .drawing width height layers => .drawing width height
      ((drawingLayers w.layouts width height layers).map (bindControl path (choiceFields w.layouts)))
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
  let source := Form.row [kw "#eval ", expression]
  (.alt (.row [source, dim " ↦ ", marked])
    (.col [source, .indent (.row [dim "↦ ", marked])] 4),
    Kinds.expression :: result.2)

/-- An evaluation: its expression, then what it gives. -/
def evaluation (path : Path) (fields : List (CellId × Value)) (outcome : Option Outcome) : Form :=
  (evaluationWithFields look w path fields outcome).1

/-- A lambda's registered projection reads as Lean, with binders and a
separate header fallback. Its own kind requests this form wherever it is
edited, without an editor-wide code mode. -/
def lambda (path : Path) (fields : List (CellId × Value)) : Form :=
  let returns :=
    if (slotOf fields Kinds.returns).isSome || pendingAt w (path ++ [.key Kinds.returns]) then
      [dim " : ", at_ w path fields Kinds.returns]
    else []
  let body := at_ w path fields Kinds.body
  let params := at_ w path fields Kinds.params
  let named := (slotOf fields Kinds.name).isSome
  let name :=
    if named then .row [kw "def ", nameAt w path fields "name"]
    else
      let atName := path ++ [.key Kinds.name]
      if (editingAt w atName .edge).isSome || (editingAt w atName .pending).isSome then
        nameAt w path fields "fun"
      else occ w atName .hole (kw "fun")
  let arrow := op (if named then " :=" else " =>")
  let rest := .row ([params] ++ returns ++ [arrow])
  let flat := .row [name, t " ", rest]
  -- The binder list may itself flow to several lines. Keep the return
  -- annotation and assignment after *all* binders, not their first baseline.
  let last := .row (returns ++ [arrow])
  let header := .alt flat (.col [name, .indent params, .indent last] 3)
  .alt (.row [flat, t " ", body]) (.col [header, .indent body] 4)

/-- A local binding uses Lean's `:=` and aligns successive bindings;
the initializer can wrap separately from the scope following it. -/
def let_ (path : Path) (fields : List (CellId × Value)) : Form :=
  let binding := at_ w path fields Kinds.binding
  let initializer := at_ w path fields Kinds.value
  let body := at_ w path fields Kinds.body
  let intro_ := .row [kw "let ", binding, op " :="]
  let flat := .row [intro_, t " ", initializer]
  let head := .alt flat (.col [intro_, .indent initializer] 2)
  .alt (.row [flat, op "; ", body]) (.col [head, body] 3)

/-- The fallback projection for incomplete or unrecognized calls:
all expected fields retain their named holes. -/
def classicCall (path : Path) (fields : List (CellId × Value)) (params : List CellId)
    (symbol : Option String) : Form :=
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
    let extra := (ordered look fields).filter fun (l, _) =>
      l != Kinds.isa && l != Kinds.function && !params.contains l
    let pending := if selectedAmong w path (Kinds.function :: params) then [] else pendingField look w path fields
    let parts := params.map (field look w path fields) ++ (extra.map fun (l, _) => field look w path fields l) ++
      pending ++ newLabel w path
    .row [head, t " ", braced parts]

/-- Parentheses belong to the operand, not to the stored call. Use the
syntax of the argument only: all its original slots and occurrences are
still drawn by the kid's own projection. -/
def operand (path : Path) (fields syntaxFields : List (CellId × Value)) (param : CellId)
    (group : Slim.TermClass → Bool) : Form :=
  let arg := at_ w path fields param
  if (valueOf syntaxFields param).any (fun v => group (Slim.termClass v)) then codeGroup arg else arg

/-- An application in mathematical reading order. The flat version
follows conventional Lean application; its arguments can also wrap in
an indented continuation, with exactly the same stops. -/
def codeApply (head : Form) (args : List Form) : Form :=
  if args.isEmpty then .pad 1 (.row [head, .point])
  else
    .alt (.row (head :: args.flatMap fun a => [t " ", a]))
      (.col [head, .indent (.flow 6 4 args)] 3)

/-- A domain call with many parameters is easier to audit when the roles
are explicit. The labels name the actual parameter cells; selecting the
name still opens the ordinary field-label editor. -/
def namedArg (path : Path) (fields : List (CellId × Value)) (param : CellId) : Form :=
  let atLabel := path ++ [.key param]
  let name := w.selection.bind (·.labelAt atLabel)
  let spelling := name.getD (shown look param)
  let label := occ w atLabel .label (identifier spelling (t spelling .label)) (some param)
  codeGroup (hug (.row [label, dim " :="]) (at_ w path fields param))

/-- Small mathematical applications read as ordinary application; large
APIs expose their own parameter names so an auditor does not have to
memorize a sequence of otherwise identical numbers. -/
def application (path : Path) (fields syntaxFields : List (CellId × Value)) (head : Form)
    (params : List CellId) : Form :=
  if params.length ≥ 4 then codeApply head (params.map (namedArg look w path fields))
  else codeApply head (params.map fun a => operand w path fields syntaxFields a Slim.applicationParens)

/-- The ordinary document-layout constructors have readable structural
source. Match exact function and parameter identities: a shadowed,
unknown or incomplete call remains in the generic call presentation. -/
def layoutSourceFunctions : List CellId :=
  [Builtin.Layout.column, Builtin.Layout.row, Builtin.Layout.either,
    Builtin.Layout.part, Builtin.Layout.faint, Builtin.Layout.words, Builtin.Layout.heading,
    Builtin.Layout.indent, Builtin.Layout.center, Builtin.Layout.rule, Builtin.Layout.border,
    Builtin.Layout.pad, Builtin.Layout.panes, Builtin.Layout.disclose]

def layoutSourceName? (fn : CellId) (params : List CellId) : Option String := do
  guard (layoutSourceFunctions.contains fn)
  let builtin ← Builtin.function? fn
  guard (builtin.params.map Prod.fst == params)
  return builtin.name

/-- The native structural notation never appears merely because another
function shares its spelling. -/
theorem layoutSource_unknown (fn : CellId) (params : List CellId)
    (h : fn ∉ layoutSourceFunctions) : layoutSourceName? fn params = none := by
  simp [layoutSourceName?, h, guard]

theorem layoutSource_wrongParams (fn : CellId) (params : List CellId) (builtin : Builtin.Function)
    (h : Builtin.function? fn = some builtin) (wrong : builtin.params.map Prod.fst ≠ params) :
    layoutSourceName? fn params = none := by
  simp [layoutSourceName?, h, wrong, guard]

/-- A complete call. Only the function's identity determines notation,
and the ordered field list determines argument identity. -/
def codeCall (path : Path) (fields syntaxFields : List (CellId × Value)) (fn : CellId)
    (params : List CellId) : Form :=
  let head := at_ w path fields Kinds.function
  let fnPath := path ++ [.key Kinds.function]
  let token (text : String) (face : Face) :=
    if (editingAt w fnPath .edge).isSome then head
    else occ w fnPath .value (t text face) (some fn)
  let name := (Builtin.function? fn).map (·.name)
  let ordinary (_ : Unit) : Form :=
    match Slim.Operator.ofCell fn, params with
    | some info, [a, b] =>
      let lhs := operand w path fields syntaxFields a (Slim.infixParens info .left)
      let rhs := operand w path fields syntaxFields b (Slim.infixParens info .right)
      let inf := token info.glyph .operator
      .alt (.row [lhs, t " ", inf, t " ", rhs])
        (.col [lhs, .row [inf, t " ", rhs]] 3)
    | _, _ =>
      if name == some "if" then
        match params with
        | [condition, yes, no] =>
          let c := operand w path fields syntaxFields condition (fun child => child == .block)
          let left := token "if" .keyword
          let y := at_ w path fields yes
          let n := at_ w path fields no
          let condition := .alt (.row [left, t " ", c, kw " then"])
            (.col [.row [left, t " ", c], kw "then"] 2)
          .alt (.row [left, t " ", c, kw " then ", y, kw " else ", n])
            (.col [condition, .indent y, kw "else", .indent n] 3)
        | _ => codeApply head (params.map (at_ w path fields))
      else if name == some "not" || name == some "neg" then
        match params with
        | [a] =>
          let glyph := if name == some "not" then "!" else "−"
          .row [token glyph .operator, operand w path fields syntaxFields a (Slim.prefixParens (if name == some "not" then 40 else 75))]
        | _ => codeApply head (params.map (at_ w path fields))
      else if name == some "apply" || name == some "apply two" then
        match params with
        | function :: args =>
          -- First-class application need not print a synthetic function named
          -- "apply". The gap between the applied function and its arguments
          -- retains that builtin occurrence, and can show its editing line.
          let applied := operand w path fields syntaxFields function Slim.applicationParens
          let head := Form.row [applied, token " " .operator]
          codeApply head (args.map fun a => operand w path fields syntaxFields a Slim.applicationParens)
        | _ => application look w path fields syntaxFields head params
      else if (Builtin.function? fn).any (fun f =>
          ["map", "filter", "fold"].contains f.name &&
            (params.getLast?.bind (valueOf syntaxFields)).any (·.kind? == some Kinds.call)) then
        -- In a data-last chain, the input is read before its transformation.
        -- Reuse the original data slot and function slot, never their text.
        match params.getLast? with
        | some input =>
          let source := operand w path fields syntaxFields input (Slim.infixParens Slim.pipeline .left)
          let stage := codeApply head (params.dropLast.map fun a => operand w path fields syntaxFields a Slim.applicationParens)
          .alt (.row [source, op " |> ", stage]) (.col [source, .row [op "|> ", stage]] 3)
        | none => application look w path fields syntaxFields head params
      else
        application look w path fields syntaxFields head params
  let body : Form :=
    if let some layoutName := layoutSourceName? fn params then
      -- Structural containers anchor the reading order; leaf styling
      -- operators are secondary to their literal or reference payload.
      let tone := if fn == Builtin.Layout.column || fn == Builtin.Layout.either then Face.sourceHeadingKeyword
        else if fn == Builtin.Layout.faint || fn == Builtin.Layout.words || fn == Builtin.Layout.heading then Face.dim
        else Face.keyword
      let constructor := token layoutName tone
      match params with
      | [children] =>
        if fn == Builtin.Layout.column || fn == Builtin.Layout.either then
          .col [constructor, .indent (at_ w path fields children)] 4
        else if fn == Builtin.Layout.part && (valueOf fields children matches some (.cell _)) then
          -- The quiet outline encloses the real argument slot. It is not
          -- a copied label, and the original cell reference remains the target.
          .row [constructor, .space 4, .border (at_ w path fields children)]
        else application look w path fields syntaxFields constructor params
      | _ => application look w path fields syntaxFields constructor params
    else ordinary ()
  withFields look w path fields (Kinds.function :: params) body

/-- A complete call has the registered expression notation; if its
parameter identities are not known, retain its labelled editable fields. -/
def call (path : Path) (fields syntaxFields : List (CellId × Value)) : Form :=
  let fn := valueOf fields Kinds.function
  let params : List CellId := match fn with
    | some (.cell c) => cellsOf ((look c).bind (·.field? Kinds.params))
    | _ => []
  let symbol := match fn with
    | some (.cell c) => (Builtin.function? c).bind (·.symbol)
    | _ => none
  match fn with
  | some (.cell c) =>
    let known := ((look c).bind (·.field? Kinds.params)).isSome
    let complete := params.all fun l => (slotOf fields l).isSome
    let labelSelected := params.any fun l => w.selection.any fun sel =>
      sel.path == path ++ [.key l] && sel.stage == .label
    if known && complete && (!labelSelected || params.length ≥ 4) then codeCall look w path fields syntaxFields c params
    else classicCall look w path fields params symbol
  | _ => classicCall look w path fields params symbol

/-- The registered native fallback. It is invoked only if no graph
projection was declared for the kind, or inspection has hidden that
projection. The bounded call shape is needed only by the expression
renderer; the complete record remains available to computed layouts. -/
def registeredRecord (l : Label) (held : Record) (heading : Option Form) : Form :=
  let v := l.value
  let fields := held.toList
  if (v.text?.isSome || v.u64?.isSome || v.f64?.isSome) && fields.length == 2 then
    literalForm w.preset (slotRole look w.preset l.hint.role) l.path v none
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
      else if k == Kinds.call then
        let args := match l.deep.map (Derived.callShape 3) with
          | some (.record deep) => deep.toList | _ => fields
        call look w l.path fields args
      else if k == Kinds.valueWrapper then
        project [Kinds.name, Kinds.value]
          (.row [nameAt w l.path fields "name", t " = ", at_ w l.path fields Kinds.value])
      else if k == Kinds.def_ && (slotOf fields Kinds.projection).isSome then
        kindDefinition look w l.path fields heading
      else kinded look w l.path k fields heading
    | none => record look w l.path fields

/-- The editor's projection dispatch: authored projection before a
registered semantic kind, then generic kinded record / raw primitives.
Plain and Raw are explicit inspection levels, never notation modes.
An authored projection not ready or failing does not silently choose a
different native shape: its actual fields remain editable. -/
def drawn (l : Label) (heading : Option Form := none) : Form :=
  match l.value with
  | .cell c => cell look w l.path l.opened c l.hint.role
  | .blob b => .line l.path (GidText.hex b) .number
  | .list items => list w l.path items.toList
      ((l.hint.role matches .layoutChildren _ true) &&
        (slotRole look w.preset l.hint.role matches .layoutChildren _ true))
  | .record held =>
    let fields := held.toList
    if w.preset == .raw then record look w l.path fields
    else match l.value.kind? with
      | some k =>
        if w.preset.projected && !w.preset.hiddenKinds.contains k then
          match projection look w.layouts k with
          | some node =>
            withFields look w l.path fields (layoutFields node) (layout look w l.path fields node)
          | none =>
            if (declaredProjection look k).isSome then
              let base := kinded look w l.path k fields heading
              match w.projectionError with
              | some err => hug base (.row [t "! " .error, diagnostic err])
              | none => base
            else registeredRecord look w l held heading
        else registeredRecord look w l held heading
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
    else
      let shown := literalForm w.preset (slotRole look w.preset l.hint.role) l.path l.value (some typed)
      occ w l.path .value shown cell
  | none => occ w l.path .value (drawn look w l) cell

/-- A node's own form, as its place asks. -/
def shape (l : Label) : Form :=
  match l.hint with
  | .value .. => value look w l
  | .name missing owner =>
    if w.preset == .raw then value look w l
    else
      -- A record's name, typed in place; without one, `missing` in its place.
      let codeName := owner.any fun k => k != LeanData.block && k != Kinds.def_ && registeredActive look w.preset k
      let kindName := owner.any fun k => k == Kinds.def_ && registeredActive look w.preset k
      let bare (text : String) : Form :=
        if codeName then identifier text (.line l.path text .binding)
        else .line l.path text (if missing == "section" || kindName then .ink else .name)
      match editingAt w l.path .edge, editingAt w l.path .pending with
      | some (typed, _), _ => occ w l.path .value (bare typed)
      | _, some (typed, _) => occ w l.path .hole (bare typed)
      | none, none =>
        match l.value.text? with
        -- A name with nothing in it: its text, where the caret is, is before
        -- what stands for it.
        | some n =>
          let sourceLabel := missing == "Outline label"
          let syntaxLabel := missing == "section"
          let sourcePresentation := owner.any fun k =>
            k == LeanData.block && declaredProjection look k == some (.cell LeanData.sourceProjection)
          let compact := (sourceLabel || syntaxLabel) && sourcePresentation && w.preset.projected &&
            !w.preset.hiddenKinds.contains LeanData.block &&
            !(syntaxLabel && w.preset.hiddenKinds.contains Kinds.section_) &&
            !(w.selection.any fun s => s.path == l.path)
          -- A concise marked affordance is still the actual stored name's
          -- occurrence. On selecting it the ordinary text line is shown,
          -- with its normal editor and caret. Raw/Plain show full names.
          let shown := if compact then
            t (if sourceLabel then "Outline" else "Syntax") .sourceMeta
            else if n.isEmpty then .row [bare "", dim missing] else bare n
          occ w l.path .value shown
        | none => value look w l
  | .param owner =>
    if !registeredActive look w.preset owner then value look w l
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
    if !registeredActive look w.preset Kinds.notebook then value look w l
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
    if !registeredActive look w.preset Kinds.section_ then value look w l
    else
      -- A section's body, one under another.
      match l.value with
      | .list items => .col (elements w l.path items.toList).beside 1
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
  | .params =>
    if !registeredActive look w.preset Kinds.lambda || (editingAt w l.path .edge).isSome then value look w l
    else match l.value with
      | .list items =>
        -- A list of binders is not a data-list literal. No brackets;
        -- every binder/insert occurrence still comes from Elements.
        occ w l.path .value (.pad 2 (.row [.point, .flow 6 3 (elements w l.path items.toList).beside]))
      | _ => value look w l
  | .paramType owner =>
    if !registeredActive look w.preset owner then value look w l
    else
      match l.value with
      | .record record =>
        let fields := record.toList
        let name := nameAt w l.path fields "name"
        if (slotOf fields Kinds.type_).isSome || pendingAt w (l.path ++ [.key Kinds.type_]) then
          let binder := .row [name, dim " : ", at_ w l.path fields Kinds.type_]
          if owner == Kinds.let_ then binder else codeGroup binder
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
