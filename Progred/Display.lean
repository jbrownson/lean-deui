import Progred.Scrub
import Std.Data.TreeSet
import Progred.Writes
import Progred.Builtin
import Progred.GidText
import Progred.Occ
import Deui.Field
import Deui.Change

/-!
What's drawn of a document, before how: the selection and what's being
typed at it (`Selection`, `Editing`), what Lean gave an evaluation
(`Outcome`), a projection's layout (`Node`), how a value's place asks it
to be drawn (`Hint`), and the document's parts, an entry of the root
notebook each (`entries`). Every drawn thing is an occurrence
(`Progred/Occ.lean`), so a selection, an arrow key or a click finds its
place.

The forms these are drawn by are `Progred/Boxed.lean`'s, made value by
value (`Progred/Derived/Own.lean`): a literal, the form of its kind
(notebook, section, evaluation, lambda, call, value wrapper), the generic
`kind name {fields}`, else raw: `(cell)`, `[list]`, `{record}`, `0xblob`.
-/

namespace Progred

/-- What a selection is of: a value, a value being written where there is
none, or a new field's label, at the record that will hold it. -/
inductive Stage where
  | edge | pending | label
  deriving DecidableEq, Inhabited, Repr

/-- What's being typed at the selection. The text of a line the document
has isn't kept here: there's the one text, the document's, and the caret
is somewhere in it. Only what's typed that the document hasn't is kept as
text: a query, or a line that can't be written as typed. -/
inductive Editing where
  /-- A query a picker answers, and which row was explicitly chosen, if any. -/
  | query (typed : Deui.Field) (choice : Option Nat := none)
  /-- The caret in a line of the document's (text, a number, a name):
  where it is, and where what's selected of the text is anchored. `rested`
  is whether nothing's been done in the line since the selection came to
  it: it has the caret a selected line has, and Return adds beside it.
  Once something's typed, or the caret's put somewhere, Return ends that
  first. -/
  | line (caret : Nat) (anchor : Nat := caret) (rested : Bool := false)
  /-- A line typed that the document doesn't have as typed: a number that
  doesn't read as one yet. It's drawn in the document's place. -/
  | draft (typed : Deui.Field)
  deriving DecidableEq, Inhabited

namespace Editing

def picker : Editing → Bool
  | .query .. => true
  | _ => false

def chosen : Editing → Option Nat
  | .query _ choice => choice
  | _ => none

def choice (e : Editing) : Nat := e.chosen.getD 0

def rested : Editing → Bool
  | .line _ _ rested => rested
  | _ => false

/-- Whether it's the caret in a line the document has. -/
def inLine : Editing → Bool
  | .line .. => true
  | _ => false

/-- The text typed that the document hasn't, and whether it's a query. A
caret in a line of the document's has none. -/
def typed? : Editing → Option (String × Bool)
  | .query typed _ => some (typed.text, true)
  | .draft typed => some (typed.text, false)
  | .line .. => none

/-- With the caret, and where what's selected is anchored, put somewhere:
the text is as it was. -/
def moved : Editing → (caret anchor : Nat) → Editing
  | .query typed choice, caret, anchor => .query { typed with caret, anchor } choice
  | .draft typed, caret, anchor => .draft { typed with caret, anchor }
  | .line .., caret, anchor => .line caret anchor

/-- A query with another of its offers chosen. -/
def choosing : Editing → Nat → Editing
  | .query typed _, choice => .query typed (some choice)
  | e, _ => e

/-- With none of what's typed: that something is being typed, and what
kind of thing. -/
def blank : Editing → Editing
  | .query .. => .query (.of "")
  | .line .. => .line 0
  | .draft _ => .draft (.of "")

end Editing

structure Selection where
  path : Path
  stage : Stage := .edge
  editing : Option Editing := none
  /-- For an entry being added to the root notebook: the path of the entry
  it's before, or of the entries for one at their end. Its part draws it. -/
  anchor : Option Path := none
  /-- A new field name waiting for its first value. Its fresh key is
  the last step of the path. Leaving the hole discards the name. -/
  newLabel : Option String := none
  /-- Escape from a list insertion returns to the side it came from. -/
  insertedBefore : Bool := false
  deriving DecidableEq, Inhabited

def Selection.labelAt (s : Selection) (path : Path) : Option String :=
  s.newLabel.filter fun _ => s.stage == .pending && s.path == path

/-- What an evaluation gave: a value and its type as text, a live layout
value (such as a 2D drawing), or what went wrong and the value it's about. -/
inductive Outcome where
  | value (shown type : String)
  | layout (node : Value) (type : String)
  | failed (message : String) (at_ : Option Path := none)
  deriving Inhabited, DecidableEq

section
local instance : Repr CellId := ⟨fun c _ => repr c.hex⟩

/-- A pane can show projections, show selected kinds as records, show
all kinds as records with literals still readable, or show raw GID. -/
inductive Preset where
  | all
  | exceptKinds (kinds : List CellId)
  | plain
  | raw
  deriving DecidableEq, Inhabited, Repr
end

def Preset.projected : Preset → Bool
  | .all | .exceptKinds _ => true
  | .plain | .raw => false

def Preset.hiddenKinds : Preset → List CellId
  | .exceptKinds kinds => kinds
  | _ => []

def Preset.exceptFor : List CellId → Preset
  | [] => .all
  | kinds => .exceptKinds kinds

def Preset.toggle (p : Preset) (k : CellId) : Preset :=
  let kinds := p.hiddenKinds
  if kinds.contains k then exceptFor (kinds.filter (· != k))
  else .exceptKinds (k :: kinds)

/-- The graph-defined projection source takes precedence over the
registered native fallback. Merely declaring it is significant: while
the result is pending or invalid, the editable record is the fallback. -/
def declaredProjection (look : CellId → Option Value) (k : CellId) : Option Value :=
  (look k).bind fun d =>
    if d.kind? == some Kinds.def_ then d.field? Kinds.projection else none

/-- A closed Lean expression giving a drawing layer. Scheduling belongs to
the projection, not to the type of the Lean expression. -/
structure LayerRequest where
  expression : Value
  deferred : Bool
  deriving DecidableEq, Inhabited

inductive DrawingLayer where
  | graphic (shape : Graphic)
  | request (job : LayerRequest)
  deriving Inhabited

inductive LayerResult where
  | ready (shapes : List Graphic)
  /-- Ephemeral labelled picture; never a final syntax answer. -/
  | progress (generation samples total : Nat) (shapes : List Graphic)
  | failed (message : String)
  deriving DecidableEq, Inhabited

/-- A function draws a particular record. A closed layer expression is
shared by every occurrence of the kind containing that drawing. -/
inductive ProjectionAnswer where
  | computed (source record layout : Value)
  | layer (kind : CellId) (job : LayerRequest) (result : LayerResult)
  | portable (kind : CellId) (source record layout : Value) (documentRevision reviewRevision : Nat)
  | portableFailure (kind : CellId) (message : String) (documentRevision reviewRevision : Nat)
  deriving DecidableEq, Inhabited

/-- Portable answers are never valid for an earlier authored revision. -/
def ProjectionAnswer.currentAt (document review : Nat) : ProjectionAnswer → Bool
  | .portable _ _ _ _ d r | .portableFailure _ _ d r => d == document && r == review
  | _ => true

def ProjectionAnswer.isPortable : ProjectionAnswer → Bool
  | .portable .. | .portableFailure .. => true
  | _ => false

/-- What the projection is of, besides the document. -/
structure Shown where
  doc : Document
  library : Library
  selection : Option Selection := none
  /-- Folds the user set, by path: true is closed. -/
  folds : List (Path × Bool) := []
  /-- Evaluations' outcomes, by expression. -/
  results : List (Value × Outcome) := []
  /-- Computed projections and drawing layers. -/
  layouts : List ProjectionAnswer := []
  /-- Which level of projection is active. -/
  preset : Preset := .all
  /-- Projection errors, by kind cell. -/
  projectionErrors : List (CellId × String) := []

/-- A layout: what a projection draws a record with. It's read from a
value, a call of a layout function, whether a document holds it or a
function gave it. -/
inductive Node where
  | row (children : List Node)
  | column (children : List Node)
  /-- Two views side by side with the shorter kept in view, stacked on narrow pages. -/
  | panes (left right : Node)
  | indent (child : Node)
  /-- The first of its children that fits. -/
  | either (children : List Node)
  | words (content : String)
  /-- Semantic hierarchy, with level one as the document title. -/
  | heading (content : String) (primary : Bool)
  | faint (content : String)
  | mono (content : String) (tone : String)
  | linkedMono (content tone : String) (address : TextAddress)
  /-- Owner-scoped disclosure of derived content. A body naming actual
  editable parts cannot disappear. -/
  | disclose (title : String) (body : Node)
  /-- Centered horizontally in the width its column or container gives it. -/
  | center (child : Node)
  /-- A horizontal rule across whatever width its column gives it. -/
  | rule
  /-- Room all round, in units. -/
  | pad (amount : Nat) (child : Node)
  /-- A rounded border round its child. -/
  | border (child : Node)
  /-- A 2D vector drawing canvas of `width × height` logical units. -/
  | drawing (width height : Nat) (layers : List DrawingLayer)
  /-- The record's part at a field, drawn in place, where it's edited. -/
  | part (field : CellId)
  deriving Inhabited

/-- Read a float or u64 value as fixed-point 1/16th logical units (`16 = 1.0`). -/
private def readCoord (v : Value) : Option Int :=
  match v.f64? with
  | some x => some (Float.round (x * 16.0)).toInt64.toInt
  | none => (v.u64?).map fun n => (n : Int) * 16

private def readCoordNat (v : Value) : Option Nat :=
  match v.f64? with
  | some x => some (if x <= 0.0 then 0 else (Float.round (x * 16.0)).toUInt64.toNat)
  | none => (v.u64?).map fun n => n * 16

private def readUInt32 (v : Value) : Option UInt32 :=
  match v.u64? with
  | some n => some n.toUInt32
  | none => (v.f64?).map fun x => (if x <= 0.0 then 0 else x.toUInt64.toNat).toUInt32

private def readPoint (v : Value) : Option (Int × Int) := do
  guard (v.kind? == some Kinds.call)
  guard (v.field? Kinds.function == some (.cell Builtin.Layout.point))
  let x ← (v.field? Builtin.Layout.pointX).bind readCoord
  let y ← (v.field? Builtin.Layout.pointY).bind readCoord
  return (x, y)

/-- Read a single 2D graphic primitive from a layout call value. -/
partial def Graphic.read (v : Value) : Option Graphic := do
  guard (v.kind? == some Kinds.call)
  let fn ← match v.field? Kinds.function with
    | some (.cell c) => some c
    | _ => none
  if fn == Builtin.Layout.linked then
    let target ← match v.field? Builtin.Layout.linkedTarget with
      | some (.cell c) => some (LinkTarget.cell c)
      | _ => none
    let inner ← (v.field? Builtin.Layout.linkedShape).bind Graphic.read
    return inner.withLink target
  else if fn == Builtin.Layout.choice then
    let inner ← (v.field? Builtin.Layout.choiceShape).bind Graphic.read
    let keys ← match v.field? Builtin.Layout.choiceFields with
      | some (.list fields) => fields.toList.mapM fun (_, key) =>
          match key with | .cell c => some c | _ => none
      | _ => none
    let opts ← match v.field? Builtin.Layout.choiceValues with
      | some (.list xs) => some (xs.toList.map (·.2))
      | _ => none
    return inner.withLink (.fieldChoice keys opts)
  else if fn == Builtin.Layout.appendItem then
    let inner ← (v.field? Builtin.Layout.appendItemShape).bind Graphic.read
    let keys ← match v.field? Builtin.Layout.appendItemFields with
      | some (.list fields) => fields.toList.mapM fun (_, key) =>
          match key with | .cell c => some c | _ => none
      | _ => none
    let item ← v.field? Builtin.Layout.appendItemValue
    return inner.withLink (.fieldAppend keys item)
  else if fn == Builtin.Layout.line then
    let x1 ← (v.field? Builtin.Layout.lineX1).bind readCoord
    let y1 ← (v.field? Builtin.Layout.lineY1).bind readCoord
    let x2 ← (v.field? Builtin.Layout.lineX2).bind readCoord
    let y2 ← (v.field? Builtin.Layout.lineY2).bind readCoord
    let thick ← (v.field? Builtin.Layout.lineThick).bind readCoordNat
    let color ← (v.field? Builtin.Layout.lineColor).bind readUInt32
    return .line x1 y1 x2 y2 thick color
  else if fn == Builtin.Layout.circle then
    let cx ← (v.field? Builtin.Layout.circleX).bind readCoord
    let cy ← (v.field? Builtin.Layout.circleY).bind readCoord
    let r ← (v.field? Builtin.Layout.circleRadius).bind readCoordNat
    let color ← (v.field? Builtin.Layout.circleColor).bind readUInt32
    return .circle cx cy r color
  else if fn == Builtin.Layout.rect then
    let x ← (v.field? Builtin.Layout.rectX).bind readCoord
    let y ← (v.field? Builtin.Layout.rectY).bind readCoord
    let w ← (v.field? Builtin.Layout.rectW).bind readCoordNat
    let h ← (v.field? Builtin.Layout.rectH).bind readCoordNat
    let color ← (v.field? Builtin.Layout.rectColor).bind readUInt32
    return .rect x y w h 0 color
  else if fn == Builtin.Layout.polygon then
    let pts ← match v.field? Builtin.Layout.polygonPoints with
      | some (.list items) => items.toList.mapM fun (_, w) => readPoint w
      | _ => none
    let color ← (v.field? Builtin.Layout.polygonColor).bind readUInt32
    return .polygon pts color
  else if fn == Builtin.Layout.polyline then
    let pts ← match v.field? Builtin.Layout.polylinePoints with
      | some (.list items) => items.toList.mapM fun (_, w) => readPoint w
      | _ => none
    let thick ← (v.field? Builtin.Layout.polylineThick).bind readCoordNat
    let color ← (v.field? Builtin.Layout.polylineColor).bind readUInt32
    return .polyline pts thick color
  else if fn == Builtin.Layout.raster then
    let x ← (v.field? Builtin.Layout.rasterX).bind readCoord
    let y ← (v.field? Builtin.Layout.rasterY).bind readCoord
    let w ← (v.field? Builtin.Layout.rasterW).bind readCoordNat
    let h ← (v.field? Builtin.Layout.rasterH).bind readCoordNat
    let columns ← (v.field? Builtin.Layout.rasterColumns).bind Value.u64?
    let rows ← (v.field? Builtin.Layout.rasterRows).bind Value.u64?
    let bytes ← match v.field? Builtin.Layout.rasterBytes with
      | some (.blob bytes) => some bytes
      | _ => none
    let image ← Deui.RasterSource.make? columns rows bytes
    return .raster x y w h image
  else if fn == Builtin.Layout.label then
    let x ← (v.field? Builtin.Layout.labelX).bind readCoord
    let y ← (v.field? Builtin.Layout.labelY).bind readCoord
    let text ← (v.field? Builtin.Layout.labelText).bind Value.text?
    let size ← (v.field? Builtin.Layout.labelSize).bind Value.u64?
    let color ← (v.field? Builtin.Layout.labelColor).bind readUInt32
    return .label x y text size color
  else none

/-- Literal graphics need no runtime. A layer can also be a closed expression
returning a list of shapes, optionally wrapped in an explicit async record. -/
def DrawingLayer.read (v : Value) : DrawingLayer :=
  if v.kind? == some Kinds.async then
    .request ⟨(v.field? Kinds.expression).getD v, true⟩
  else match Graphic.read v with
    | some g => .graphic g
    | none => .request ⟨v, false⟩

/-- Actual editable field names supplied by a layout, including every
width alternative and the body of any disclosure. This is independent
of selection, fitting and fold state. -/
def Node.fieldKeys : Node → List CellId
  | .panes left right => left.fieldKeys ++ right.fieldKeys
  | .part key => [key]
  | .row children | .column children | .either children => children.flatMap Node.fieldKeys
  | .indent child | .center child | .pad _ child | .border child | .disclose _ child => child.fieldKeys
  | .words _ | .heading .. | .faint _ | .mono .. | .linkedMono .. | .rule | .drawing .. => []

/-- A disclosure is enabled only for a body without any editable part.
Nested valid controls share the host record's fold state. -/
def Node.hasDisclosure : Node → Bool
  | .disclose _ child => child.fieldKeys.isEmpty || child.hasDisclosure
  | .panes left right => left.hasDisclosure || right.hasDisclosure
  | .row children | .column children | .either children => (children.map Node.hasDisclosure).any id
  | .indent child | .center child | .pad _ child | .border child => child.hasDisclosure
  | .part _ | .words _ | .heading .. | .faint _ | .mono .. | .linkedMono .. | .rule | .drawing .. => false

/-- Jobs in painter's order, including drawings nested in panes. -/
def Node.requests : Node → List LayerRequest
  | .drawing _ _ layers => layers.filterMap fun
    | .request j => some j
    | .graphic _ => none
  | .panes left right => left.requests ++ right.requests
  | .row children | .column children | .either children => children.flatMap Node.requests
  | .indent child | .center child | .pad _ child | .border child | .disclose _ child => child.requests
  | .part _ | .words _ | .heading .. | .faint _ | .mono .. | .linkedMono .. | .rule => []

/-- A layout as written in a projection, with any drawing jobs still pending. -/
partial def Node.readProjection (v : Value) : Option Node := do
  guard (v.kind? == some Kinds.call)
  let function ← match v.field? Kinds.function with
    | some (.cell c) => some c
    | _ => none
  let children (label : CellId) : Option (List Node) :=
    match v.field? label with
    | some (.list items) => items.toList.mapM fun (_, w) => Node.readProjection w
    | _ => none
  let text (label : CellId) : Option String := (v.field? label).bind Value.text?
  if function == Builtin.Layout.row then .row <$> children Builtin.Layout.rowChildren
  else if function == Builtin.Layout.column then .column <$> children Builtin.Layout.columnChildren
  else if function == Builtin.Layout.either then .either <$> children Builtin.Layout.eitherChildren
  else if function == Builtin.Layout.panes then do
    let left ← (v.field? Builtin.Layout.panesLeft).bind Node.readProjection
    let right ← (v.field? Builtin.Layout.panesRight).bind Node.readProjection
    return .panes left right
  else if function == Builtin.Layout.indent then .indent <$> ((v.field? Builtin.Layout.indentChild).bind Node.readProjection)
  else if function == Builtin.Layout.words then .words <$> text Builtin.Layout.wordsContent
  else if function == Builtin.Layout.heading then do
    let content ← text Builtin.Layout.headingContent
    let level ← (v.field? Builtin.Layout.headingLevel).bind Value.u64?
    guard (level == 1 || level == 2)
    return .heading content (level == 1)
  else if function == Builtin.Layout.faint then .faint <$> text Builtin.Layout.faintContent
  else if function == Builtin.Layout.mono then do
    let content ← text Builtin.Layout.monoContent
    return .mono content ((text Builtin.Layout.monoTone).getD "ink")
  else if function == Builtin.Layout.linkedMono then do
    let content ← text Builtin.Layout.monoContent
    let tone := (text Builtin.Layout.monoTone).getD "ink"
    match (v.field? Builtin.Layout.monoAddress).bind TextAddress.decode with
    | some address => return .linkedMono content tone address
    | none => return .mono content tone
  else if function == Builtin.Layout.disclose then do
    let title ← text Builtin.Layout.discloseTitle
    let body ← (v.field? Builtin.Layout.discloseBody).bind Node.readProjection
    return .disclose title body
  else if function == Builtin.Layout.center then .center <$> ((v.field? Builtin.Layout.centerChild).bind Node.readProjection)
  else if function == Builtin.Layout.rule then some .rule
  else if function == Builtin.Layout.pad then do
    let amount ← (v.field? Builtin.Layout.padAmount).bind Value.u64?
    let child ← (v.field? Builtin.Layout.padChild).bind Node.readProjection
    return .pad amount child
  else if function == Builtin.Layout.border then .border <$> ((v.field? Builtin.Layout.borderChild).bind Node.readProjection)
  else if function == Builtin.Layout.drawing then do
    let w ← (v.field? Builtin.Layout.drawingWidth).bind Value.u64?
    let h ← (v.field? Builtin.Layout.drawingHeight).bind Value.u64?
    let shapes ← v.field? Builtin.Layout.drawingShapes
    let layers := match shapes with
      | .list items => items.toList.map fun (_, shape) => DrawingLayer.read shape
      | other => [DrawingLayer.read other]
    return .drawing w h layers
  else if function == Builtin.Layout.part then
    match v.field? Builtin.Layout.partField with
    | some (.cell c) => some (.part c)
    | _ => none
  else none

/-- A layout returned by Lean must already contain its shapes. Only
projections in the document can introduce new work. -/
def Node.read (v : Value) : Option Node := do
  let layout ← Node.readProjection v
  guard layout.requests.isEmpty
  return layout

namespace Display

/-- A registered presentation may ask its own slot to show a value as
an expression or as notebook prose. This is a property of that occurrence,
not the document, pane, filename or scalar kind. The owner identifies the
presentation requesting it, so inspecting that kind's fields suppresses
the request. A custom layout's ordinary `part` keeps the child's own
presentation; a new record never inherits an ambient expression role. -/
inductive ValueRole where
  | ordinary
  | expression (owner : CellId)
  /-- A layout constructor's list-valued parameter, still an expression.
  Columns/alternatives prefer stacked source; rows remain responsive. -/
  | layoutChildren (owner : CellId) (stacked : Bool)
  | prose (owner : CellId)
  | namedValue (owner : CellId)
  | sourceReference
  | sourceSection
  deriving DecidableEq, Inhabited

def ValueRole.owner : ValueRole → Option CellId
  | .expression k | .layoutChildren k _ | .prose k | .namedValue k => some k
  | .sourceReference | .sourceSection => some LeanData.block
  | .ordinary => none

def ValueRole.expressionIn (r : ValueRole) (p : Preset) : Bool :=
  match r with
  | .expression k | .layoutChildren k _ => p.projected && !p.hiddenKinds.contains k
  | _ => false

def ValueRole.proseIn (r : ValueRole) (p : Preset) : Bool :=
  match r with
  | .prose k => p.projected && !p.hiddenKinds.contains k
  | _ => false

/-- How a kid is drawn, as its place asks. -/
inductive Hint where
  /-- A value; `plain` if it's a field of a record with no kind, where a
  cell opens. A role is an optional request made by the parent's registered
  projection, never an instruction to change the child's semantic kind. -/
  | value (plain : Bool := false) (role : ValueRole := .ordinary)
  /-- A record's name, typed in place; without one, `missing`. A code
  binder name belongs only to its registered lambda or local binding. -/
  | name (missing : String) (codeOwner : Option CellId := none)
  /-- A lambda's parameters, and one of them (or a let's binding). -/
  | params
  | param (owner : CellId := Kinds.lambda)
  /-- A parameter's definition, of which its type is drawn. -/
  | paramType (owner : CellId := Kinds.lambda)
  /-- A notebook's entries, and a section's body. -/
  | entries
  | body
  /-- The label being typed for a new field, at the record it's added to. -/
  | label
  /-- A part of the document: an entry of the root notebook, held as a
  list of the one; and the end of its entries. -/
  | entry (position : Position)
  | end_
  deriving DecidableEq, Inhabited

def Hint.role : Hint → ValueRole
  | .value _ r => r
  | _ => .ordinary

/-- The parent's registered presentation is an explicit dependency of
the slot. An edit to its kind definition must recompose its children as
well as the parent itself. -/
def Hint.owner : Hint → Option CellId
  | .value _ role => role.owner
  | .name _ codeOwner => codeOwner
  | .params => some Kinds.lambda
  | .param k | .paramType k => some k
  | .entries => some Kinds.notebook
  | .body => some Kinds.section_
  | _ => none

/-- Lists pass along an expression-list request only. Notebook children
are prose occurrences; their own kind still decides their projection. -/
def Hint.item : Hint → Hint
  | .params => .param
  | .entry _ | .entries => .value false (.prose Kinds.notebook)
  | .body => .value false (.prose Kinds.section_)
  | .value _ (.expression k) | .value _ (.layoutChildren k _) => .value false (.expression k)
  | .value _ .sourceReference => .value false .sourceReference
  | _ => .value false

def Hint.isList : Value → Bool
  | .list _ => true
  | _ => false

/-- Each registered native presentation declares what its own structural
slots mean. Unknown/user-defined kinds have no implicit presentation
context, even when they appear inside a function argument. These
decisions are part of the same tree seed and write derivative, not a
second classifier walking the pane. -/
def Hint.field (hint : Hint) (kind : Option CellId) (l : CellId) (kid : Value) : Hint :=
  match hint with
  | .name .. => .value false
  | .end_ => if l == Kinds.entries then .end_ else .value true
  | .paramType owner =>
    if l == Kinds.name then .name "name" (some owner)
    else if l == Kinds.type_ then .value false (.expression owner)
    else .value false
  | _ =>
    match kind with
    | none => .value true
    | some k =>
      if k == Kinds.notebook then
        if l == Kinds.entries && Hint.isList kid then .entries else .value false
      else if k == Kinds.section_ then
        if l == Kinds.name then
          if hint.role == .sourceSection then .name "section" (some LeanData.block) else .name "section"
        else if l == Kinds.sectionBody && Hint.isList kid then .body
        else .value false
      else if k == Kinds.lambda then
        if l == Kinds.name then .name "λ" (some k)
        else if l == Kinds.params then .params
        else if l == Kinds.body || l == Kinds.returns then .value false (.expression k)
        else .value false
      else if k == Kinds.let_ then
        if l == Kinds.binding then .param k
        else if l == Kinds.value || l == Kinds.body then .value false (.expression k)
        else .value false
      else if k == Kinds.evaluation then
        if l == Kinds.expression then .value false (.expression k) else .value false
      else if k == Kinds.call then
        -- These are the stable parameter IDs of the registered layout
        -- constructors, not names, filenames or ambient notation modes.
        -- A retained extra field of that same identity still has its role.
        if l == Builtin.Layout.columnChildren || l == Builtin.Layout.eitherChildren then
          .value false (.layoutChildren k true)
        else if l == Builtin.Layout.rowChildren then .value false (.layoutChildren k false)
        else if l != Kinds.isa then .value false (.expression k) else .value false
      else if k == Kinds.def_ && l == Kinds.name then .name "name" (some k)
      else if k == Kinds.valueWrapper && l == Kinds.value then .value false (.namedValue k)
      -- The imported source block's name is independent outline metadata.
      else if k == LeanData.block && l == Kinds.name then .name "Outline label" (some k)
      else if k == LeanData.block && l == LeanData.syntaxTree then .value false .sourceSection
      else if k == LeanData.block && l == LeanData.references then .value false .sourceReference
      else if l == Kinds.name then .name "name"
      else .value false

/-- This request belongs to the original registered call and its
semantic column-children slot, never an ambient document mode. -/
theorem Hint.layoutColumn (hint : Hint) (kid : Value) :
    Hint.field (.value false hint.role) (some Kinds.call) Builtin.Layout.columnChildren kid =
      .value false (.layoutChildren Kinds.call true) := by rfl

theorem Hint.layoutListItem (owner : CellId) (stacked : Bool) :
    Hint.item (.value false (.layoutChildren owner stacked)) = .value false (.expression owner) := rfl

/-- Following a cell does not turn arbitrary fields into code. A parameter
opens as a binder definition; a reference in an expression keeps only
the explicit slot role as it opens. -/
def Hint.follow : Hint → Hint
  | .param owner => .paramType owner
  | .value _ role => .value false role
  | _ => .value false

theorem Hint.layoutListFollow (owner : CellId) (stacked : Bool) :
    Hint.follow (.value false (.layoutChildren owner stacked)) = .value false (.layoutChildren owner stacked) := rfl

/-- A value with what's inside it left out. -/
def emptied : Value → Value
  | .list _ => .list .nil
  | .record _ => .record .nil
  | v => v

/-- A value with what's inside its elements and fields left out: all of
its value that a frame is drawn from. -/
def shallow : Value → Value
  | .list items => .list (items.mapValues fun _ v => emptied v)
  | .record fields => .record (fields.mapValues fun _ v => emptied v)
  | v => v

/-- A selection within a folded container reveals its contents without
changing the saved fold. Following a cell uses the cell's own open rule. -/
def reveals (s : Selection) (path : Path) (sectionAt : Path → Bool) : Bool :=
  path.isPrefixOf s.path && match s.path.drop path.length with
    | [] => s.stage == .label
    | .follow :: _ => false
    | .key k :: _ => k == Kinds.sectionBody || !sectionAt path
    | .element _ :: _ => true

def visibleFolds (folds : List (Path × Bool)) (sel : Option Selection)
    (sectionAt : Path → Bool) : List (Path × Bool) :=
  match sel with
  | none => folds
  | some s => folds.filter fun f => !reveals s f.1 sectionAt

/-- Lists, records and sections start open. -/
def containerClosed (folds : List (Path × Bool)) (path : Path) : Bool :=
  (folds.find? (·.1 == path)).any (·.2)

variable (s : Shown) (errors : List Path)

/-- Whether a cell is drawn open at a path: as the user set it, else open
when it has a definition of the document's that's more than a name, isn't
inside another cell's definition, and is the root, a list's element, an
evaluation's expression, or a field of a record with no kind. Elsewhere, as
a call's function or argument or a kind, it shows as its name. -/
def isOpen (path : Path) (c : CellId) (plain : Bool) : Bool :=
  match s.folds.find? (·.1 == path) with
  | some (_, closed) => !closed && (s.doc.lookup? s.library c).isSome
  | none =>
    let more := match s.doc.definition? c with
      | some (.record (.cons l _ _ .nil)) => l != Kinds.name
      | some _ => true
      | none => false
    more && !(path.contains .follow) &&
      match path.getLast? with
      | none | some (.element _) => true
      | some (.key l) => l == Kinds.expression || (l != Kinds.isa && plain)
      | some .follow => false

private def decimalDigits (n places : Nat) : String :=
  let digits := toString n
  if places == 0 then digits
  else if digits.length ≤ places then
    "0." ++ String.ofList (List.replicate (places - digits.length) '0') ++ digits
  else (digits.dropEnd places).toString ++ "." ++ (digits.takeEnd places).toString

/-- Show enough decimal places that editing the displayed number starts
from the stored value. Lean's ordinary Float display rounds to six places. -/
def number (x : Float) : String := Id.run do
  if x == 0 then return if x.toBits == 0 then "0" else "-0"
  let .finite _ mantissa exponent _ := x.toModel.unpack | return toString x
  let sign := if x < 0 then "-" else ""
  if exponent ≥ 0 then return sign ++ toString (mantissa <<< exponent.toNat)
  -- The exact value is mantissa / 2^places. Skip leading fractional zeros,
  -- then try rounding at each place until the decimal reads back exactly.
  let places := exponent.natAbs
  let denominator := 2 ^ places
  let start := (toString (denominator / mantissa)).length - 1
  let mut scaled := mantissa * 10 ^ start
  for d in [start:places] do
    let rounded := (scaled + denominator / 2) / denominator
    if Float.ofScientific rounded true d == x.abs then
      return sign ++ decimalDigits rounded d
    scaled := scaled * 10
  return sign ++ decimalDigits (mantissa * 5 ^ places) places

/-- A message's first line and the indented lines that continue it, on one
line, cut short if it's long. -/
def brief (message : String) : String :=
  let line := match message.splitOn "\n" with
    | [] => ""
    | first :: rest =>
      let more := rest.takeWhile fun l => l.startsWith " " && !l.trimAscii.isEmpty
      " ".intercalate ((first :: more).map (·.trimAscii.toString))
  if line.length > 140 then (line.take 139).toString ++ "…" else line

/-- The path of the root notebook's entries, and of an entry at a position. -/
def entriesPath : Path := [.key Kinds.entries]

def entryAt (p : Position) : Path := entriesPath ++ [.element p]

/-- Every evaluation's expression in a value, after those gathered. -/
partial def expressionsInto (found : Array Value) : Value → Array Value
  | .cell _ | .blob _ => found
  | .list items => items.foldl (fun found _ v => expressionsInto found v) found
  | v@(.record fields) =>
    let found := if v.kind? == some Kinds.evaluation then
        match v.field? Kinds.expression with
        | some e => found.push e
        | none => found
      else found
    fields.foldl (fun found _ w => expressionsInto found w) found

/-- Every evaluation's expression in a value. -/
def expressionsIn (v : Value) : List Value := (expressionsInto #[] v).toList

private instance : DecidableEq Record := fun a b =>
  decidable_of_iff (Value.record a = Value.record b) (Value.record.injEq a b).to_iff

/-- What a part of the document is of: an entry of the root notebook; the
end of its entries, where one is added after the last; or the whole root. -/
inductive Entry where
  | entry (position : Position) (value : Value)
  | end_ (fields : Record)
  | whole (root : Option Value) (path : Path := []) (hint : Hint := .value false)
  deriving DecidableEq, Inhabited

/-- The root notebook's entries, if the root is one. -/
def notebookEntries? (root : Option Value) : Option Elements :=
  match root with
  | some v =>
    if v.kind? == some Kinds.notebook then
      match v.field? Kinds.entries with
      | some (.list items) => some items
      | _ => none
    else none
  | none => none

/-- An edit of a part: a new one, or its value written at a path within it. -/
inductive Entry.Edit where
  | replace (e : Entry)
  | write (rel : TreePath) (value : Option Value)

def Entry.Edit.apply : Entry.Edit → Entry → Entry
  | .replace e, _ => e
  | .write rel w, .entry p v => .entry p (v.written rel w)
  | .write rel w, .whole root path hint => .whole (root.map fun v => v.written rel w) path hint
  | .write _ _, .end_ fields => .end_ fields

abbrev Entry.edits : Deui.EditStructure := ⟨Entry, Entry.Edit, Entry.Edit.apply⟩

/-- Fields that belong to the notebook itself. The entries have their
own parts and the notebook kind is implicit. -/
def notebookFields : Option Value → Record
  | some (.record fields) =>
    (fields.erase (fun _ _ _ _ => trivial) Kinds.entries).erase (fun _ _ _ _ => trivial) Kinds.isa
  | _ => .nil

/-- The document's parts: the root notebook's entries and their end, or the
whole root. -/
def entries (root : Option Value) : List Entry :=
  match notebookEntries? root with
  | some items => items.toList.map (fun (p, w) => Entry.entry p w) ++ [.end_ (notebookFields root)]
  | none => [.whole root]

/-- A pane follows an occurrence only while it still leads to the same
stored location. Paths are absolute, so ordinary edits work inside a pane. -/
structure Focus where
  path : Path
  place : Location
  deriving DecidableEq

def Focus.value? (f : Focus) (d : Document) (extra : Library) : Option Value :=
  if d.location? f.path = some f.place then d.find? (Library.merge extra Builtin.library) f.path
  else none

/-- A replacement query covers the notebook as a whole. For its
duration there is one input slot in place of all the entry parts. -/
def replacingRoot (selection : Option Selection) : Bool :=
  selection.any fun s => s.path.isEmpty && s.stage == .edge && s.editing.any (·.picker)

/-- A focused occurrence retains the same slot request as the whole
document. Resolve it along the live graph, never by guessing field names
in the path. Focused parts are already refreshed on graph writes. -/
def hintAt (d : Document) (extra : Library) (path : Path) : Hint :=
  walk d.root (.value false) path
where
  walk : Option Value → Hint → Path → Hint
    | _, hint, [] => hint
    | some (.cell c), hint, .follow :: rest =>
      walk (d.lookup? (Library.merge extra Builtin.library) c) hint.follow rest
    | some v, hint, .key k :: rest =>
      let kid := v.field? k
      walk kid (hint.field v.kind? k (kid.map emptied |>.getD (.blob []))) rest
    | some v, hint, .element p :: rest =>
      walk (v.step? (.element p)) hint.item rest
    | _, _, _ :: _ => .value false

/-- Only the registered root notebook presentation can be decomposed
into independently incrementally laid-out entries. An authored notebook
projection must instead see its whole actual record. -/
def authoredNotebook (d : Document) (extra : Library) : Bool :=
  (d.root.bind Value.kind? == some Kinds.notebook) &&
    (declaredProjection (d.lookup? (Library.merge extra Builtin.library)) Kinds.notebook).isSome

def viewEntries (d : Document) (extra : Library) (selection : Option Selection) : Option Focus → List Entry
  | none =>
    if replacingRoot selection && (notebookEntries? d.root).isSome then [.whole none]
    else if authoredNotebook d extra then [.whole d.root]
    else entries d.root
  | some f => [.whole (f.value? d extra) f.path (hintAt d extra f.path)]

/-- Whether a selection changes what's drawn: one where there's no value
yet, which has a hole or a label drawn for it; a query being typed over a
value; and a line being typed that the document doesn't have as typed. A
resting selection and a caret in stored text are drawn over the layout.
Their paths affect container visibility through `visibleFolds` alone. -/
def drawnSelection (sel : Selection) : Bool :=
  sel.stage != .edge || sel.editing.any (!·.inLine)

/-- What of the editor's state the parts are drawn with: of the selection,
only one that changes what's drawn. -/
structure Seen where
  selection : Option Selection := none
  folds : List (Path × Bool) := []
  results : List (Value × Outcome) := []
  layouts : Shared (List ProjectionAnswer) := ⟨[]⟩
  /-- The definition of the label of a field the selection is giving a
  value. -/
  named : List (CellId × Value) := []
  /-- The paths of the values evaluations' errors are about, for the view
  drawn by derivative, which a part is given them by. -/
  failing : List Path := []
  /-- Which level of projection is active. -/
  preset : Preset := .all
  /-- Projection errors by kind cell, held as one object so parts compare it
  at once. -/
  projectionErrors : Shared (List (CellId × String)) := ⟨[]⟩
  /-- Extra read-only library cells loaded from external `.gid` library
  documents, held as one object for O(1) pointer comparison. -/
  extraLib : Shared Library := ⟨[]⟩
  focus : Option Focus := none
  deriving DecidableEq

namespace Entry

/-- Whether a path is an entry's, or under it. -/
def under (p : Position) : Path → Bool
  | .key k :: .element q :: _ => k == Kinds.entries && q == p
  | _ => false

/-- Whether a path is an entry's, or above it. -/
def over (p : Position) : Path → Bool
  | [] => true
  | [.key k] => k == Kinds.entries
  | [.key k, .element q] => k == Kinds.entries && q == p
  | _ => false

/-- Whether a selection is in a part, or the part in it, or it's of an
entry being added that the part draws. -/
def touches (e : Entry) (sel : Selection) : Bool :=
  match e with
  | .whole .. => true
  | .entry p _ =>
    under p sel.path || over p sel.path ||
      match sel.anchor with
      | some [.key k, .element q] => k == Kinds.entries && q == p
      | _ => false
  | .end_ _ =>
    match sel.path with
    | .key k :: .element _ :: _ =>
      k != Kinds.entries || sel.anchor == some entriesPath
    | _ => true

end Entry

/-- Whether a change of the editor's state leaves all the parts are drawn
with as it was: then no part is touched, and none is asked. -/
def still (c c' : Seen) : Bool :=
  equal c.selection c'.selection && equal c.folds c'.folds &&
    equal c.results c'.results && equal c.layouts c'.layouts && equal c.named c'.named &&
    equal c.failing c'.failing && decide (c.preset = c'.preset) &&
    equal c.projectionErrors c'.projectionErrors && equal c.extraLib c'.extraLib && decide (c.focus = c'.focus)

/-- A change that's still leaves the state the parts are drawn with as it
was. -/
theorem eq_of_still (c c' : Seen) (h : still c c' = true) : c' = c := by
  simp only [still, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, hf⟩, hres⟩, hl⟩, hn⟩, hfl⟩, hp⟩, hpe⟩, hel⟩, focus⟩ := h
  cases c; cases c'
  simp only [Seen.mk.injEq]
  exact ⟨(equal_sound _ _ hs).symm, (equal_sound _ _ hf).symm, (equal_sound _ _ hres).symm,
    (equal_sound _ _ hl).symm, (equal_sound _ _ hn).symm, (equal_sound _ _ hfl).symm,
    hp.symm, (equal_sound _ _ hpe).symm, (equal_sound _ _ hel).symm, focus.symm⟩

end Display

end Progred
