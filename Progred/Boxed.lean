import Progred.Display
import Progred.Form

/-!
The projection, as boxes: each value's own form (`Progred/Form.lean`),
by the first way of drawing that takes it, with a place for each thing
inside it; and a part of the document grown from them, value by value,
into boxes. What's drawn of what, which occurrence it is, and what a
selection changes are as `Progred/Display.lean` has them for text in
lines; how it's put together is the Rust version's: a list, a record or
an open cell is between delimiters drawn as tall as it is, and stacked,
its parts are a column between them.

It's worked out from nothing each time. `progred_boxes` is the editor
drawn with it (`Progred/Window.lean`); `progred` isn't yet.
-/

namespace Progred

open Deui Deui.Boxes

namespace Boxed

open Display (Hint Kid Seed Deep B)
open Form (sep)

def t (s : String) (face : Face := .ink) (mono : Bool := false) : Form := .text s face mono
def dim (s : String) : Form := .text s .dim

variable (s : Shown) (errors : List Path)

/-- A kid a step in: a slot in the form, for what's drawn there. -/
def kid (step : Step) (hint : Hint := .value) (about : List Path := errors) : B Form :=
  modifyGet fun kids => (.slot kids.size, kids.push { step := some step, hint, errors := about })

/-- A kid at the form's own path. -/
def kidHere (hint : Hint) : B Form :=
  modifyGet fun kids => (.slot kids.size, kids.push { step := none, hint, errors })

/-- A doc, as an occurrence. -/
def occ (path : Path) (kind : OccKind) (d : Form) (cell : Option CellId := none) : Form :=
  .marked ⟨path, kind, kind == .value && errors.contains path, cell⟩ d

/-- A hole: a place with no value, or the query being typed into it. -/
def hole (path : Path) : Form :=
  match Display.editingAt s path .pending with
  | some (typed, _) => occ errors path .hole (.line path typed .ink true)
  | none =>
    match Display.editingAt s path .edge with
    | some (typed, _) => occ errors path .hole (.line path typed .ink true)
    | none => occ errors path .hole .frame

/-- The value at a path drawn as a line: text in quotes, a number as its
digits; or, in its place, what's typed there that the document hasn't. -/
def line (path : Path) (v : Value) (typed : Option String) : Form :=
  let content (face : Face) (shown : String) : Form := .line path (typed.getD shown) face
  match v.text? with
  | some str => .row [t "\"" .string, content .string str, t "\"" .string]
  | none =>
    match v.u64? with
    | some n => content .number (toString n)
    | none =>
      match v.f64? with
      | some x => .row [content .number (Display.number x), dim "f64"]
      | none => content .ink ""

/-- A cell: open, its definition in parentheses; closed, its name, or its
kind and short id. One with no definition, the document's or the
library's, is drawn open on a hole, where a definition is given. -/
def cell (path : Path) (c : CellId) (plain : Bool) : B Form := do
  if (s.doc.lookup? s.library c).isNone || Display.isOpen s path c plain then
    return .around .paren (← kid errors .follow)
  else
    match s.doc.name? s.library c with
    | some n => return t n .name
    | none =>
      match (s.doc.lookup? s.library c).bind (·.kind?) with
      | some k => return .around .paren (.row [t (s.doc.shown s.library k) .name, dim (" " ++ c.short)])
      | none => return dim c.short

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

/-- A list's elements, each a kid drawn as `hint` asks, with a place to
insert before each and after the last, and the hole of an element being
added. -/
def elements (path : Path) (items : List (Position × Value)) (hint : Hint := .value) : B Elements := do
  -- The element being added, if the selection is pending in this list.
  let pending : Option Position :=
    match s.selection with
    | some sel =>
      if sel.stage == .pending && sel.path.dropLast == path then
        match sel.path.getLast? with
        | some (.element p) => if items.any (·.1 == p) then none else some p
        | _ => none
      else none
    | none => none
  -- Each position, and whether an element is there.
  let all : List (Position × Bool) :=
    match pending with
    | some p =>
      let before := items.filter fun (q, _) => Position.lt q p
      let after := items.filter fun (q, _) => !Position.lt q p
      before.map (fun (q, _) => (q, true)) ++ [(p, false)] ++ after.map fun (q, _) => (q, true)
    | none => items.map fun (q, _) => (q, true)
  let insertion (before after : Option Position) : Occ :=
    ⟨path ++ [.element (Position.between before after)], .insertion, false, none⟩
  -- The hole of an element being added is its own place: there's no
  -- place to insert beside it.
  let rec go (prev : Option (Position × Bool)) : List (Position × Bool) → B (List (Option Occ × Form))
    | [] => return []
    | (p, there) :: rest => do
      let beside := !there || (prev.map (·.2)).getD false
      let place := if beside then none else some (insertion (prev.map (·.1)) (some p))
      let item ← kid errors (.element p) hint
      return (place, item) :: (← go (some (p, !there)) rest)
  let last := match all.getLast? with
    | some (p, there) => if there then some (insertion (some p) none) else none
    | none => some (insertion none none)
  return ⟨← go none all, last⟩

def list (path : Path) (items : List (Position × Value)) : B Form := do
  return container .bracket (← elements s errors path items)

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

def field (path : Path) (label : CellId) (plain : Bool := false) : B Field := do
  let at_ := path ++ [.key label]
  let name := occ errors at_ .label (t (s.doc.shown s.library label) .label) (some label)
  return ⟨.row [name, dim ":"], ← kid errors (.key label) (.value plain)⟩

/-- The label being typed for a new field, if the selection is adding one
to the record at a path: a kid at the record's own path. -/
def newLabel (path : Path) : B (List Field) := do
  if (Display.editingAt s path .label).isSome then return [⟨← kidHere errors .label, .row []⟩] else return []

/-- The field whose value is being given, if the selection is pending at a
field the record at a path doesn't have yet: its label, and the hole. -/
def pendingField (path : Path) (fields : Record) : B (List Field) := do
  match s.selection with
  | some sel =>
    if sel.stage == .pending && sel.path.dropLast == path then
      match sel.path.getLast? with
      | some (.key l) => if fields.toList.any (·.1 == l) then return [] else return [← field s errors path l]
      | _ => return []
    else return []
  | none => return []

/-- A raw record: `{label: value, …}`, with a place at its end to add a
field. -/
def record (path : Path) (fields : Record) : B Form := do
  let shown ← (Display.ordered s fields.toList).mapM fun (l, _) => field s errors path l (plain := true)
  let adding := (← pendingField s errors path fields) ++ (← newLabel s errors path)
  let end_ := if adding.isEmpty then [occ errors path .fieldEnd .point] else []
  return braced (shown ++ adding) end_

/-- A record's name, typed in place: a kid. -/
def nameOf (missing : String) : B Form := kid errors (.key Kinds.name) (.name missing)

/-- A record of a kind: `kind name {fields}`, its kind's fields first, each
a hole where missing, then the rest. -/
def kinded (path : Path) (k : CellId) (fields : Record) : B Form := do
  let v := Value.record fields
  let declared := (Display.fieldsOf s k).filter (· != Kinds.name)
  let hasName := (Display.fieldsOf s k).contains Kinds.name || (v.field? Kinds.name).isSome
  let rest := (Display.ordered s fields.toList).filter fun (l, _) =>
    l != Kinds.isa && l != Kinds.name && !declared.contains l
  let slots ← declared.mapM fun l => field s errors path l
  let others ← rest.mapM fun (l, _) => field s errors path l
  let pending ← if declared.any (fun l => s.selection.any fun sel => sel.path == path ++ [.key l]) then pure []
    else pendingField s errors path fields
  let adding := pending ++ (← newLabel s errors path)
  let parts := slots ++ others ++ adding
  let name ← if hasName then pure [t " ", ← nameOf errors "name"] else pure []
  let head := [t (s.doc.shown s.library k) .name] ++ name
  if parts.isEmpty then return .row head
  else return .row (head ++ [t " ", braced parts])

/-- A notebook: its entries, a kid; one with no list of them, as a field. -/
def notebook (path : Path) (v : Value) : B Form := do
  match v.field? Kinds.entries with
  | some (.list _) => kid errors (.key Kinds.entries) .entries
  | _ => return .row [t "notebook " .name, (← field s errors path Kinds.entries).stacked]

/-- A section: its name over its body, indented. -/
def section_ (v : Value) : B Form := do
  let head : Form := .row [dim "▾ ", ← nameOf errors "section"]
  match v.field? Kinds.sectionBody with
  | some (.list _) => return .col [head, .indent (← kid errors (.key Kinds.sectionBody) .body)]
  | _ => return .col [head, .indent (← kid errors (.key Kinds.sectionBody))]

/-- An evaluation: its expression, then what it gives. -/
def evaluation (path : Path) (outcome : Option Outcome) : B Form := do
  let at_ := path ++ [.key Kinds.expression]
  let about := match outcome with
    | some (Outcome.failed _ (some rel)) => (at_ ++ rel) :: errors
    | _ => errors
  let expression ← kid errors (.key Kinds.expression) .value about
  let result : Form :=
    match outcome with
    | some (.value shown type) =>
      if shown.isEmpty then .row [t type .dim] else .row [t shown .result, t (" : " ++ type) .dim]
    | some (.failed message _) => t (Display.brief message) .error
    | none => dim "…"
  let marked := occ errors (path ++ [.key Kinds.evaluation]) .computed result
  let flat : Form := .row [expression, dim " → ", marked]
  let stacked : Form := .col [expression, .indent (.row [dim "→ ", marked])]
  return .alt flat stacked

/-- A lambda: `name [params] → body`, with what it returns after the
parameters if it says, or is being told. -/
def lambda (path : Path) (v : Value) : B Form := do
  let name ← nameOf errors "λ"
  let params ← kid errors (.key Kinds.params) .params
  let returnsPath := path ++ [.key Kinds.returns]
  let returns ←
    if (v.field? Kinds.returns).isSome || Display.pendingAt s returnsPath then
      pure [dim " : ", ← kid errors (.key Kinds.returns)]
    else pure []
  let body ← kid errors (.key Kinds.body)
  let head := [name, t " ", params] ++ returns
  let flat : Form := .row (head ++ [dim " → ", body])
  let stacked : Form := .col [.row (head ++ [dim " →"]), .indent body]
  return .alt flat stacked

/-- A call: the function, then its arguments by parameter; a function
written between two arguments goes between them. -/
def call (path : Path) (v : Value) : B Form := do
  let fn := v.field? Kinds.function
  let params : List CellId :=
    match fn with
    | some (.cell c) =>
      match (s.doc.lookup? s.library c).bind (·.field? Kinds.params) with
      | some (.list items) => items.toList.filterMap fun (_, p) => match p with | .cell c => some c | _ => none
      | _ => []
    | _ => []
  let symbol := match fn with
    | some (.cell c) => (Builtin.function? c).bind (·.symbol)
    | _ => none
  match symbol, params with
  | some sym, [a, b] =>
    let left ← kid errors (.key a)
    let right ← kid errors (.key b)
    let op := occ errors (path ++ [.key Kinds.function]) .value (dim (" " ++ sym ++ " "))
    return .around .paren (.row [left, op, right])
  | _, _ =>
    let head ← kid errors (.key Kinds.function)
    let args ← params.mapM fun p => field s errors path p
    let extra : List (CellId × Value) := match v with
      | .record fields => (Display.ordered s fields.toList).filter fun (l, _) =>
          l != Kinds.isa && l != Kinds.function && !params.contains l
      | _ => []
    let others ← extra.mapM fun (l, _) => field s errors path l
    let pending ← if params.any (fun l => s.selection.any fun sel => sel.path == path ++ [.key l]) then pure []
      else match v with
        | .record fields => pendingField s errors path fields
        | _ => pure []
    let adding := pending ++ (← newLabel s errors path)
    let parts := args ++ others ++ adding
    return .row [head, t " ", braced parts]

/-- A record, drawn by a layout: its parts are the record's own, at their
fields, so they're edited where they're drawn. -/
partial def layout : Node → B Form
  | .row children => return .row (← children.mapM layout)
  | .column children => return .col (← children.mapM layout)
  | .indent child => return .indent (← layout child)
  | .either children => do
    let drawn ← children.mapM layout
    return match drawn.reverse with
      | [] => .row []
      | last :: before => before.foldl (fun rest d => .alt d rest) last
  | .words content => return t content
  | .faint content => return dim content
  | .part field => kid errors (.key field)

/-- A value, by the first form that takes it. -/
def drawn (path : Path) (v : Value) (plain : Bool) (deep : Deep) : B Form := do
  match v with
  | .cell c => cell s errors path c plain
  | .blob b => return t (GidText.hex b) .number (mono := true)
  | .list items => list s errors path items.toList
  | .record fields =>
    if (v.text?.isSome || v.u64?.isSome || v.f64?.isSome) && fields.toList.length == 2 then return line path v none
    else if v.literal? Kinds.bool == some [1] then return t "true" .name
    else if v.literal? Kinds.bool == some [0] then return t "false" .name
    else
      match v.kind? with
      | some k =>
        if k == Kinds.notebook then notebook s errors path v
        else if k == Kinds.section_ then section_ errors v
        else if k == Kinds.evaluation then evaluation errors path deep.outcome
        else if k == Kinds.lambda then lambda s errors path v
        else if k == Kinds.call then call s errors path v
        else if k == Kinds.valueWrapper then
          return .row [← nameOf errors "name", t " = ", ← kid errors (.key Kinds.value)]
        else
          match deep.node with
          | some node => layout errors node
          | none => kinded s errors path k fields
      | none => record s errors path fields

/-- A value at a path, or the hole where there is none. -/
def value (path : Path) (v? : Option Value) (plain : Bool) (deep : Deep) : B Form := do
  match v? with
  | none => return hole s errors path
  | some v =>
    let cell := match v with
      | .cell c => some c
      | _ => none
    -- A picker over a value shows its query in the value's place.
    match Display.editingAt s path .edge with
    | some (typed, query) =>
      if query then return occ errors path .value (.line path typed .ink true) cell
      else return occ errors path .value (line path v (some typed)) cell
    | none => return occ errors path .value (← drawn s errors path v plain deep) cell

/-- A record's name, at its own path: typed in place; without one,
`missing` in its place. -/
def nameShape (path : Path) (v? : Option Value) (missing : String) : Form :=
  let bare (text : String) : Form := .line path text .name
  match Display.editingAt s path .edge, Display.editingAt s path .pending with
  | some (typed, _), _ => occ errors path .value (bare typed)
  | _, some (typed, _) => occ errors path .hole (bare typed)
  | none, none =>
    match v?.bind Value.text? with
    -- A name with nothing in it: its text, where the caret is, is before
    -- what stands for it.
    | some n => occ errors path .value (if n.isEmpty then .row [bare "", dim missing] else bare n)
    | none => occ errors path .hole (dim missing)

/-- A parameter: its name, and its definition, a kid, of which its type
is drawn. -/
def paramShape (path : Path) (v? : Option Value) (deep : Deep) : B Form := do
  match v?, Display.editingAt s path .edge with
  | some (.cell c), none =>
    return occ errors path .value (.row [t (s.doc.shown s.library c) .name, ← kid errors .follow .paramType]) (some c)
  | _, _ => value s errors path v? false deep

/-- A parameter's definition, as its type: drawn if it has one, or one is
being given. -/
def paramTypeShape (path : Path) (v? : Option Value) : B Form := do
  if ((v?.bind (·.field? Kinds.type_)).isSome || Display.pendingAt s (path ++ [.key Kinds.type_])) then
    return .row [dim ": ", ← kid errors (.key Kinds.type_)]
  else return .row []

/-- A lambda's parameters: each drawn as a parameter, unless the list is
being replaced. -/
def paramsShape (path : Path) (v? : Option Value) (deep : Deep) : B Form := do
  match v?, Display.editingAt s path .edge with
  | some (.list items), none =>
    return occ errors path .value (container .bracket (← elements s errors path items.toList .param))
  | _, _ => value s errors path v? false deep

/-- A notebook's entries, one under another, numbered. -/
def entriesShape (path : Path) (v? : Option Value) (deep : Deep) : B Form := do
  match v? with
  | some (.list items) =>
    let parts := (← elements s errors path items.toList).beside
    let numbered := (List.range parts.length).zip parts |>.map fun (i, d) =>
      (.row [dim (toString (i + 1) ++ (if i < 9 then "  " else " ")), d] : Form)
    return .col (sep (t "") numbered)
  | _ => value s errors path v? false deep

/-- A section's body, one under another. -/
def bodyShape (path : Path) (v? : Option Value) (deep : Deep) : B Form := do
  match v? with
  | some (.list items) => return .col (← elements s errors path items.toList).beside
  | _ => value s errors path v? false deep

/-- The label being typed for a new field. -/
def labelShape (path : Path) : Form :=
  match Display.editingAt s path .label with
  | some (typed, _) => .row [occ errors path .fieldEnd (.line path typed .label true), dim ": ", .frame]
  | none => .row []

/-- The hole of an entry being added, as a kid: the step to it is its
path's last. -/
def addingKid (hole : Path) : B Form :=
  match hole.getLast? with
  | some step => kid errors step
  | none => return .row []

/-- A part of the document that's an entry of the root notebook: the place
to add an entry before it, and the entry. An entry being added before it
is a line of its own, and takes that place. -/
def entryShape (p : Position) : B Form := do
  let path := Display.entryAt p
  match Display.adding s path with
  | some hole =>
    let h ← addingKid errors hole
    let item ← kid errors (.element p)
    return .col [h, t "", item, t ""]
  | none =>
    let place := occ errors path .entryPoint .point
    let item ← kid errors (.element p)
    return .col [.row [place, item], t ""]

/-- The end of the root notebook's entries: the place to add one after the
last, or the one being added there. -/
def endShape : B Form :=
  match Display.adding s Display.entriesPath with
  | some hole => addingKid errors hole
  | none => return occ errors Display.entriesPath .entryPoint .point

end Boxed

open Boxed in
/-- A value's own form and its kids: what's drawn at a path for a value,
as its hint asks. -/
def Boxed.shape (s : Shown) (path : Path) (hint : Display.Hint) (errors : List Path) (deep : Display.Deep)
    (v : Option Value) : Form × List Display.Kid :=
  let built : Display.B Form :=
    match hint with
    | .value plain => value s errors path v plain deep
    | .name missing => pure (nameShape s errors path v missing)
    | .param => paramShape s errors path v deep
    | .paramType => paramTypeShape s errors path v
    | .params => paramsShape s errors path v deep
    | .entries => entriesShape s errors path v deep
    | .body => bodyShape s errors path v deep
    | .label => pure (labelShape s errors path)
    | .entry p => entryShape s errors p
    | .end_ => endShape s errors
  let (form, kids) := built.run #[]
  (form, kids.toList)

namespace Boxed

/-- A seed's own form and its kids: drawn from the selection as it's seen
there, and the value without what's inside it. -/
def framed (s : Shown) (seed : Display.Seed) : Form × List Display.Kid :=
  shape { s with selection := Display.sees s seed } seed.path seed.hint seed.errors (Display.deepOf s seed.value)
    (seed.value.map Display.shallow)

/-- The boxes of a seed: its own form's, with its kids' in their places,
as deep as `fuel`. -/
def grow (s : Shown) (l : Look) : Nat → Display.Seed → Box Mark
  | 0, _ => (dim "…").box l #[]
  | fuel + 1, seed =>
    let made := framed s seed
    made.1.box l (made.2.map fun k => grow s l fuel (seed.kid s k)).toArray

/-- A part's boxes. -/
def part (l : Look) (i : Display.Input) : Box Mark := grow i.shown l Display.depth (Display.partSeed i.item.entry)

/-- A document's parts, one under another: all of it, worked out from
nothing. -/
def page (l : Look) (d : Document) (c : Display.Seen) : Box Mark :=
  match (((Display.entries d.root).map (Display.item fun x => d.cells[x]?)).map (Display.input c)).map (part l) with
  | [] => (t "").box l #[]
  | first :: rest => .column 0 [] first rest

end Boxed

end Progred
