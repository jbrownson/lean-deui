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
  /-- A query a picker answers, and which of its offers is chosen. -/
  | query (typed : Deui.Field) (choice : Nat := 0)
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

def choice : Editing → Nat
  | .query _ choice => choice
  | _ => 0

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
  | .query typed _, choice => .query typed choice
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
  deriving DecidableEq, Inhabited

/-- What an evaluation gave: a value and its type, or what went wrong, and
the value it's about, as a path from the expression, if it's in it. -/
inductive Outcome where
  | value (shown type : String)
  | failed (message : String) (at_ : Option Path := none)
  deriving Inhabited, DecidableEq

/-- How much projection to apply: all projections (user and built-in),
plain (built-ins and generic kinded records, skipping user-defined
projections), or raw (plain GID cells, blobs, lists and records). -/
inductive Preset where
  | all
  | plain
  | raw
  deriving DecidableEq, Inhabited, Repr

/-- What the projection is of, besides the document. -/
structure Shown where
  doc : Document
  library : Library
  selection : Option Selection := none
  /-- Folds the user set, by path: true is closed. -/
  folds : List (Path × Bool) := []
  /-- Evaluations' outcomes, by expression. -/
  results : List (Value × Outcome) := []
  /-- What projections that are functions gave: the function, the record,
  and its layout. -/
  layouts : List (Value × Value × Value) := []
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
  | indent (child : Node)
  /-- The first of its children that fits. -/
  | either (children : List Node)
  | words (content : String)
  | faint (content : String)
  /-- Centered horizontally in the width its column or container gives it. -/
  | center (child : Node)
  /-- A horizontal rule across whatever width its column gives it. -/
  | rule
  /-- Room all round, in units. -/
  | pad (amount : Nat) (child : Node)
  /-- A rounded border round its child. -/
  | border (child : Node)
  /-- The record's part at a field, drawn in place, where it's edited. -/
  | part (field : CellId)
  deriving Inhabited

/-- A layout, read from a value; none if the value isn't one all through. -/
partial def Node.read (v : Value) : Option Node := do
  guard (v.kind? == some Kinds.call)
  let function ← match v.field? Kinds.function with
    | some (.cell c) => some c
    | _ => none
  let children (label : CellId) : Option (List Node) :=
    match v.field? label with
    | some (.list items) => items.toList.mapM fun (_, w) => Node.read w
    | _ => none
  let text (label : CellId) : Option String := (v.field? label).bind Value.text?
  if function == Builtin.Layout.row then .row <$> children Builtin.Layout.rowChildren
  else if function == Builtin.Layout.column then .column <$> children Builtin.Layout.columnChildren
  else if function == Builtin.Layout.either then .either <$> children Builtin.Layout.eitherChildren
  else if function == Builtin.Layout.indent then .indent <$> ((v.field? Builtin.Layout.indentChild).bind Node.read)
  else if function == Builtin.Layout.words then .words <$> text Builtin.Layout.wordsContent
  else if function == Builtin.Layout.faint then .faint <$> text Builtin.Layout.faintContent
  else if function == Builtin.Layout.center then .center <$> ((v.field? Builtin.Layout.centerChild).bind Node.read)
  else if function == Builtin.Layout.rule then some .rule
  else if function == Builtin.Layout.pad then do
    let amount ← (v.field? Builtin.Layout.padAmount).bind Value.u64?
    let child ← (v.field? Builtin.Layout.padChild).bind Node.read
    return .pad amount child
  else if function == Builtin.Layout.border then .border <$> ((v.field? Builtin.Layout.borderChild).bind Node.read)
  else if function == Builtin.Layout.part then
    match v.field? Builtin.Layout.partField with
    | some (.cell c) => some (.part c)
    | _ => none
  else none

namespace Display

/-- How a kid is drawn, as its place asks. -/
inductive Hint where
  /-- A value; `plain` if it's a field of a record with no kind, where a
  cell opens. -/
  | value (plain : Bool := false)
  /-- A record's name, typed in place; without one, `missing`. -/
  | name (missing : String)
  /-- A lambda's parameters, and one of them. -/
  | params
  | param
  /-- A parameter's definition, of which its type is drawn. -/
  | paramType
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

/-- A number as it's typed: no trailing zeros, and no point if it's whole. -/
def number (x : Float) : String :=
  let text := toString x
  if text.contains '.' && !text.contains 'e' then
    let trimmed := (text.dropEndWhile (· == '0')).toString
    if trimmed.endsWith "." then (trimmed.dropEnd 1).toString else trimmed
  else text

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

/-- What a part of the document is of: an entry of the root notebook; the
end of its entries, where one is added after the last; or the whole root. -/
inductive Entry where
  | entry (position : Position) (value : Value)
  | end_
  | whole (root : Option Value)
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
  | .write rel w, .whole root => .whole (root.map fun v => v.written rel w)
  | .write _ _, .end_ => .end_

abbrev Entry.edits : Deui.EditStructure := ⟨Entry, Entry.Edit, Entry.Edit.apply⟩

/-- The document's parts: the root notebook's entries and their end, or the
whole root. -/
def entries (root : Option Value) : List Entry :=
  match notebookEntries? root with
  | some items => items.toList.map (fun (p, w) => Entry.entry p w) ++ [.end_]
  | none => [.whole root]

/-- Whether a selection changes what's drawn: one where there's no value
yet, which has a hole or a label drawn for it; a query being typed over a
value; and a line being typed that the document doesn't have as typed. A
selection that rests on a value is washed over what's drawn, and changes
none of it; nor does a caret in a line the document has, which is drawn
over the line: where the caret is, and what's selected of the text, is
nothing the layout reads. -/
def drawnSelection (sel : Selection) : Bool :=
  sel.stage != .edge || sel.editing.any (!·.inLine)

/-- What of the editor's state the parts are drawn with: of the selection,
only one that changes what's drawn. -/
structure Seen where
  selection : Option Selection := none
  folds : List (Path × Bool) := []
  results : List (Value × Outcome) := []
  layouts : Shared (List (Value × Value × Value)) := ⟨[]⟩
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
  | .whole _ => true
  | .entry p _ =>
    under p sel.path || over p sel.path ||
      match sel.anchor with
      | some [.key k, .element q] => k == Kinds.entries && q == p
      | _ => false
  | .end_ =>
    (match sel.anchor with
      | some [.key k] => k == Kinds.entries
      | _ => false) ||
    match sel.path with
    | [] => true
    | [.key k] => k == Kinds.entries
    | _ => false

end Entry

/-- Whether a change of the editor's state leaves all the parts are drawn
with as it was: then no part is touched, and none is asked. -/
def still (c c' : Seen) : Bool :=
  equal c.selection c'.selection && equal c.folds c'.folds &&
    equal c.results c'.results && equal c.layouts c'.layouts && equal c.named c'.named &&
    equal c.failing c'.failing && decide (c.preset = c'.preset) &&
    equal c.projectionErrors c'.projectionErrors && equal c.extraLib c'.extraLib

/-- A change that's still leaves the state the parts are drawn with as it
was. -/
theorem eq_of_still (c c' : Seen) (h : still c c' = true) : c' = c := by
  simp only [still, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hs, hf⟩, hres⟩, hl⟩, hn⟩, hfl⟩, hp⟩, hpe⟩, hel⟩ := h
  cases c; cases c'
  simp only [Seen.mk.injEq]
  exact ⟨(equal_sound _ _ hs).symm, (equal_sound _ _ hf).symm, (equal_sound _ _ hres).symm,
    (equal_sound _ _ hl).symm, (equal_sound _ _ hn).symm, (equal_sound _ _ hfl).symm,
    hp.symm, (equal_sound _ _ hpe).symm, (equal_sound _ _ hel).symm⟩

end Display

end Progred
