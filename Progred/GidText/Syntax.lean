import Progred.GidText.Token

/-!
GID text, second step: tokens and what's written. A file as written is a
tree: values that are a cell (by its id or by a name), a blob, a text, a
list or a record, in an envelope of binders, cells and a root. The tree is
written as tokens, laid out in lines, and tokens are read as a tree.

`File.read_pieces` is the law: a tree, written, reads back as the tree.
-/

namespace Progred.GidText

open Progred

/-- How a cell is written: by its id, or by a name the file's binders give
an id to. -/
inductive Ref where
  | id (c : CellId)
  | name (n : String)
  deriving DecidableEq, Inhabited

/-- A value as it's written. -/
inductive Syn where
  | ref (r : Ref)
  | blob (bytes : List UInt8)
  | text (s : String)
  | list (items : List (Position × Syn))
  | record (fields : List (Ref × Syn))
  deriving Inhabited

/-- A file as it's written: the ids its names stand for, its cells'
definitions, and its root. -/
structure File where
  binders : List (String × CellId) := []
  cells : List (Ref × Syn) := []
  root : Option Syn := none

/-! ## Writing -/

def Ref.tok : Ref → Tok
  | .id c => .id c
  | .name n => .name n

/-- What closes a list or a record: on a line of its own at the indent it
was opened at, unless it's empty. -/
def closing (empty : Bool) (indent : Nat) (close : Tok) : List Piece :=
  (if empty then [] else [.line indent]) ++ [.tok close]

mutual
/-- A value as pieces, at an indent: a list's elements and a record's
fields each on a line, two spaces further in, each ended by a comma. -/
def Syn.pieces (indent : Nat) : Syn → List Piece
  | .ref r => [.tok r.tok]
  | .blob bytes => [.tok (.blob bytes)]
  | .text s => [.tok (.text s)]
  | .list items => .tok .lbracket :: Syn.itemsPieces (indent + 2) items ++ closing items.isEmpty indent .rbracket
  | .record fields => .tok .lbrace :: Syn.fieldsPieces (indent + 2) fields ++ closing fields.isEmpty indent .rbrace

/-- A list's elements, each on a line: its position, a colon, and it. -/
def Syn.itemsPieces (indent : Nat) : List (Position × Syn) → List Piece
  | [] => []
  | (p, v) :: rest =>
    [.line indent, .tok (.blob p.val), .tok .colon, .space] ++ v.pieces indent ++ [.tok .comma] ++
      Syn.itemsPieces indent rest

/-- A record's fields, each on a line: its label, a colon, and its value. -/
def Syn.fieldsPieces (indent : Nat) : List (Ref × Syn) → List Piece
  | [] => []
  | (l, v) :: rest =>
    [.line indent, .tok l.tok, .tok .colon, .space] ++ v.pieces indent ++ [.tok .comma] ++
      Syn.fieldsPieces indent rest
end

/-- The binders, each on a line: its name in quotes, a colon, and its id. -/
def bindersPieces : List (String × CellId) → List Piece
  | [] => []
  | (n, c) :: rest => [.line 4, .tok (.text n), .tok .colon, .space, .tok (.id c), .tok .comma] ++ bindersPieces rest

/-- A file as pieces: `binders`, `cells` and, if there is one, `root`. -/
def File.pieces (f : File) : List Piece :=
  [.tok .lbrace, .line 2, .tok (.text "binders"), .tok .colon, .space, .tok .lbrace] ++ bindersPieces f.binders ++
    [.line 2, .tok .rbrace, .tok .comma, .line 2, .tok (.text "cells"), .tok .colon, .space, .tok .lbrace] ++
    Syn.fieldsPieces 4 f.cells ++ [.line 2, .tok .rbrace, .tok .comma] ++
    (match f.root with
      | some r => [.line 2, .tok (.text "root"), .tok .colon, .space] ++ r.pieces 2 ++ [.tok .comma]
      | none => []) ++
    [.line 0, .tok .rbrace, .line 0]

/-! ## Reading

Each reader is given tokens and gives back what it read with the tokens
left over, and a proof that fewer are left than it was given (`Left`).
That's what lets one reader call another on what's left, any number of
times, and still be known to end: the tokens only ever get fewer.

One call is on the same tokens: a list's reader, for an element with no
position, hands its tokens to the value reader as they are. So the measure
that gets smaller (`termination_by`) is the tokens left and then which
reader it is, the value reader counting as less than the other two. -/

/-- What's left of tokens `ts` after reading some: fewer than `ts`. -/
abbrev Left (ts : List Tok) := { rest : List Tok // rest.length < ts.length }

/-- Where in the tokens something went wrong: the next few, as written. -/
def near (ts : List Tok) : String :=
  match ts with
  | [] => "at the end"
  | _ => s!"at `{String.ofList (spell ((ts.take 8).map .tok))}`"

/-- Tokens past a comma, if one is next: commas between entries may be
left out. -/
def comma : List Tok → List Tok
  | .comma :: rest => rest
  | ts => ts

theorem comma_le (ts : List Tok) : (comma ts).length ≤ ts.length := by
  unfold comma
  split <;> simp

/-- A token as a cell: an id or a name. -/
def Ref.of? : Tok → Option Ref
  | .id c => some (.id c)
  | .name n => some (.name n)
  | _ => none

/-- A list's elements with their positions, if each was given one. -/
def positions? : List (Option Position × Syn) → Option (List (Position × Syn))
  | [] => some []
  | (some p, v) :: rest => (positions? rest).map ((p, v) :: ·)
  | (none, _) :: _ => none

/-- A list from its elements as read: with the positions given, if every
element has one; or, if none has, spread evenly in the order written. -/
def positioned (items : List (Option Position × Syn)) : Except String (List (Position × Syn)) :=
  match positions? items with
  | some ps => .ok ps
  | none =>
    if items.all (·.1.isNone) then .ok ((Position.spread items.length).zip (items.map (·.2)))
    else .error "a list's elements all have positions, or none do"

mutual
/-- A value, from the tokens it starts. -/
def value : (ts : List Tok) → Except String (Syn × Left ts)
  | .text s :: rest => .ok (.text s, ⟨rest, by simp⟩)
  | .blob bytes :: rest => .ok (.blob bytes, ⟨rest, by simp⟩)
  | .id c :: rest => .ok (.ref (.id c), ⟨rest, by simp⟩)
  | .name n :: rest => .ok (.ref (.name n), ⟨rest, by simp⟩)
  | .lbrace :: rest =>
    match fields rest with
    | .error e => .error e
    | .ok (fs, ⟨rest', h⟩) => .ok (.record fs, ⟨rest', by simp; omega⟩)
  | .lbracket :: rest =>
    match items rest with
    | .error e => .error e
    | .ok (is, ⟨rest', h⟩) =>
      match positioned is with
      | .error e => .error e
      | .ok ps => .ok (.list ps, ⟨rest', by simp; omega⟩)
  | ts => .error s!"expected a value {near ts}"
termination_by ts => (ts.length, 0)
decreasing_by all_goals (simp_wf; first | omega | (simp [Prod.lex_def]; omega))

/-- A record's fields, up to and past its closing brace. -/
def fields : (ts : List Tok) → Except String (List (Ref × Syn) × Left ts)
  | .rbrace :: rest => .ok ([], ⟨rest, by simp⟩)
  | t :: .colon :: rest =>
    match Ref.of? t with
    | none => .error s!"a label is a cell {near (t :: .colon :: rest)}"
    | some l =>
      match value rest with
      | .error e => .error e
      | .ok (v, ⟨rest', h⟩) =>
        have fewer := comma_le rest'
        match fields (comma rest') with
        | .error e => .error e
        | .ok (fs, ⟨rest'', h'⟩) => .ok ((l, v) :: fs, ⟨rest'', by simp; omega⟩)
  | ts => .error s!"expected a label and a colon, or the closing brace, {near ts}"
termination_by ts => (ts.length, 1)
decreasing_by all_goals (simp_wf; first | omega | (simp [Prod.lex_def]; omega))

/-- A list's elements, up to and past its closing bracket: each led by its
position and a colon, or not. -/
def items : (ts : List Tok) → Except String (List (Option Position × Syn) × Left ts)
  | .rbracket :: rest => .ok ([], ⟨rest, by simp⟩)
  | .blob p :: .colon :: rest =>
    if valid : p.getLast?.getD 0 ≠ 0 then
      match value rest with
      | .error e => .error e
      | .ok (v, ⟨rest', h⟩) =>
        have fewer := comma_le rest'
        match items (comma rest') with
        | .error e => .error e
        | .ok (is, ⟨rest'', h'⟩) => .ok ((some ⟨p, valid⟩, v) :: is, ⟨rest'', by simp; omega⟩)
    else .error "a position must have at least one byte and end in a nonzero byte"
  | t :: ts =>
    match value (t :: ts) with
    | .error e => .error e
    | .ok (v, ⟨rest', h⟩) =>
      if rest'.head? = some .colon then .error s!"a position is a blob {near (t :: ts)}"
      else
        have fewer := comma_le rest'
        have h : rest'.length < ts.length + 1 := by simpa using h
        match items (comma rest') with
        | .error e => .error e
        | .ok (is, ⟨rest'', h'⟩) => .ok ((none, v) :: is, ⟨rest'', by simp; omega⟩)
  | [] => .error "a list has no closing bracket"
termination_by ts => (ts.length, 1)
decreasing_by all_goals (simp_wf; first | omega | (simp [Prod.lex_def]; omega))
end

/-- The binders, up to and past their closing brace: each a name in
quotes, a colon and an id. -/
def binders : (ts : List Tok) → Except String (List (String × CellId) × Left ts)
  | .rbrace :: rest => .ok ([], ⟨rest, by simp⟩)
  | .text n :: .colon :: .id c :: rest =>
    have fewer := comma_le rest
    match binders (comma rest) with
    | .error e => .error e
    | .ok (bs, ⟨rest', h⟩) => .ok ((n, c) :: bs, ⟨rest', by simp; omega⟩)
  | ts => .error s!"a binder is a name in quotes, a colon and a cell's id, {near ts}"
termination_by ts => ts.length
decreasing_by simp_wf; omega

/-- The envelope's parts, up to its closing brace, onto the file read so
far: `binders`, `cells` and `root`, each named in quotes. -/
def envelope (f : File) : (ts : List Tok) → Except String File
  | [.rbrace] => .ok f
  | .rbrace :: _ :: _ => .error "unexpected tokens after the document"
  | .text key :: .colon :: rest =>
    if key = "binders" then
      match rest with
      | .lbrace :: rest =>
        match binders rest with
        | .error e => .error e
        | .ok (bs, ⟨rest', _h⟩) =>
          have _fewer := comma_le rest'
          envelope { f with binders := f.binders ++ bs } (comma rest')
      | _ => .error s!"binders are in braces, {near rest}"
    else if key = "cells" then
      match rest with
      | .lbrace :: rest =>
        match fields rest with
        | .error e => .error e
        | .ok (cs, ⟨rest', _h⟩) =>
          have _fewer := comma_le rest'
          envelope { f with cells := f.cells ++ cs } (comma rest')
      | _ => .error s!"cells are in braces, {near rest}"
    else if key = "root" then
      if f.root.isSome then .error "a document has two roots" else
      match value rest with
      | .error e => .error e
      | .ok (v, ⟨rest', _h⟩) =>
        have _fewer := comma_le rest'
        envelope { f with root := some v } (comma rest')
    else .error s!"an envelope has binders, cells and root, not {key}"
  | ts => .error s!"expected binders, cells or root, or the closing brace, {near ts}"
termination_by ts => ts.length
decreasing_by all_goals (simp_wf; omega)

/-- A document must consume its entire input. Even another well-formed
document after the closing brace is an error. -/
theorem no_trailing (f : File) (t : Tok) (ts : List Tok) :
    (envelope f (.rbrace :: t :: ts)).isOk = false := by rw [envelope]; rfl

/-- A second root cannot silently replace the first. -/
theorem one_root (f : File) (v : Syn) (rest : List Tok) :
    (envelope { f with root := some v } (.text "root" :: .colon :: rest)).isOk = false := by
  rw [envelope.eq_def]; rfl

/-- A file, from its tokens. -/
def File.read : List Tok → Except String File
  | .lbrace :: rest => envelope {} rest
  | ts => .error s!"a document starts with a brace, {near ts}"

/-! ## What's written reads back

`Gives` says what a reader made of its tokens. The three laws for values,
fields and elements are proved together, each using the others for what's
inside: a record's law uses the fields' law, which uses the value's law
for each field's value, which is smaller than the record. -/

/-- A reader, given `ts`, read `a` and left `rest`. -/
def Gives {α : Type} {ts : List Tok} (r : Except String (α × Left ts)) (a : α) (rest : List Tok) : Prop :=
  ∃ h : rest.length < ts.length, r = .ok (a, ⟨rest, h⟩)

@[simp] theorem toks_tok (t : Tok) (ps : List Piece) : toks (.tok t :: ps) = t :: toks ps := rfl
@[simp] theorem toks_space (ps : List Piece) : toks (.space :: ps) = toks ps := rfl
@[simp] theorem toks_line (n : Nat) (ps : List Piece) : toks (.line n :: ps) = toks ps := rfl
@[simp] theorem toks_nil : toks [] = [] := rfl

/-- The tokens of pieces one after another are the tokens of each. -/
@[simp] theorem toks_append (ps qs : List Piece) : toks (ps ++ qs) = toks ps ++ toks qs := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases p <;> simp [ih]

/-- What closes a list or a record is one token, however it's laid out. -/
@[simp] theorem toks_closing (empty : Bool) (indent : Nat) (close : Tok) : toks (closing empty indent close) = [close] := by
  cases empty <;> rfl

/-- Elements written each with a position read back with those positions. -/
theorem positioned_some (items : List (Position × Syn)) :
    positioned (items.map fun (p, v) => (some p, v)) = .ok items := by
  have all : positions? (items.map fun (p, v) => (some p, v)) = some items := by
    induction items with
    | nil => rfl
    | cons x items ih => obtain ⟨p, v⟩ := x; simp [positions?, ih]
  simp [positioned, all]

/-- A cell's token reads back as the cell. -/
@[simp] theorem Ref.of?_tok (r : Ref) : Ref.of? r.tok = some r := by cases r <;> rfl

mutual
/-- **A value, written, reads back as the value**, and leaves whatever
came after it. -/
theorem value_pieces (v : Syn) (indent : Nat) (rest : List Tok) :
    Gives (value (toks (v.pieces indent) ++ rest)) v rest := by
  cases v with
  | ref r => cases r <;> exact ⟨by simp [Syn.pieces, Ref.tok], by simp [Syn.pieces, Ref.tok, value]⟩
  | blob bytes => exact ⟨by simp [Syn.pieces], by simp [Syn.pieces, value]⟩
  | text s => exact ⟨by simp [Syn.pieces], by simp [Syn.pieces, value]⟩
  | list items =>
    have shape : toks ((Syn.list items).pieces indent) ++ rest =
        .lbracket :: (toks (Syn.itemsPieces (indent + 2) items) ++ .rbracket :: rest) := by simp [Syn.pieces]
    obtain ⟨h, inside⟩ := items_pieces items (indent + 2) rest
    rw [shape]
    exact ⟨by simp; omega, by rw [value, inside]; simp [positioned_some]⟩
  | record fields =>
    have shape : toks ((Syn.record fields).pieces indent) ++ rest =
        .lbrace :: (toks (Syn.fieldsPieces (indent + 2) fields) ++ .rbrace :: rest) := by simp [Syn.pieces]
    obtain ⟨h, inside⟩ := fields_pieces fields (indent + 2) rest
    rw [shape]
    exact ⟨by simp; omega, by rw [value, inside]⟩

/-- **A list's elements, written, read back as the elements**, each with
its position, up to and past the closing bracket. -/
theorem items_pieces (items : List (Position × Syn)) (indent : Nat) (rest : List Tok) :
    Gives (GidText.items (toks (Syn.itemsPieces indent items) ++ .rbracket :: rest))
      (items.map fun (p, v) => (some p, v)) rest := by
  cases items with
  | nil => exact ⟨by simp [Syn.itemsPieces], by simp [Syn.itemsPieces, GidText.items]⟩
  | cons x items =>
    obtain ⟨p, v⟩ := x
    have shape : toks (Syn.itemsPieces indent ((p, v) :: items)) ++ .rbracket :: rest =
        .blob p.val :: .colon :: (toks (v.pieces indent) ++
          .comma :: (toks (Syn.itemsPieces indent items) ++ .rbracket :: rest)) := by simp [Syn.itemsPieces]
    obtain ⟨_, first⟩ := value_pieces v indent (.comma :: (toks (Syn.itemsPieces indent items) ++ .rbracket :: rest))
    obtain ⟨_, others⟩ := items_pieces items indent rest
    rw [shape]
    exact ⟨by simp; omega, by rw [GidText.items, dite_eq_left p.property, first]; simp only [comma]; rw [others]; rfl⟩

/-- **A record's fields, written, read back as the fields**, up to and
past the closing brace. -/
theorem fields_pieces (fields : List (Ref × Syn)) (indent : Nat) (rest : List Tok) :
    Gives (GidText.fields (toks (Syn.fieldsPieces indent fields) ++ .rbrace :: rest)) fields rest := by
  cases fields with
  | nil => exact ⟨by simp [Syn.fieldsPieces], by simp [Syn.fieldsPieces, GidText.fields]⟩
  | cons x fields =>
    obtain ⟨l, v⟩ := x
    have shape : toks (Syn.fieldsPieces indent ((l, v) :: fields)) ++ .rbrace :: rest =
        l.tok :: .colon :: (toks (v.pieces indent) ++
          .comma :: (toks (Syn.fieldsPieces indent fields) ++ .rbrace :: rest)) := by simp [Syn.fieldsPieces]
    obtain ⟨_, first⟩ := value_pieces v indent (.comma :: (toks (Syn.fieldsPieces indent fields) ++ .rbrace :: rest))
    obtain ⟨_, others⟩ := fields_pieces fields indent rest
    rw [shape]
    refine ⟨by simp; omega, ?_⟩
    cases l <;>
      · simp only [Ref.tok]
        rw [GidText.fields]
        · simp only [Ref.of?]; rw [first]; simp only [comma]; rw [others]
        · nofun
end

/-- **Binders, written, read back as the binders**, up to and past the
closing brace. -/
theorem binders_pieces (bs : List (String × CellId)) (rest : List Tok) :
    Gives (binders (toks (bindersPieces bs) ++ .rbrace :: rest)) bs rest := by
  induction bs with
  | nil => exact ⟨by simp [bindersPieces], by simp [bindersPieces, binders]⟩
  | cons b bs ih =>
    obtain ⟨n, c⟩ := b
    obtain ⟨_, others⟩ := ih
    have shape : toks (bindersPieces ((n, c) :: bs)) ++ .rbrace :: rest =
        .text n :: .colon :: .id c :: .comma :: (toks (bindersPieces bs) ++ .rbrace :: rest) := by
      simp [bindersPieces]
    rw [shape]
    exact ⟨by simp; omega, by rw [binders]; simp only [comma]; rw [others]⟩

/-- The end of the envelope: the root, if the file has one, is read, and
the closing brace ends the file. -/
theorem envelope_root (f : File) (root : Option Syn) :
    envelope { f with root := none }
      (toks ((match root with
          | some r => [.line 2, .tok (.text "root"), .tok .colon, .space] ++ r.pieces 2 ++ [.tok .comma]
          | none => []) ++ [.line 0, .tok .rbrace, .line 0])) = .ok { f with root := root } := by
  cases root with
  | none => simp [envelope]
  | some r =>
    obtain ⟨_, read⟩ := value_pieces r 2 [.comma, .rbrace]
    have shape : toks (([.line 2, .tok (.text "root"), .tok .colon, .space] ++ r.pieces 2 ++ [.tok .comma]) ++
        [.line 0, .tok .rbrace, .line 0]) = .text "root" :: .colon :: (toks (r.pieces 2) ++ [.comma, .rbrace]) := by
      simp
    show envelope _ (toks (([.line 2, .tok (.text "root"), .tok .colon, .space] ++ r.pieces 2 ++ [.tok .comma]) ++
        [.line 0, .tok .rbrace, .line 0])) = _
    rw [shape, envelope.eq_def]
    simp only [String.reduceEq, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [read]
    simp [comma, envelope]

/-- **A file, written, reads back as the file.** -/
theorem File.read_pieces (f : File) : File.read (toks f.pieces) = .ok f := by
  obtain ⟨bs, cs, root⟩ := f
  -- What's written after the cells, and after the binders.
  let last := toks ((match root with
      | some r => [.line 2, .tok (.text "root"), .tok .colon, .space] ++ r.pieces 2 ++ [.tok .comma]
      | none => []) ++ [Piece.line 0, .tok .rbrace, .line 0])
  let middle := Tok.comma :: .text "cells" :: .colon :: .lbrace :: (toks (Syn.fieldsPieces 4 cs) ++ .rbrace :: .comma :: last)
  have shape : toks (File.pieces ⟨bs, cs, root⟩) =
      .lbrace :: .text "binders" :: .colon :: .lbrace :: (toks (bindersPieces bs) ++ .rbrace :: middle) := by
    simp [File.pieces, middle, last]
  obtain ⟨_, readBinders⟩ := binders_pieces bs middle
  obtain ⟨_, readCells⟩ := fields_pieces cs 4 (.comma :: last)
  rw [shape, File.read, envelope]
  simp only [↓reduceIte]
  rw [readBinders]
  simp only [middle, comma]
  rw [envelope]
  simp only [String.reduceEq, ↓reduceIte]
  rw [readCells]
  simp only [comma, List.nil_append]
  exact envelope_root ⟨bs, cs, none⟩ root

end Progred.GidText
