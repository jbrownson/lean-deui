import Progred.GidText.Values

/-!
GID text: a document as a file. One envelope, `{ "binders": {…}, "cells":
{…}, "root": value }`, each part optional. A value is quoted text, a blob
`0x…`, a cell (32 hex digits, or a binder's name), a record `{label: value,
…}` or a list `[value, …]`, an element optionally led by its position
`0x…:`. `binders` gives names to cell ids, for this file only; a name not
bound there gets a fresh id.

`load_write` is the law: **a document saved and loaded is the document.**

Writing goes down three steps and reading comes back up them, and each
step has its own law, in its own file, saying the way up undoes the way
down:

    document ──File.of──▶ tree ──File.pieces──▶ tokens ──spell──▶ characters
    document ◀─document── tree ◀──File.read──── tokens ◀──lex──── characters

1. `GidText/Token.lean`, characters and tokens. `lex_spell`: tokens,
   spelled out with their spaces and new lines, are read back as the
   tokens. It rests on `GidText/Hex.lean`: a cell's id and a blob's bytes
   read back from their hex digits (`ofHex?_hex`, `bytes?_bytesChars`).
2. `GidText/Syntax.lean`, tokens and the tree of what's written.
   `File.read_pieces`: a tree, laid out as tokens, is read back as the
   tree.
3. `GidText/Values.lean`, the tree and the document. `File.document_of`:
   a document's tree, its cells written by names, is read back as the
   document.

The law here only puts the three end to end.

No reader takes fuel or is `partial`. Each is known to end by what it's
given getting smaller: the characters left, the tokens left, or the tree.
-/

namespace Progred.GidText

open Progred

/-- A blob as it's written: `0x` and two hex digits a byte. -/
def hex (bytes : List UInt8) : String := String.ofList (Tok.blob bytes).chars

/-- A document, as text: binders by name, cells named first, by name. -/
def write (d : Document) (lib : Library) : String :=
  String.ofList (spell (File.of d lib).pieces)

/-- A compact layout changes only the indentation of a formatting line,
never a token (including the characters of quoted text). Retain all line
breaks, separators, binders and positioned list elements. -/
private def Piece.unindented : Piece → Piece
  | .line _ => .line 0
  | p => p

/-- The same GID grammar and graph as `write`, without formatting
indentation. The normal human-readable writer is unchanged. -/
def writeCompact (d : Document) (lib : Library) : String :=
  String.ofList (spell ((File.of d lib).pieces.map Piece.unindented))

/-- A local transport can omit optional names without losing any graph
    identity or changing the ordinary GID grammar. -/
def writeCompactIds (d : Document) : String :=
  String.ofList (spell ((File.ofIds d).pieces.map Piece.unindented))

/-- Compact ordinary GID using a chosen local alias table. The original
human-facing name selection and binderless transport remain available. -/
def writeCompactWithNames (d : Document) (table : List (CellId × String)) : String :=
  String.ofList (spell ((File.withNames d d.cells.toList table).pieces.map Piece.unindented))

private theorem toks_unindented (ps : List Piece) : toks (ps.map Piece.unindented) = toks ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    cases p <;> simp [Piece.unindented, toks, ih]

private theorem unindented_names (ps : List Piece)
    (names : ∀ n, Piece.tok (.name n) ∈ ps → nameOk n = true) :
    ∀ n, Piece.tok (.name n) ∈ ps.map Piece.unindented → nameOk n = true := by
  intro n here
  obtain ⟨p, hp, he⟩ := List.mem_map.mp here
  have same : p = .tok (.name n) := by
    cases p with
    | tok t => exact he
    | space => cases he
    | line i => cases he
  exact names n (same ▸ hp)

/-- Compact and pretty documents have exactly the same lexical tokens. -/
theorem compact_tokens (d : Document) (lib : Library) :
    lex (writeCompact d lib).toList = lex (write d lib).toList := by
  let ps := (File.of d lib).pieces
  have names := File.of_names d lib
  have a : lex (writeCompact d lib).toList = .ok (toks ps) := by
    rw [writeCompact, String.toList_ofList]
    exact (lex_spell _ (unindented_names ps names)).trans (congrArg Except.ok (toks_unindented ps))
  have b : lex (write d lib).toList = .ok (toks ps) := by
    rw [write, String.toList_ofList]
    exact lex_spell _ names
  exact a.trans b.symm

/-- The file a text is: its characters as tokens, the tokens as a tree. -/
def read (text : String) : Except String File := do
  let tokens ← lex text.toList
  File.read tokens

/-- A document, from its text, `others` giving cells to the names the text
uses and doesn't bind. -/
def load (others : List (String × CellId)) (text : String) : Except String Document := do
  let file ← read text
  file.document others

/-- A document, from its text: `load`, with a new cell for each name the
text uses and doesn't bind. -/
def parse (text : String) : IO (Except String Document) := do
  match read text with
  | .error e => return .error e
  | .ok file =>
    let others ← file.unbound.mapM fun name => do return (name, ← CellId.new)
    return file.document others

/-- **A document saved and loaded is the document**: the text written for
it is read without error, as that document.

It holds for every document there is, whatever the library its names come
from, and whatever cells stand by for unbound names: its text binds every
name it uses. -/
theorem load_write (d : Document) (lib : Library) (others : List (String × CellId)) :
    load others (write d lib) = .ok d := by
  -- Step 1: the characters written are read back as the tree's tokens.
  have asTokens : lex (write d lib).toList = .ok (toks (File.of d lib).pieces) := by
    rw [write, String.toList_ofList]
    exact lex_spell _ (fun n here => File.of_names d lib n here)
  -- Step 2: the tokens are read back as the tree.
  have asTree : read (write d lib) = .ok (File.of d lib) := by
    simp only [read, asTokens]
    exact File.read_pieces _
  -- Step 3: the tree is read back as the document.
  simp only [load, asTree]
  exact File.document_of d lib others

/-- A compact document saved and loaded is exactly the document, with its
actual cells and positions, not merely an equivalent presentation. -/
theorem load_writeCompact (d : Document) (lib : Library) (others : List (String × CellId)) :
    load others (writeCompact d lib) = .ok d := by
  have same : read (writeCompact d lib) = read (write d lib) := by
    simp only [read, compact_tokens]
  simpa only [load, same] using load_write d lib others


/-- Any usable local name table has the same exact compact graph inverse,
independent of the algorithm that proposes the table. -/
theorem load_writeCompactWithNames (d : Document) (table : List (CellId × String))
    (good : usable table = true) (others : List (String × CellId)) :
    load others (writeCompactWithNames d table) = .ok d := by
  let file := File.withNames d d.cells.toList table
  let ps := file.pieces
  have names := File.withNames_names d d.cells.toList table good
  have asTokens : lex (writeCompactWithNames d table).toList = .ok (toks ps) := by
    rw [writeCompactWithNames, String.toList_ofList]
    exact (lex_spell _ (unindented_names ps names)).trans (congrArg Except.ok (toks_unindented ps))
  have asTree : read (writeCompactWithNames d table) = .ok file := by
    simp only [read, asTokens]
    exact File.read_pieces _
  simp only [load, asTree]
  exact File.document_withNames d _ table (List.Perm.refl _) good others

/-- The binderless compact encoding has precisely the same lossless
    graph boundary as the human-readable one. -/
theorem load_writeCompactIds (d : Document) (others : List (String × CellId)) :
    load others (writeCompactIds d) = .ok d := by
  let ps := (File.ofIds d).pieces
  have names := File.ofIds_names d
  have asTokens : lex (writeCompactIds d).toList = .ok (toks ps) := by
    rw [writeCompactIds, String.toList_ofList]
    exact (lex_spell _ (unindented_names ps names)).trans (congrArg Except.ok (toks_unindented ps))
  have asTree : read (writeCompactIds d) = .ok (File.ofIds d) := by
    simp only [read, asTokens]
    exact File.read_pieces _
  simp only [load, asTree]
  exact File.document_ofIds d others

private theorem no_null_piece (p : Piece)
    (names : ∀ s, Piece.tok (.name s) = p → nameOk s = true) : '\x00' ∉ p.chars := by
  have bad : Hex.wordChar '\x00' ≠ true := by decide
  cases p with
  | space => decide
  | line n => simp [Piece.chars]
  | tok t =>
    cases t with
    | id c => exact fun h => bad (Hex.hex_chars c _ h).1
    | blob bytes =>
      simp only [Piece.chars, Tok.chars, List.mem_cons]
      rintro (h | h | h)
      · contradiction
      · contradiction
      · exact bad (Hex.bytesChars_word bytes _ h)
    | name s =>
      have h := names s rfl
      simp only [nameOk, Bool.and_eq_true, List.all_eq_true] at h
      exact fun mem => bad (h.1.2 _ mem)
    | text s =>
      simp only [Piece.chars, Tok.chars, List.mem_cons, List.mem_append, List.mem_flatMap]
      rintro ((h | ⟨ch, _, h⟩) | h)
      · contradiction
      · unfold escapeChar at h
        repeat' split at h
        all_goals simp_all <;> subst ch <;> contradiction
      · simp at h
    | _ => decide

private theorem no_null_spell (ps : List Piece)
    (names : ∀ s, Piece.tok (.name s) ∈ ps → nameOk s = true) : '\x00' ∉ spell ps := by
  induction ps with
  | nil => simp [spell]
  | cons p ps ih =>
    have a := no_null_piece p (fun s h => names s (List.mem_cons.mpr (.inl h)))
    have b := ih (fun s h => names s (List.mem_cons.mpr (.inr h)))
    rw [spell]
    split <;> simp [a, b]

/-- Any alternate writer using the same checked name-token condition
    inherits the standard spelling's absence of raw NUL characters. -/
theorem spell_no_null (ps : List Piece)
    (names : ∀ n, Piece.tok (.name n) ∈ ps → nameOk n = true) :
    '\x00' ∉ spell ps :=
  no_null_spell ps names

/-- Sending a serialized document as NUL-terminated text never cuts off
a suffix, including for text values with embedded NUL characters. -/
theorem write_no_null (d : Document) (lib : Library) : '\x00' ∉ (write d lib).toList := by
  rw [write, String.toList_ofList]
  exact no_null_spell _ (File.of_names d lib)

/-- The compact writer also preserves embedded NUL by escaping it. -/
theorem writeCompact_no_null (d : Document) (lib : Library) : '\x00' ∉ (writeCompact d lib).toList := by
  rw [writeCompact, String.toList_ofList]
  exact no_null_spell _ (unindented_names _ (File.of_names d lib))

theorem writeCompactWithNames_no_null (d : Document) (table : List (CellId × String))
    (good : usable table = true) : '\x00' ∉ (writeCompactWithNames d table).toList := by
  rw [writeCompactWithNames, String.toList_ofList]
  exact no_null_spell _ (unindented_names _ (File.withNames_names d _ table good))

theorem writeCompactIds_no_null (d : Document) : '\x00' ∉ (writeCompactIds d).toList := by
  rw [writeCompactIds, String.toList_ofList]
  exact no_null_spell _ (unindented_names _ (File.ofIds_names d))

end Progred.GidText
