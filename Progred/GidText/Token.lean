import Progred.GidText.Hex

/-!
GID text, first step: characters and tokens. A file's characters are read
as tokens: brackets, a colon, a comma, quoted text, a blob `0x…`, a cell's
id of 32 hex digits, or any other bare word, a name. Tokens are written as
characters with the spaces and new lines between them.

`lex_spell` is the law: what's written reads back as the tokens it was
written from.
-/

namespace Progred.GidText

open Progred Hex

inductive Tok where
  | lbrace | rbrace | lbracket | rbracket | colon | comma
  /-- Quoted text, as the text it stands for. -/
  | text (s : String)
  /-- A blob, `0x` and its bytes' digits. -/
  | blob (bytes : List UInt8)
  /-- A cell's id, its 32 hex digits. -/
  | id (c : CellId)
  /-- Any other bare word: a name for a cell. -/
  | name (s : String)
  deriving DecidableEq, Inhabited

/-! ## Writing -/

/-- A character of a text as it's written between quotes: a quote, a
backslash, a new line, a tab and NUL each after a backslash, any other as it
is. -/
def escapeChar (c : Char) : List Char :=
  if c = '"' then ['\\', '"']
  else if c = '\\' then ['\\', '\\']
  else if c = '\n' then ['\\', 'n']
  else if c = '\t' then ['\\', 't']
  else if c = '\x00' then ['\\', '0']
  else [c]

/-- A token's characters. -/
def Tok.chars : Tok → List Char
  | .lbrace => ['{']
  | .rbrace => ['}']
  | .lbracket => ['[']
  | .rbracket => [']']
  | .colon => [':']
  | .comma => [',']
  | .text s => '"' :: s.toList.flatMap escapeChar ++ ['"']
  | .blob bytes => '0' :: 'x' :: bytesChars bytes
  | .id c => c.hex.toList
  | .name s => s.toList

/-- Whether a token is written as a bare word: two of these side by side
would read as one. -/
def Tok.wordy : Tok → Bool
  | .blob _ | .id _ | .name _ => true
  | _ => false

/-- A piece of a file as it's written: a token, a space, or a new line and
the indent of the line it starts. -/
inductive Piece where
  | tok (t : Tok)
  | space
  | line (indent : Nat)

def Piece.chars : Piece → List Char
  | .tok t => t.chars
  | .space => [' ']
  | .line indent => '\n' :: List.replicate indent ' '

def Piece.wordy : Piece → Bool
  | .tok t => t.wordy
  | _ => false

/-- The tokens among pieces. -/
def toks : List Piece → List Tok
  | [] => []
  | .tok t :: rest => t :: toks rest
  | _ :: rest => toks rest

/-- Pieces written out, one after another. Two bare words are never left
side by side: a space goes between them. -/
def spell : List Piece → List Char
  | [] => []
  | p :: rest => p.chars ++ (if p.wordy && (rest.head?.any (·.wordy)) then [' '] else []) ++ spell rest

/-- Stack-safe spelling: append each piece and its exact word separator to
the reverse accumulator, then reverse once. The specification above is
unchanged and the theorem below identifies the two byte-for-byte. -/
def spellFast.go : List Piece → List Char → List Char
  | [], acc => acc.reverse
  | p :: rest, acc =>
    let chunk := p.chars ++ (if p.wordy && (rest.head?.any (·.wordy)) then [' '] else [])
    go rest (List.reverseAux chunk acc)

def spellFast (ps : List Piece) : List Char := spellFast.go ps []

private theorem spellFast_go_eq (ps : List Piece) (acc : List Char) :
    spellFast.go ps acc = acc.reverse ++ spell ps := by
  induction ps generalizing acc with
  | nil => simp [spellFast.go, spell]
  | cons p rest ih =>
    rw [spellFast.go, ih]
    simp [List.reverseAux_eq, List.append_assoc, spell]

theorem spellFast_eq (ps : List Piece) : spellFast ps = spell ps := by
  simp [spellFast, spellFast_go_eq]

/-- Use the proved stack-safe algorithm in compiled code, retaining the original
specification for kernel reduction and existing proofs. -/
@[csimp] theorem spell_eq_spellFast : @spell = @spellFast :=
  funext (fun ps => (spellFast_eq ps).symm)

/-! ## Reading -/

/-- The character a backslash and this one stand for, in a text. -/
def unescape? (c : Char) : Option Char :=
  if c = '"' then some '"'
  else if c = '\\' then some '\\'
  else if c = 'n' then some '\n'
  else if c = 't' then some '\t'
  else if c = '0' then some '\x00'
  else none

/-- A bare word as a token: a blob if it starts `0x`, a cell's id if it's
32 hex digits, else a name. -/
def word (cs : List Char) : Except String Tok :=
  if cs.take 2 = ['0', 'x'] then
    match bytes? (cs.drop 2) with
    | some bytes => .ok (.blob bytes)
    | none => .error s!"a blob is 0x and an even number of hex digits, not {String.ofList cs}"
  else
    match CellId.ofHex? (String.ofList cs) with
    | some c => .ok (.id c)
    | none => .ok (.name (String.ofList cs))

/-- Where the reader is: between tokens, in a bare word, in a text, or
just past a backslash in a text; with the characters of the word or the
text so far, last first. -/
inductive Mode where
  | between
  | word (sofar : List Char)
  | text (sofar : List Char)
  | escape (sofar : List Char)

/-- What a character that isn't part of a word does, between tokens: a
space does nothing, a quote opens a text, and a bracket, a colon or a comma
is a token. -/
def mark (c : Char) : Except String (Option Tok × Mode) :=
  if c.isWhitespace then .ok (none, .between)
  else if c = '"' then .ok (none, .text [])
  else if c = '{' then .ok (some .lbrace, .between)
  else if c = '}' then .ok (some .rbrace, .between)
  else if c = '[' then .ok (some .lbracket, .between)
  else if c = ']' then .ok (some .rbracket, .between)
  else if c = ':' then .ok (some .colon, .between)
  else if c = ',' then .ok (some .comma, .between)
  else .error s!"'{c}' isn't part of a document"

/-- The tokens of characters, read one character at a time: each step
takes the first character and goes on with the rest, so it ends. `out` is
the tokens read so far, last first. -/
def scan : Mode → List Tok → List Char → Except String (List Tok)
  | .between, out, [] => .ok out.reverse
  | .between, out, c :: cs =>
    if wordChar c then scan (.word [c]) out cs
    else (mark c).bind fun (t?, mode) => scan mode (t?.toList ++ out) cs
  | .word sofar, out, [] => (word sofar.reverse).map fun w => (w :: out).reverse
  | .word sofar, out, c :: cs =>
    if wordChar c then scan (.word (c :: sofar)) out cs
    else (word sofar.reverse).bind fun w => (mark c).bind fun (t?, mode) => scan mode (t?.toList ++ w :: out) cs
  | .text _, _, [] => .error "a text has no closing quote"
  | .text sofar, out, c :: cs =>
    if c = '"' then scan .between (.text (String.ofList sofar.reverse) :: out) cs
    else if c = '\\' then scan (.escape sofar) out cs
    else if c = '\n' then .error "a text can't hold a new line: it's written \\n"
    else scan (.text (c :: sofar)) out cs
  | .escape _, _, [] => .error "a text has no closing quote"
  | .escape sofar, out, c :: cs =>
    match unescape? c with
    | some d => scan (.text (d :: sofar)) out cs
    | none => .error s!"after a backslash comes one of \" \\ n t 0, not '{c}'"

/-- The tokens of a file's characters. -/
def lex (cs : List Char) : Except String (List Tok) := scan .between [] cs

/-- Whether a name is one a file can hold: it has a character, each is one
a word is made of, and as a bare word it reads as a name, so not as a blob
or a cell's id. -/
def nameOk (n : String) : Bool :=
  !n.toList.isEmpty && n.toList.all wordChar &&
    match word n.toList with
    | .ok (.name _) => true
    | _ => false

/-! ## What's written reads back

Each lemma follows the reader through one kind of piece; `lex_spell` puts
them together, one piece at a time. -/

/-- Spaces between tokens are passed over. -/
theorem scan_spaces (n : Nat) (out : List Tok) (cs : List Char) :
    scan .between out (List.replicate n ' ' ++ cs) = scan .between out cs := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show scan .between out (' ' :: (List.replicate n ' ' ++ cs)) = _
    rw [scan, ite_eq_right (by decide)]
    exact ih

/-- In a word, the reader takes characters a word is made of onto what it
has. -/
theorem scan_word_run (w : List Char) (h : ∀ ch ∈ w, wordChar ch = true) (sofar : List Char) (out : List Tok)
    (cs : List Char) : scan (.word sofar) out (w ++ cs) = scan (.word (w.reverse ++ sofar)) out cs := by
  induction w generalizing sofar with
  | nil => rfl
  | cons c w ih =>
    show scan (.word sofar) out (c :: (w ++ cs)) = _
    rw [scan, ite_eq_left (h c (List.mem_cons_self ..)), ih (fun ch hc => h ch (List.mem_cons_of_mem _ hc))]
    simp

/-- A word ends where a character that isn't part of one comes: the word
is a token, and the reader is between tokens again, at that character. -/
theorem scan_word_end (sofar : List Char) (out : List Tok) (c : Char) (cs : List Char) (h : wordChar c = false) :
    scan (.word sofar) out (c :: cs) = (word sofar.reverse).bind fun w => scan .between (w :: out) (c :: cs) := by
  rw [scan, ite_eq_right (by simp [h])]
  congr 1
  funext w
  rw [scan, ite_eq_right (by simp [h])]

/-- **A bare word, written, reads back as its token**, whatever comes
after it that isn't part of a word. -/
theorem scan_word (w : List Char) (t : Tok) (some_ : w ≠ []) (chars : ∀ ch ∈ w, wordChar ch = true)
    (reads : word w = .ok t) (out : List Tok) (cs : List Char) (stops : ∀ c ∈ cs.head?, wordChar c = false) :
    scan .between out (w ++ cs) = scan .between (t :: out) cs := by
  obtain ⟨c, w, rfl⟩ := List.exists_cons_of_ne_nil some_
  show scan .between out (c :: (w ++ cs)) = _
  rw [scan, ite_eq_left (chars c (List.mem_cons_self ..)),
    scan_word_run w (fun ch hc => chars ch (List.mem_cons_of_mem _ hc))]
  have whole : (w.reverse ++ [c]).reverse = c :: w := by simp
  cases cs with
  | nil => simp only [scan, whole, reads]; rfl
  | cons d cs => rw [scan_word_end _ _ _ _ (stops d rfl), whole, reads]; rfl

/-- **A text, written between quotes, reads back as the text.** The reader
is past the opening quote, with `sofar` read of the text already. -/
theorem scan_text (s : List Char) (sofar : List Char) (out : List Tok) (cs : List Char) :
    scan (.text sofar) out (s.flatMap escapeChar ++ '"' :: cs) =
      scan .between (.text (String.ofList (sofar.reverse ++ s)) :: out) cs := by
  induction s generalizing sofar with
  | nil => simp [scan]
  | cons c s ih =>
    have next : ∀ d, sofar.reverse ++ d :: s = (d :: sofar).reverse ++ s := by intro d; simp
    rw [List.flatMap_cons, List.append_assoc]
    by_cases q : c = '"'
    · subst q
      show scan (.text sofar) out ('\\' :: '"' :: _) = _
      rw [scan, ite_eq_right (by decide), ite_eq_left rfl, scan, next]
      exact ih _
    by_cases b : c = '\\'
    · subst b
      show scan (.text sofar) out ('\\' :: '\\' :: _) = _
      rw [scan, ite_eq_right (by decide), ite_eq_left rfl, scan, next]
      exact ih _
    by_cases n : c = '\n'
    · subst n
      show scan (.text sofar) out ('\\' :: 'n' :: _) = _
      rw [scan, ite_eq_right (by decide), ite_eq_left rfl, scan, next]
      exact ih _
    by_cases t : c = '\t'
    · subst t
      show scan (.text sofar) out ('\\' :: 't' :: _) = _
      rw [scan, ite_eq_right (by decide), ite_eq_left rfl, scan, next]
      exact ih _
    by_cases z : c = '\x00'
    · subst z
      show scan (.text sofar) out ('\\' :: '0' :: _) = _
      rw [scan, ite_eq_right (by decide), ite_eq_left rfl, scan, next]
      exact ih _
    · have plain : escapeChar c = [c] := by simp [escapeChar, q, b, n, t, z]
      rw [plain]
      show scan (.text sofar) out (c :: _) = _
      rw [scan, ite_eq_right q, ite_eq_right b, ite_eq_right n, next]
      exact ih _

/-- A blob's word reads back as the blob. -/
theorem word_blob (bytes : List UInt8) : word ('0' :: 'x' :: bytesChars bytes) = .ok (.blob bytes) := by
  simp [word, bytes?_bytesChars]

/-- A cell's id reads back as the id. -/
theorem word_id (c : CellId) : word c.hex.toList = .ok (.id c) := by
  have not0x : c.hex.toList.take 2 ≠ ['0', 'x'] := by
    intro h
    have : 'x' ∈ c.hex.toList := List.mem_of_mem_take (by rw [h]; simp)
    exact (hex_chars c 'x' this).2 rfl
  simp [word, not0x, String.ofList_toList, ofHex?_hex]

/-- A name a file can hold reads back as the name. -/
theorem word_name (n : String) (h : nameOk n = true) : word n.toList = .ok (.name n) := by
  simp only [nameOk, Bool.and_eq_true] at h
  have reads := h.2
  by_cases x : n.toList.take 2 = ['0', 'x']
  · simp only [word, x, ↓reduceIte] at reads
    cases hb : bytes? (n.toList.drop 2) <;> simp [hb] at reads
  · cases hc : CellId.ofHex? n with
    | some c => simp [word, x, hc] at reads
    | none => simp [word, x, hc]

/-- **A token written as a bare word is made of a word's characters, and
reads back as itself.** -/
theorem Tok.reads (t : Tok) (wordy : t.wordy = true) (ok : ∀ n, t = .name n → nameOk n = true) :
    t.chars ≠ [] ∧ (∀ ch ∈ t.chars, wordChar ch = true) ∧ word t.chars = .ok t := by
  cases t with
  | blob bytes =>
    refine ⟨by simp [Tok.chars], ?_, word_blob bytes⟩
    intro ch h
    simp only [Tok.chars, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · decide
    · decide
    · exact bytesChars_word bytes ch h
  | id c =>
    refine ⟨?_, fun ch h => (hex_chars c ch h).1, word_id c⟩
    intro h
    have := hex_length c
    simp [Tok.chars] at h
    simp [h] at this
  | name n =>
    have h := ok n rfl
    refine ⟨?_, ?_, word_name n h⟩
    · simp only [nameOk, Bool.and_eq_true] at h
      simpa [Tok.chars] using h.1.1
    · simp only [nameOk, Bool.and_eq_true, List.all_eq_true] at h
      exact h.1.2
  | _ => simp [Tok.wordy] at wordy

/-- What's written after a bare word doesn't start with a character a word
is made of: a space is put between two words, and nothing else starts with
one. -/
theorem spell_stops (p : Piece) (rest : List Piece) (wordy : p.wordy = true) :
    ∀ c ∈ ((if p.wordy && (rest.head?.any (·.wordy)) then [' '] else []) ++ spell rest).head?, wordChar c = false := by
  intro c h
  cases rest with
  | nil => simp [spell] at h
  | cons q rest =>
    by_cases qw : q.wordy = true
    · simp [wordy, qw] at h
      subst h
      decide
    · simp only [wordy, List.head?_cons, Option.any_some, qw, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        List.nil_append] at h
      cases q with
      | space => simp [spell, Piece.chars] at h; subst h; decide
      | line n => simp [spell, Piece.chars] at h; subst h; decide
      | tok t =>
        cases t <;> first
          | (simp [Piece.wordy, Tok.wordy] at qw; done)
          | (simp [spell, Piece.chars, Tok.chars] at h; subst h; decide)

/-- **What's written reads back as the tokens it was written from**, onto
whatever was read before: for any pieces whose names are ones a file can
hold. -/
theorem scan_spell (ps : List Piece) (ok : ∀ n, Piece.tok (.name n) ∈ ps → nameOk n = true) (out : List Tok) :
    scan .between out (spell ps) = .ok (out.reverse ++ toks ps) := by
  induction ps generalizing out with
  | nil => simp [spell, scan, toks]
  | cons p rest ih =>
    have ih := fun out => ih (fun n h => ok n (List.mem_cons_of_mem _ h)) out
    by_cases wordy : p.wordy = true
    · -- A bare word: read whole, then on from what's after it.
      obtain ⟨t, rfl⟩ : ∃ t, p = .tok t := by cases p <;> simp [Piece.wordy] at wordy ⊢
      obtain ⟨some_, chars, reads⟩ := t.reads wordy (fun n h => ok n (by rw [h]; exact List.mem_cons_self ..))
      rw [spell, List.append_assoc, show (Piece.tok t).chars = t.chars from rfl,
        scan_word t.chars t some_ chars reads out _ (spell_stops _ rest wordy)]
      have gap : scan .between (t :: out)
          ((if (Piece.tok t).wordy && (rest.head?.any (·.wordy)) then [' '] else []) ++ spell rest) =
            scan .between (t :: out) (spell rest) := by
        split
        · exact scan_spaces 1 _ _
        · rfl
      rw [gap, ih]
      simp [toks]
    · -- Anything else: one piece, then on.
      have gap : (if p.wordy && (rest.head?.any (·.wordy)) then [' '] else []) = ([] : List Char) := by simp [wordy]
      rw [spell, gap, List.append_nil]
      cases p with
      | space => exact (scan_spaces 1 out (spell rest)).trans (by rw [ih]; rfl)
      | line n =>
        show scan .between out ('\n' :: (List.replicate n ' ' ++ spell rest)) = _
        rw [scan, ite_eq_right (by decide)]
        show scan .between out (List.replicate n ' ' ++ spell rest) = _
        rw [scan_spaces, ih]
        rfl
      | tok t =>
        cases t with
        | text s =>
          simp only [Piece.chars, Tok.chars, List.cons_append, List.append_assoc, List.nil_append]
          rw [scan, ite_eq_right (by decide)]
          show scan (.text []) out (s.toList.flatMap escapeChar ++ '"' :: spell rest) = _
          rw [scan_text, ih]
          simp [toks, String.ofList_toList]
        | blob _ | id _ | name _ => simp [Piece.wordy, Tok.wordy] at wordy
        | _ =>
          simp only [Piece.chars, Tok.chars, List.cons_append, List.nil_append]
          rw [scan, ite_eq_right (by decide)]
          simp only [mark, Char.reduceIsWhitespace, Bool.false_eq_true, ↓reduceIte, Char.reduceEq, Except.bind,
            Option.toList, List.cons_append, List.nil_append]
          rw [ih]
          simp [toks]

/-- **What's written reads back as the tokens it was written from.** -/
theorem lex_spell (ps : List Piece) (ok : ∀ n, Piece.tok (.name n) ∈ ps → nameOk n = true) :
    lex (spell ps) = .ok (toks ps) := by
  simpa [lex] using scan_spell ps ok []

end Progred.GidText
