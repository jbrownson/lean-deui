import Progred.GidText

/-! Fixed first-profile file envelope for portable library intake.
This module measures a byte-bounded text before the existing GID lexer
and parser build tokens or a syntax tree. The ordinary GID grammar and
stable-ID decoder remain the sole semantic parser. Conservative work
and shape limits, not an OS file or whole-process RSS guarantee. -/

namespace Progred.PortableIntake

open Progred
open Progred.GidText

def maxFileBytes : Nat := 256 * 1024
def maxTokens : Nat := 16384
def maxDepth : Nat := 64
def maxAtomChars : Nat := 16384
def maxPayloadBytes : Nat := 16384
def maxNameBytes : Nat := 256
def maxBinders : Nat := 1024
def maxCells : Nat := 4096

/-- The raw bytes are capped before UTF-8 decoding. The host file reader
must separately enforce the same input cap before allocating these bytes. -/
structure BoundedInput where
  private mk ::
  bytes : ByteArray
  within : bytes.size ≤ maxFileBytes

def bound (bytes : ByteArray) : Except String BoundedInput :=
  if h : bytes.size ≤ maxFileBytes then .ok ⟨bytes,h⟩
  else .error "Portable library file byte bound exceeded"

theorem bounded_bytes (bytes : ByteArray) (input : BoundedInput)
    (h : bound bytes = .ok input) : bytes.size ≤ maxFileBytes := by
  unfold bound at h
  split at h
  · assumption
  · contradiction

private inductive EnvelopeMode where
  | between | word (length : Nat) | quoted (length : Nat) | escaped (length : Nat)
  deriving Inhabited

private structure Envelope where
  mode : EnvelopeMode := .between
  tokens : Nat := 0
  expected : List Tok := []

private def startToken (s : Envelope) : Except String Envelope := do
  unless s.tokens < maxTokens do throw "Portable library token bound exceeded"
  return {s with tokens := s.tokens+1}

/-- Use the actual lexer's punctuation/quote classification, and only
measure its boundaries. The bounded stack contains closing tokens, not
parsed values or token payloads. -/
private def markEnvelope (s : Envelope) (c : Char) : Except String Envelope := do
  let (token,mode) ← GidText.mark c
  match mode,token with
  | .text _, none =>
    let next ← startToken s
    return {next with mode := .quoted 0}
  | .between, none => return {s with mode := .between}
  | .between, some t =>
    let next ← startToken s
    match t with
    | .lbrace | .lbracket =>
      unless next.expected.length < maxDepth do throw "Portable library syntax depth exceeded"
      let closing := if t == .lbrace then Tok.rbrace else Tok.rbracket
      return {next with expected := closing :: next.expected, mode := .between}
    | .rbrace | .rbracket =>
      match next.expected with
      | end_ :: rest =>
        unless end_ == t do throw "Portable library has mismatched syntax delimiters"
        return {next with expected := rest, mode := .between}
      | [] => throw "Portable library has an unmatched closing delimiter"
    | .comma | .colon => return {next with mode := .between}
    | _ => throw "Unexpected portable library punctuation"
  | _,_ => throw "Unexpected portable library lexical boundary"

private def longer (length : Nat) : Except String Nat := do
  unless length < maxAtomChars do throw "Portable library raw token length exceeded"
  return length+1

private def step (s : Envelope) (c : Char) : Except String Envelope := do
  match s.mode with
  | .between =>
    if Hex.wordChar c then
      let next ← startToken s
      return {next with mode := .word 1}
    else markEnvelope s c
  | .word length =>
    if Hex.wordChar c then
      let n ← longer length
      return {s with mode := .word n}
    else markEnvelope s c
  | .quoted length =>
    if c == '"' then return {s with mode := .between}
    else if c == '\\' then
      let n ← longer length
      return {s with mode := .escaped n}
    else if c == '\n' then throw "Portable library quote contains a raw newline"
    else
      let n ← longer length
      return {s with mode := .quoted n}
  | .escaped length =>
    unless (GidText.unescape? c).isSome do throw "Portable library has an invalid quoted escape"
    let n ← longer length
    return {s with mode := .quoted n}

/-- Measure actual lexer token starts and balanced nesting before lexing.
The existing lexer is still authoritative, and the counted token total
is checked against its result as a second independent guard. -/
private def measure (text : String) : Except String Nat := do
  let mut state : Envelope := {}
  for c in text.toList do state ← step state c
  unless state.expected.isEmpty do throw "Portable library has an unclosed syntax delimiter"
  match state.mode with
  | .quoted _ | .escaped _ => throw "Portable library has an unclosed quote"
  | _ => return state.tokens

private def payloadWithin : Tok → Bool
  | .text s => s.utf8ByteSize ≤ maxPayloadBytes
  | .blob bytes => bytes.length ≤ maxPayloadBytes
  | .name s => s.utf8ByteSize ≤ maxNameBytes
  | _ => true

structure Loaded where
  text : String
  document : Document
  bytes : Nat
  tokens : Nat
  cells : Nat

/-- No unbound name receives a fresh identity. File.document consumes
only the actual file binders. File.read and File.document are bounded
by the independently measured lexical envelope and checked counts. -/
private def decode (input : BoundedInput) : Except String Loaded := do
  let some text := String.fromUTF8? input.bytes |
    throw "Portable library file is not valid UTF-8"
  let measured ← measure text
  let tokens ← GidText.lex text.toList
  unless tokens.length == measured && measured ≤ maxTokens do
    throw "Portable library lexical work bound mismatch"
  unless tokens.all payloadWithin do throw "Portable library token payload bound exceeded"
  let parsed ← GidText.File.read tokens
  unless parsed.binders.length ≤ maxBinders &&
      parsed.binders.all (fun p => p.1.utf8ByteSize ≤ maxNameBytes) do
    throw "Portable library binder count or name bound exceeded"
  unless parsed.cells.length ≤ maxCells do throw "Portable library cell count bound exceeded"
  let document ← parsed.document []
  unless document.cells.size ≤ maxCells do throw "Portable library materialized cell bound exceeded"
  return ⟨text,document,input.bytes.size,measured,document.cells.size⟩

def load (bytes : ByteArray) : Except String Loaded := do
  let checked ← bound bytes
  decode checked

end Progred.PortableIntake
