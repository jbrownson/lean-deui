# Slim source-reader disclosure study

An isolated native test of a genuine structured source projection, not a mock-up.
It stages the exact pinned native snapshot b2d57a231374e3ef46d95fdec2f590a9498fc3c4
and applies twelve reviewed, single-occurrence source transforms whose old and new
Git blob hashes are checked before writing. No active production source is changed.

## What this tests
- Read-only layout disclosure is a generic graph projection primitive. It can hide
  derived presentation, never projected stored fields. A field-containing body
  remains visible regardless of the fold state. Existing projection field visibility
  is still proved and checked for axioms.
- The actual imported Toolpaths Lean source has theorem signatures and proof boundaries
  derived from parser syntax, with two independent byte-recombination laws.
  Explicit/implicit binder groups remain ordered; the conclusion is separated from
  binders when safely recognized. Comments and unfamiliar structures use the
  conservative exact-source projection.
- Actual proof body folding with pointer disclosure and Ctrl-Up/Ctrl-Down. The
  metadata and source reference parts are still selectable; selecting a declaration
  name does not reopen its proof. The real native graph input/selection, fold
  state, undo, serialized GID, source export, and navigation are checked.
- A real Lean import/elaboration and exact 4,787-byte source round-trip, real
  source-reader scene evidence at 500 and 1,000 pixels, and existing smoke and
  800-step odd-squares fuzz regression.

Proof bodies default to visible: no unreviewed default-collapse policy is introduced.
The fold uses the existing owner-occurrence state, not a fabricated proof identity.
It makes no claim to expose elaborated local scope, tactic goals, term-reference
semantics or proof correctness after graph edits. Source remains editable through
its existing stored graph parts, and the proof disclosure is purely a presentation
choice. The matching browser regression map belongs in the subsequent integrated
Wasm test, not this pinned native study.
