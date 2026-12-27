# Native checked typed Nat append pilot

An authoritative Lean GID module opened in the native editor can explicitly
append one ordinary structured Nat declaration at its actual module end.
This is a bounded compiler-backed authoring affordance, not parsing a text
line, not arbitrary Lean syntax authoring, and not a live browser compiler.

In the native editor, return to the whole module view and choose
**Edit → Append Nat declaration…** (Ctrl+Shift+N). The transient draft has
a semantic simple ASCII declaration name (no identifier quotes) and one
typed body: a Nat literal of 1–18 decimal digits or Nat successor of a
preceding simple declaration's actual Nat type. Click the Name/Value/
Prior Nat field buttons or use Tab/Return to move between their active
fields. Choose literal/successor explicitly. The target is a semantic name
validated by the actual checked compiler, not a guessed reference from
matching labels. Click **Append & check** or Ctrl/Cmd+Return to explicitly
authorize checking trusted Lean code (which can run compile-time code).
Escape/Cancel leaves graph, selection and history untouched.

The initial pilot requires an ordinary default Init header (no explicit
imports, namespaces, scope, custom syntax or declaration modifiers),
preceding plain ordinary declarations/theorems, ordinary whitespace at
EOF after a newline, and a clean checked module. Arbitrary contexts,
duplicate names, missing/non-Nat targets and unsupported amounts are
refused by the same native direct-Syntax API. The modal draft remains
editable with a real diagnostic on failure; no graph write or history
entry occurs. Native compilation is explicitly requested and synchronous
for this bounded pilot, not automatic on every keystroke.

On success the native host applies exactly the checked candidate's changed
and fresh cells plus the root in one ordinary Model.write transaction.
Existing folds and identities are preserved, new source metadata starts
folded, and the new actual declaration occurrence is selected. Undo and
Redo act on that one structured insertion. Save/Open uses the existing
authoritative GID document and exact source export/direct compiler path.
There is no duplicated source text stored by the draft or UI. Browser and
ordinary/snapshot documents never have the native capability; no compiler
import is added to the shared editor/browser closure.

Native acceptance uses actual placed menu/card controls and actual editor
events, followed by direct authoritative compilation. The test exercises
ordinary Return without submit, cancel, invalid numeric input, native
name collision and unknown reference rejection, actual literal and
successor views, two atomic undo/redo steps, File Save/Open and direct/stock
frontend downstream proofs. For its fixture, the actual saved output
elaborates 5 Syntax commands and 2 resolved references; existing proof
and inserted values agree. The native law suite and regular smoke/fuzz
must also remain green. Run the existing reusable authoritative native
workflow; no separate CI trigger is needed.

This is deliberately a first typed domain command using the generic graph
editor and existing modal/field primitives. A future general projection
action facility and an actual checked semantic reference picker can
extend it; the current typed semantic target field does not pretend to
provide arbitrary elaborated references or a live verifier. Decorative
imported labels remain separate from authoritative source spelling.
