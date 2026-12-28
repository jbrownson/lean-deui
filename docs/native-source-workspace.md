# Read and edit the implementation in the native editor

Launch the native editor normally, with no parameters:

```sh
make run
```

**File → Open… (Ctrl/Cmd+O)** opens an existing GID artifact at its
actual path with its existing graph identities. **File → Import…**
(Ctrl/Cmd+Shift+I) imports an ordinary `.lean` file as a new untitled
graph. Choosing the text source brings up a trust card before any source
elaboration. Choose **Trust & import source** only for code you trust;
Cancel leaves the current document and its history intact. Ordinary Open
does not silently convert a source file: if you enter a `.lean` path
there, it directs you to Import without executing the source.

**File → Open Lean workspace… (Ctrl/Cmd+Shift+O)** opens a folder choice
inside the editor. The current working directory is filled in initially,
but can be replaced by another local path. **Trust & open folder** lists
ordinary `.lean` and saved `.lean.gid` files (bounded recursive discovery;
hidden and symbolic files/directories are skipped). No source is read
or elaborated during discovery. Type a module name and select the actual
path. Rows explicitly say Import for ordinary source and Open for saved GID.
Both representations remain visible if they share a stem; there
is no hidden preference. The mixed compiler still refuses competing
source authorities for the same logical module. The chooser's **Change
folder** action can replace the session's trusted folder. Trust does
not travel with a saved graph or persist on restart.

## Ordinary source becomes an editable compiler graph

A successful import opens **complete pre-expansion Lean Syntax as an
untitled authoritative GID**, not a disposable syntax-reading snapshot
or a separate editor mode. The native worker captures source with Lean's
actual parser and elaborator, preserving every source byte, all compiler
Syntax and source positions, stable independently named graph cells, and
real same-module reference edges from per-command info trees. It uses
the selected workspace root for module identity; File Import in
the launched checkout uses that root, or the file's parent as a standalone
root outside it. The virtual source filename is absolute, so the filename
context is retained when the authoritative graph is checked.

The previous document remains visible while the cancellable **Importing**
card is shown. A fresh child process owns each trusted import. Lean's
global initializer state stays separate from ordinary editor evaluation.
The native host admits at most one running source task and one latest
queued request after cancellation; only the matching current loading
card can install a result. Escape/Cancel preserves the previous graph,
dirty state, selection and history; it stops the child where possible
and ignores a stale decode. This is process separation, **not** a security
sandbox; trusted Lean can execute compile-time code and cancelling cannot
undo code that already ran. A worker has a 60-second deadline; the reader
limits source to 1 MiB and a compact graph response to 64 MiB.

If parsing, elaboration, imports or the supported authoritative encoding
fail, the same captured parser prefix opens as a clearly labelled
**source snapshot · direct check unavailable**. The outline shows the
historical import problem. Any unread suffix stays verbatim, including
comments, Unicode and whitespace. It is not a checked compiler graph;
the source is not executed a second time for that fallback. File or
transport failure without a readable response leaves the old document
unchanged. Open the module after fixing its source/dependency issue to
capture authority. Use trusted source with imports available in the
built editor environment. This is not a project package resolver or
Lean server for unrelated toolchains.

A saved `.lean.gid` chosen in the workspace opens as the actual saved
graph with its existing path and identities, rather than reimporting
ordinary source or executing it. A saved legacy source snapshot is
also readable; it does not acquire compiler authority merely by name.

## Read, navigate, edit, check

Start with `ProjectionFields` to read projection/field laws or
`LeanData` to read the exact source-block representation. Use
**Navigate → Notebook Outline… (Ctrl/Cmd+J)** for a searchable list
of the live notebook's actual ordered occurrences. This command also
works for other notebook domains, not a separate IDE structure.
Choose a declaration to focus its actual occurrence without a full-block
selection highlight; a second visit to the same focus adds no redundant
Back entry. Select a real **Uses at import** reference and use Go to
Definition (Ctrl/Cmd+G); Go Back (Ctrl/Cmd+[) returns to the actual reference
site, then to the module. A local use is from Lean's elaboration info
trees, not a spelling guess. These are historical links, not live
refactoring results or synthesized cross-module references.

For a supported source token, Ctrl/Cmd-click its visible spelling to
focus its existing editable graph field, edit normally, then Back to
return to the declaration. **Edit → Check authoritative Lean document…** explicitly checks
the current unsaved authoritative graph directly through the real Lean
compiler without parsing exported text. This is not continuous typechecking
or arbitrary structural Lean authoring. See [authoritative graph
editing](authoritative-lean.md) for the supported token/structural subset.

To read an actual proof, focus its declaration through the Outline, then
run **Edit → Check authoritative Lean document…**. A successfully checked declaration containing
Lean `by` tactics has an additional list of genuine compiler tactic states.
Open a tactic row to inspect the local hypotheses and target before and
after execution, including solved goals and branches, or copy the bounded
state. The checker uses stored canonical source anchors and Lean's actual
saved tactic metavariable contexts, not text guesses or independently
replaying a tactic. Unavailable, ambiguous (such as repeated macro
execution), or over-budget information is omitted explicitly. This is a
read-only snapshot of a successful trusted check, not live verification:
any graph write, document replacement, or Undo/Redo invalidates it, and
external environment changes require another check. Failed elaboration
shows diagnostics, never a checked proof state. There is no proof-inspection
launch mode or persisted proof-state cache.

Ordinary definitions also have a compiler-directed reading layout for
actual parameter telescopes, let-binding values/continuations, and
indented do sequences (including real final do arguments such as
`Id.run do`). Wide signatures can stay compact; narrow views stack
the original binders and binding RHS below the actual separator. The
same graph-owned code remains editable through existing linked numeric
and identifier occurrences. Real do items, loop/if/else children,
pattern-failure branches and their same-level successful continuation
retain their true hierarchy. Comment trivia is retained, not assigned
to an invented statement. Unknown bracketed/recovered/ambiguous forms
use ordinary source; the generic Syntax/Raw projection still shows the
original graph. No launch setting or editor-wide Slim mode is needed.

To move an actual equation rather than edit its tokens, focus an ordinary
equation declaration via the Outline and choose **Edit → Swap adjacent
Lean equations…** (Ctrl/Cmd+Shift+M). The card lists adjacent actual
compiler cases; selecting one explicitly runs a cancellable trusted
check. The current graph stays visible and unchanged while checking.
The editor exchanges the two existing clause values and their source
anchors, preserving the exact whitespace gap and every untouched graph
identity. It re-parses only the changed command in its real preceding
Lean context; all other commands use stored compiler Syntax, and the
direct compiler elaborates the candidate once. If the parsed shape is
not precisely the expected permutation, or the module fails to
elaborate, nothing commits. Cancel also leaves document/history intact.
Success is one ordinary Undo/Redo step, not a fresh source import.

This is intentionally a bounded structural edit: genuine immediate
top-level equation alternatives (not nested matches), with unambiguous
whitespace between them. Comments in ambiguous inter-case trivia are
not silently moved. Order may change overlapping-pattern behavior; a
checked module is not a proof that its meaning or external dependents
are unchanged. Rebuild downstream consumers as for any source edit.

**File → Export Lean Source…** (Ctrl/Cmd+Shift+X) is available on
compiler-authoritative GID documents. Choose a new local filename ending
in `.lean`; the native dialog suggests a separate `.export.lean` file.
This exports the exact current graph source, including unsaved edits,
without resetting Save, file identity, history, selection, or the dirty
indicator. It uses the validated direct compiler graph decoder and Lean's
numeric-token extent scanner; it does not reparse or run compile-time
code, and is not a successful elaboration claim. Run **Check Lean** for
scope/semantic validation before sharing. An invalid source graph,
lexical boundary, stale request, original/active path or existing
destination is rejected; exports create fresh files only. Cancel leaves
the document and disk unchanged. Ordinary source snapshots and non-Lean
graphs cannot invoke this export. Save and Save As still save GID.

To **insert** a genuine equation, use **Edit → Insert Lean equation…**
(Ctrl/Cmd+Shift+T), select the existing case before which to insert, and
write one new `| …` clause (one line, at most 512 UTF-8 bytes). Selecting
**Insert and check** explicitly trusts Lean to check the candidate in the
real preceding scope. Existing alternatives, positions, identities, and
source bytes are retained; only the new clause and a cloned whitespace
separator receive fresh anchors. Newly added numeric tokens participate
in the ordinary typed edit path. Existing ambiguous comment gaps, new
comment trivia, multiple inserted clauses, and unreachable cases are
rejected; the draft remains available for correction. Escape cancels
without modifying the graph or history. Success is one Undo/Redo step;
normal Save/Open and exact ordinary Lean export include the new clause.

For a genuine ordinary definition or let-binding **value**, use **Edit →
Replace Lean term…** (Ctrl/Cmd+Shift+H). Choose one actual parser-owned
complete RHS, not an arbitrary line or textual offset. The draft starts
with the exact current value selected in a mono-spaced field. Replace it
with one complete term, one line (at most 512 UTF-8 bytes), and select
**Replace and check**. The old selected material is retired, new source
anchors allocated only for the accepted replacement; every unaffected
source byte, graph slot, command and cell identity stays intact. The
same asynchronous checked structural transaction protects cancellation,
scope and lexical boundaries, comments, Undo/Redo, and Save/Open.
Currently multiline values, comments inside the selected term, and
trailing-deletion ownership conflicts are refused. Compiler elaboration
must succeed for the entire module, not just the selected term.

Save As proposes the ordinary module filename with `.lean.gid`. Save
retains all graph identities; an authoritative graph cannot be saved over
ordinary `.lean` or to an ambiguous extension. Native authoritative
Save, authoritative source worker transport and trusted Check use the
same normal GID grammar, with up to twelve frequently written ID aliases
and full IDs for the remaining cells instead of discovering a name for
every compiler anchor. This is a proved exact roundtrip, not a different data
model. Other document saves and the CLI's ordinary human-readable writer
are unchanged. To share ordinary Lean source without Progred:

```sh
.lake/build/bin/progred_lean export saved.lean.gid exported.lean
```

The imported graph is untitled and unsaved until Save As; an untouched
import can be browsed without a discard prompt because the original text
remains available. An actual graph edit triggers the normal dirty guard.
The original `.lean` remains untouched. If migrating source authority
for a mixed project, resolve duplicate source forms explicitly and use
the [checked mixed-source compiler](authoritative-lean.md).

## Actual native acceptance

```sh
lake build native_source_workspace_check Progred progred
lake exe native_source_workspace_check . /tmp/progred-reader-evidence
```

The runner uses the genuine native editor model and same asynchronous
source worker bridge as Main. It drives physical marked menu/card targets,
folder and file trust, cancellation of a pending slow module, another
module choice, actual proof/reference/Back navigation, a visible token
edit in production Toolpaths, unsaved direct check, actual compiler proof
context and tactic branching in mathematical and production declarations,
failed proof edit and fresh check after exact Undo, genuine production and
mathematical equation-clause swap, cancellation and stale request, rejected
overlap and comment ambiguity, one-step Undo/Redo, exact Save/Open, rejected source overwrite, Unicode/comments and missing-import
fallback, and mixed same-stem file choices with no repeated compilation.
It records native scene packets for visual replay. The regression uses
an in-memory save host when exercising editor Save/Open; it also opens
saved real fixture GIDs from the workspace. Actual Cocoa window and
Metal behavior still require graphical macOS testing.

An optional internal benchmark compares exactly the same captured graph
with the named compact, full-ID and selective local alias transport
(no different semantics):

```sh
.lake/build/bin/native_source_workspace_check --source-transport-bench "$PWD/Progred/ProjectionFields.lean"
```

This is a verification executable argument, not an editor launch mode.
It records capture, graph conversion, exact decode, serialization/read
time and byte size. All transports must reproduce all cells and list
positions.


### Measured source opening and transport

On the isolated Linux native host, importing existing
`Progred/ProjectionFields.lean` produced 4,879 cells and 76 actual resolved
use positions. Capturing Lean took 1.014 s, encoding complete Syntax
0.320 s, converting to the anchored editable graph 1.090 s, and decoding
and verifying exact Syntax/bytes 0.505 s. The old named compact writer
took 12.234 s plus 3.508 s to read back; the full-ID writer took 1.363 s
plus 0.684 s to read the identical graph. Their payloads were 5.12 MB
and 5.44 MB respectively. The actual native source worker alone took
4.562 s and peaked at roughly 863 MiB RSS. Opening one ordinary file
through the same asynchronous host as Main acknowledged input in 1 ms,
installed the document in 8.878 s, and settled the projection in 10.278 s,
with a sampled parent peak of 1.93 GiB RSS. These are separate runs,
not a simultaneous memory budget, not Jake's Mac, and not a claim of
constant-time or live interactive Lean checking.

The ordinary source is usable without blocking on the capture, but the
large full-Syntax graph and initial view remain expensive. Improving
the compactness of source-backed compiler structures (interned names,
syntax kinds and source info) and incremental dependency-aware projection
traversal are the next performance work, rather than adding more
source-reader modes.

### Selective existing-GID aliases

A later measured corpus of four actual V2 graphs (Scrub, Completion,
Colors and ProjectionFields) has 26.5–27.0% smaller raw GID with twelve
short ordinary binders than binderless IDs, and 2.6–4.9% smaller zlib9
payloads. Names are stable ID suffixes, not frequency rank: a real graph
contrast adding a single unreferenced cell/reference changed 9,677 added
and 9,676 removed lines with rank aliases, versus one added line and no
removed lines with stable aliases. The actual Lean export stayed exact.

Two paired alternating runs on ProjectionFields measured codec medians
1272/587ms write/read and 290,646 KiB peak RSS for full IDs; 1138/424ms
and 220,860 KiB for stable aliases. Its stock GID build-source export
median was 1.231→1.116 s, 261,898→208,488 KiB; all four exported ordinary
files were byte-identical and compiled with stock Lean. Native actual File
Open host read median 591→495 ms for that module, settle 2517→2465 ms,
with unchanged ~1.15 GB peak native layout RSS. Other modules' settled
times varied modestly. Actual ordinary source import of identical
ProjectionFields source on two cloud native builds settled at median
8.220→7.462 s, with ~1.15 GB sampled parent RSS; this comparison includes
other unchanged or integrated build details and is not a controlled
elaboration-speed claim. These are cloud host measurements; this is
storage/codec efficiency, not a new graph encoding, faster Lean
elaboration, or a solution to full graph traversal/layout scaling.

Run `lake build selective_gid_check`, then `lake exe selective_gid_check
FILE.gid /tmp/selective-evidence` to compare caps and verify exact graph
identities. The ordinary readable GID writer remains unchanged.


**Read a checked type and local context.** Click an actual linked source
identifier or numeric token, then use **Check authoritative Lean
document…** (Ctrl/Cmd+Shift+K) and confirm the trusted check. The native
result can show the compiler’s actual term type and local declarations
at that occurrence. It is intentionally a bounded checked snapshot, not
an inferred type from displayed text. Unavailable or ambiguous compiler
information is labeled, and changes or Undo require rechecking.
