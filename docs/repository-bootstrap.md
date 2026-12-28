# Progred builds three of its implementation modules from GID

This is the first repository-level self-hosting milestone, not a new
example or a claim that the whole editor is self-hosted. The tracked source
of these modules is now the actual editable compiler graph:

- [Progred/Scrub.lean.gid](../Progred/Scrub.lean.gid): the numeric gesture
  implementation called by the editor's real pointer/drag path.
- [Progred/Completion.lean.gid](../Progred/Completion.lean.gid): the actual
  type-directed completion and incremental compiler-context cache, including
  its correctness theorems.
- [Progred/Colors.lean.gid](../Progred/Colors.lean.gid): the actual editor
  palette, including the same paper color consumed by native screen draws.
  All 40 genuine hexadecimal numeric tokens are source-backed editable
  fields; the original 37 identifier tokens remain editable as well.

None of these modules has a tracked ordinary `.lean` twin. Open each `.lean.gid`
directly in Progred, edit the supported structured source, and save the
graph. Import is the separate operation for ordinary `.lean` text. All
usual text modules import the same module names as before. The migration
preserves their original 4,212, 11,580 and 1,888 source bytes exactly, and records
actual compiler reference metadata when available. The checked-in files use the same
stable-ID GID writer as native authoritative Save. Their sealed compiler Syntax
is held in ordinary referenced graph cells (the V2 encoding). The migration
from the first V1 authorities used the lossless detach-compiler command,
not a source recapture: exact original source, compiler Syntax, graph
identities and occurrence positions were independently reconstructed.
The first two graphs retain their exact existing IDs, stored values and
exported source bytes. Their earlier text transport was normalized once to
the compact selective writer used by ordinary native Save; that format-only
change did not recapture or change the graph.
The repository build exporter accepts both authoritative versions through
the normal decoder; the third uses V2 and genuine typed hex tokens.

## Build and review

The developer still uses the same commands, with no extra prebuild
parameter, environment mode, generated project checkout, or system install:

    make run              # macOS with the existing native prerequisites
    lake build            # proof libraries; also works on a headless Linux host
    lake build progred_play progred_lean

The pinned Lake 4.34 module-input facet detects `.lean.gid` authority before
import-header discovery. It builds the small native graph exporter from
the ordinary Lean bootstrap island. It decodes the same checked compiler
encoding as the editor, verifies the stored logical module name, and
nonexecutingly validates authored numeric token boundaries using Lean's
actual lexer before producing exact text into the ignored `.lake/build/gid-source/Progred/`
directory. The generated source is a *compiler interchange intermediate*,
not an editable or independent source of truth. Never modify it; the
build traces the raw graph and exporter and records an integrity receipt.
If that intermediate or its receipt is stale, missing, or manually altered,
it regenerates automatically. Conflicting sibling `.lean` / `.lean.gid`
files, invalid graphs and wrong module names fail before elaboration. A
missing graph is never replaced by an old generated source.

Lake then uses its normal import discovery, compiler, proof, C, object and
link facets. Ordinary `.lean` modules use Lake's stock input facet exactly.
A no-op build does not re-export or recompile; a GID-format-only edit
re-exports the unchanged source without re-elaborating the module. An
edit that changes the source rebuilds the module and affected importers.
Generated files, receipts and compiled artifacts all live under Lake's
ignored build directory, and `lake clean` removes them.

To review, share, or use a regular Lean tool on one of the modules, export
to a separate path. The command refuses to overwrite an existing output.

    .lake/build/bin/progred_lean export Progred/Scrub.lean.gid /tmp/Scrub.lean

Ordinary source exports require no Progred-specific metadata or compiler.
Do not copy the export next to the graph in the source tree. For an
independent direct compiler check (no source parser), use the existing
trusted GID frontend:

    .lake/build/bin/progred_lean check Progred/Completion.lean.gid --trusted

These are deliberately different compiler routes. The CLI direct check
and compile use the actual stored Lean Syntax, without parsing exported
text; today's full Lake native build uses the exact text interchange so it
gets stock .ilean, IR, generated C and native linking. The regression
independently verifies both routes and downstream imports. This milestone
does **not** claim a complete parser-free Lake compiler or support filename-
dependent metaprograms via the generated-source route. The converted
modules do not depend on their physical source path. More general direct
native compilation needs the actual Lake ModuleSetup/import options and
all the ordinary compiler artifact facets, not just a checked .olean.

## Acceptance and next migration steps

In a disposable checkout after a native build, run:

    python3 tests/repository_gid_bootstrap_test.py --out .lake/bootstrap-evidence

The check uses the actual native editor to open the repository's Scrub
graph, selects its live numeric source field, types 16 instead of 9,
and saves the edited graph to evidence. It verifies exact single-field
identity, undo/redo, clean source export and a readable source diff. It
temporarily replaces the graph (never creates a lasting tracked text
twin), checks ordinary Lean and direct GID imports plus a native linked
consumer with the changed gesture threshold, validates dependency
invalidation, then restores the original graph and all affected build
products. Stale intermediate and rejected authority controls are included.
CI also runs the ordinary native build and existing compiler/editor laws.

The new actual palette check uses the saved result of the full native
workspace regression (the editor really selects and changes the paper
lexeme from `0xFCFBF8` to `0X00A0B0`, checks it directly, verifies exact
Undo/Redo and saves the edited graph). It temporarily compiles that saved
GID through the normal stock Lake build. A native linked consumer of the
actual palette and screen wire format observes only the intended
background change; another ordinary Lean module proves the value via
both compiler routes. The original graph and all other tracked graph
identities are restored; a format-only graph edit, invalid contextual
numeric token boundary, and stale/competing authority controls are
independent checks.

    lake build native_source_workspace_check
    .lake/build/bin/native_source_workspace_check "$PWD" "$PWD/.lake/physical"
    python3 tests/repository_colors_bootstrap_test.py \
      --edited-gid .lake/physical/Colors-typed.lean.gid \
      --invalid-boundary .lake/physical/NumericMath-invalid-boundary.lean.gid \
      --out .lake/palette-evidence

Three real modules are a small first step towards making the implementation
GID-authoritative. Most of Progred and Deui remain ordinary text source,
including the graph decoder/exporter bootstrap closure itself. The actual
text compiler must be able to build that closure without a circular need
for the GID exporter; any attempted cyclic migration should fail in Lake.
The current serialization is substantially larger than ordinary Lean
source: the three source modules total 17,680 bytes, versus 5,706,888 bytes
of current compiler-graph representation (about 323× raw expansion).
Colors alone is 548,749 bytes versus 1,888 source bytes. This is an
explicit scaling limitation, not justification to bulk-convert the rest. Detaching sealed Syntax into
ordinary referenced definitions reduces native projection allocation
but barely changes raw payload size. Same headless native executable, two
opens of each actual document on a cloud CPU: Scrub 4.60 → 2.70 s, sampled
peak RSS ~0.97 → 0.78 GiB; Completion 14.05 → 7.26 s, peak ~1.63 → 1.05
GiB. This is editor replay timing, not physical Mac UI latency. The
metadata-only V1-to-V2 migration regenerated identical source bytes
without changing compiled module, importer, C or native executable
artifacts. Scaling to the entire source tree still needs a much smaller
compiler representation, further editor/layout work and general structural
editing rather than bulk-converting every file immediately. The path toward
broader bootstrap is (1) compact graph representation and complete
structural editing, (2) migrate additional modules outside the decoder's
bootstrap closure with real native/editor and proof checks, then (3)
stage a small trusted compiler/exporter bootstrap to remove that remaining
source cycle. The current browser donor is unchanged.

### Stable source transport

The authoritative Save path now uses the bounded, deterministic selective
GID writer. The existing Scrub and Completion authorities are normalized
once in a separate transport-only commit so their next actual edit remains
a local Git diff rather than rewriting the entire file. Their complete
graph, source anchor and cell identities, compiler Syntax and exact
exported Lean bytes are unchanged. The conversion reduces Scrub's raw
GID from 1,406,445 to 1,030,519 bytes, and Completion's from 3,751,694
to 2,758,788 bytes. The normal Lake build regenerates their source
intermediates but does not rebuild unchanged downstream artifacts.
The new Colors authority starts in this stable representation; ordinary
non-authoritative graph saving continues to use its existing format.
