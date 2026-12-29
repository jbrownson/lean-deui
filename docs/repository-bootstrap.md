# Progred builds nine of its implementation modules from GID

These are repository-level self-hosting milestones, not a new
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
- [Progred/OrbitCamera.lean.gid](../Progred/OrbitCamera.lean.gid): the actual camera basis and orbit law.
- [Progred/Toolpaths.lean.gid](../Progred/Toolpaths.lean.gid): actual shared path algebra, independent rows, face equations, and proofs.
- [Progred/LeanImport.lean.gid](../Progred/LeanImport.lean.gid): the actual source reader, parser-derived projection partitioning, headings and reference import.
- [Progred/LeanBuildMain.lean.gid](../Progred/LeanBuildMain.lean.gid): the actual Stage1 graph-to-compiler-input exporter itself; see the [staged root study](../studies/progred-staged-root/README.md).
- [Progred/KindAuthoring.lean.gid](../Progred/KindAuthoring.lean.gid): actual generic editor record-kind creation, preserving existing field identities and order.
- [Progred/ProjectionStarter.lean.gid](../Progred/ProjectionStarter.lean.gid): actual graph-authored projection construction, captions and live field slots, with the original correctness theorems.

None of these modules has a tracked ordinary `.lean` twin. Open each `.lean.gid`
directly in Progred, edit the supported structured source, and save the
graph. Import is the separate operation for ordinary `.lean` text. All
usual text modules import the same module names as before. The migration
preserves their original 4,212, 11,580, 1,888, 1,430, 5,631, 10,333, 1,294, 4,250 and 5,413 source bytes exactly, and records
actual compiler reference metadata when available. The OrbitCamera and Toolpaths authorities use the stable bounded-alias writer now used by native authoritative Save. Scrub, Completion and Colors retain the exact stable transport bytes from the already-reviewed source release. Their sealed compiler Syntax
is held in ordinary referenced graph cells (the V2 encoding). The migration
from the first V1 authorities used the lossless detach-compiler command,
not a source recapture: exact original source, compiler Syntax, graph
identities and occurrence positions were independently reconstructed.
The first three product graphs retain their exact approved normalized storage bytes and identities. The staged exporter root retains its previously verified detached authority.
The repository build exporter accepts both authoritative versions through
the normal decoder; the third uses V2 and genuine typed hex tokens.

## Build and review

The developer still uses the same commands, with no extra prebuild
parameter, environment mode, generated project checkout, or system install:

    make run              # macOS with the existing native prerequisites
    lake build            # proof libraries; also works on a headless Linux host
    lake build progred_play progred_lean

The pinned Lake 4.34 module-input facet detects `.lean.gid` authority before
import-header discovery. Ordinary `.lean` modules use Lake's stock input
facet exactly. Both encodings reuse Lean's actual elaborator, kernel and
native backend. A restricted staged root from the remaining ordinary Lean
bootstrap island must pass independent stored-Syntax checking and reproduce
its own source before downstream GID builds can succeed.

All ordinary nonseed compiler GID modules use one direct stored-Syntax
path in a normal native Lake build. The current eight are Colors, Scrub,
Completion, OrbitCamera, Toolpaths, LeanImport, KindAuthoring and
ProjectionStarter. There is no generated ordinary source for these
modules. The direct frontend checks the logical module, canonical package
authority path, byte-identical GID snapshot, actual header, source-backed
tokens and compiler Syntax; it elaborates through the pinned Lean
compiler using Lake's actual ModuleSetup and emits ordinary .olean,
.ilean and C artifacts. The normal native object/link facets and ordinary
downstream imports consume those artifacts. Invalid edited Syntax
fails with the actual graph path, decoded Lean source range and owning
graph anchor when available, not serialized GID offsets.

The sole explicit exception is LeanBuildMain, the real Stage1 exporter
root: Stage0's bounded textual validator still produces only that root's
exact compiler interchange source. The verified Stage1 gate is a required
dependency before every other direct GID header/cache/compilation can
succeed. The current textual validator/driver import closure is checked
before its executable facets can be scheduled, so a premature conversion
cannot recursively fetch itself. Ordinary text modules continue to use
stock Lake. Conflicting sibling authorities (including dangling links),
wrong logical module, noncanonical paths, unsupported CLI or module-system
output, and invalid graphs fail closed; missing GIDs never reuse an old
ordinary intermediate.

The ignored direct input cache binds exact raw GID, header and canonical
whole-graph bytes in a receipt. The canonical representation is validated
by an exact root/cell roundtrip, not an ordinary source-text hash. A
format-only/alias spelling change rechecks and rebinds the raw snapshot,
but the semantic input trace and all compiler and downstream artifacts
remain reusable when the exact graph is unchanged. More general graph
metadata changes conservatively invalidate the graph trace. Missing or
corrupt receipts, raw/canonical snapshots and artifacts are repaired or
rejected; no-op builds do not re-elaborate. Semantic edits rebuild affected
module artifacts and importers. Build artifacts remain under the ignored
Lake build directory; normal make run needs no new launch flags.

To review, share, or use a regular Lean tool on one of the modules, export
to a separate path. The command refuses to overwrite an existing output.

    .lake/build/bin/progred_lean export Progred/Scrub.lean.gid /tmp/Scrub.lean

Ordinary source exports require no Progred-specific metadata or compiler.
Do not copy the export next to the graph in the source tree. For an
independent direct compiler check (no source parser), use the existing
trusted GID frontend:

    .lake/build/bin/progred_lean check Progred/Completion.lean.gid --trusted

The direct CLI check and compile use actual stored Lean Syntax, not
exported text. The generalized native route uses the same encoding and
ordinary artifact consumers. The independent parity gate checks all
eight module artifacts against explicit private stock synchronous
compilation with their actual Lake setup, replays the native object
commands and representative native links, and separately measures raw
header validation and canonical graph serialization/roundtrip. This
scoped route is limited to ordinary legacy non-LLVM modules without
extra Lean CLI arguments. It is not a claim of all Lean module-system
features or fully self-hosting the remaining textual seed. It uses a
conservative local cache, not remote cache support or a toolchain patch;
filename-dependent metaprograms remain outside the validated scope.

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
GID through the normal direct stored-Syntax Lake build. A native linked consumer of the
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

Nine real modules are a concrete first step towards making the implementation
GID-authoritative. Most of Progred and Deui remain ordinary text source.
The restricted Stage0 uses the existing canonical validation closure to
produce the actual graph-owned Stage1 exporter; its direct stored-Syntax
check and exact source self-export must pass before ordinary downstream
GID compilation. Any attempted cyclic migration should fail in Lake.
The current representation remains substantially larger than ordinary Lean
source: nine modules total 46,031 exact source bytes, compared with 10,059,474
bytes of checked graph authority (~219× raw expansion). In this repository
revision, those are nine of 150 Progred/Deui implementation modules
(46,031 of 3,159,133 actual source bytes, about 1.46% by byte count). The stable writer
reduces storage and edit churn but does not solve all graph scaling. This
is an explicit limitation, not justification to bulk-convert the rest.
Detaching sealed Syntax reduces native projection allocation without a
comparable raw payload change. Same headless native executable, two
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
The actual camera and path regression opens both repository GIDs as saved graph artifacts, not text imports. Native source-linked edits change only the camera angle denominator and the pure path direction tolerance. The test saves separate edited GIDs, checks exact stable IDs and direct compiler elaboration, then temporarily builds them into ordinary native linked consumers. Readable one-line graph and ordinary-source diffs are verified independently. The camera sign change at yaw 360 and the pure near-unit predicate establish actual changed native behavior without any machine-control execution. Undo/Redo, restoration, ordinary mixed imports and proofs are checked; these disposable edits aren't part of the shipped implementations.

The source reader itself is now the next checked authority, outside both fourteen-module stage0/stage1 validation closures. Its exact 10,333 source bytes become 2,176,441 bytes of V2 stable transport (17 commands, 2,594 anchors). Existing six graph blobs are unchanged. The scoped native acceptance opens the actual saved reader, changes the fallback summary limit from 72 to 40 through its linked source field, independently checks stored Syntax, verifies Undo/Redo and Save As, and tests downstream ordinary and directly compiled imports plus the actual native linked fallback behavior. A format-only graph edit leaves compiled consumers unchanged. The temporary behavioral edit is restored; the repository still defaults to 72.

    .lake/build/bin/native_source_workspace_check --leanimport-only "$PWD" "$PWD/.lake/leanimport-physical"
    python3 tests/repository_leanimport_bootstrap_test.py \
      --physical .lake/leanimport-physical --out .lake/leanimport-build-evidence

On the cloud headless native host, normal File Open read this 2.18 MB saved
graph in 318 ms and settled its actual projection in 1.39 s (2,648 cells).
This measures the native headless editor route, not Mac display latency.
The complete native/Lean incremental target re-exported a format-only edit
in 0.843 s with no selected downstream artifact change; the actual
body edit and rebuild took 14.113 s including native link, restoration
14.001 s, no-op 0.424 s. The native fallback observation and ordinary
`#guard` are executable checks (the parser-tree traversal is partial);
the byte-preservation law `LeanData.checked_bytes` is independently
kernel-checked and depends on no axioms. No actual source edit ships.


### The actual graph authoring implementation becomes graph-owned

The two new authorities are a cohesive second milestone: creating a
reusable record kind and installing its graph-defined projection. Their
unmodified compiler Syntax was captured by the actual pinned compiler,
detached without changing graph/source identities, and saved using the
stable bounded-alias writer. The native source-only capture gate on
[commit 59dad44b](https://github.com/jbrownson/lean-deui/commit/59dad44b72bae7364bfd80ac063a97f996d388e9),
[run 52424570019](https://github.com/jbrownson/lean-deui/actions/runs/52424570019),
validated exactly 4,250 and 5,413 source bytes, 771,685 and 1,184,204 GID
bytes. No ordinary source twin or edited behavior ships. The former
seven graph authorities are unchanged, and the new modules are outside
the small staged exporter validator closure.

The actual native editor opened each saved authority, checked exact
graph identity, edited real compiler-backed source, checked stored
Syntax, performed exact Undo/Redo and Save As/Open, and rechecked the
saved graph. One temporary edit changed the record eligibility numeral,
the other replaced the checked caption expression with a different
separator. Independent ordinary and direct checked downstream consumers,
actual linked native behavior, and actual non-code notebook authoring
and library export were tested. Only the two pristine original GID files
were retrieved from the successful capture job. The deliberately changed
eligibility and caption are not product changes.

The capture job built the existing native text implementation in 245.89s,
then switched both sole authorities in 0.670s (already-warm build), with
0.378s no-op and 0.671s format-only rebuilds and no selected artifact
changes. The real saved graph Open and scene settled in 413ms (KindAuthoring) and
584ms (ProjectionStarter). The complete Open/edit/check/Undo/Redo/Save/Open
sequence took 17.481s; edited linked rebuild took 61.995s, restoring the original
text baseline took 61.707s. These are one hosted Linux headless run's
timings, not a desktop frame benchmark. The new permanent regression
starts from the tracked GID authorities rather than recapturing source:

    lake build native_source_workspace_check progred_play progred_lean
    .lake/build/bin/native_source_workspace_check --authoring-authorities-only "$PWD" "$PWD/.lake/authoring-physical"
    python3 tests/repository_authoring_bootstrap_test.py --physical "$PWD/.lake/authoring-physical" --out "$PWD/.lake/authoring-build-evidence"

As with other repository mutation checks, use a disposable checkout.
The regression uses the native-saved edits only temporarily, verifies
the graph, exported text, direct and stock imports, proof libraries and
native linked result, and restores the original GID files. This is a CI
test, not a new step of ordinary builds, and it does not recapture the
implementation. The remaining editor and compiler bootstrap work is
still substantial.

### Isolated generalized direct compiler acceptance

The isolated `dot/general-direct-gid` candidate first runs the exact native
compiler route on all eight current nonseed GID modules, comparing each
actual Lake artifact against independent ordinary stock and direct-repeat
artifacts. Only on success do the four unchanged native product gates fan
out (Linux authoritative, Mac, CAD/CAM and build scaling). Full parity
also requests the public Lake `c.o.export` facet explicitly for every
module, and checks linked products, corruption and incremental behavior.
The early evidence artifact contains the commit, hashes and timings only;
no raw authority, exported source or native binary is uploaded. The
compiler-only gate may be exercised in a disposable checkout with:

    python3 tests/repository_direct_parity.py --compiler-only --out "$PWD/.lake/build/direct-early-parity"

Actual pass/timing evidence is required before promoting a candidate.
