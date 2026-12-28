# Keep the built-in projection library outside the compiler seed

The actual staged-root `ModuleSetup` audit on 7c3a96 showed 15 ordinary
implementation imports / 272,175 source bytes. The only direct import of
`Progred.Builtin` (35,234 bytes) was from `LeanSyntax`, and its only uses
inside that closure were three source-authoring functions: `makeDocument`
(source capture labels), `blockDefinitions` (initial projection fields),
and `writeGid` (named presentation writer). None is needed to parse or
validate an already-authored compiler GID.

Move all three unchanged functions, under their original namespaces, into
existing `LeanAuthoritative.Capture`. `LeanSyntax` now imports the canonical
`LeanData` schema directly. Real authoring clients requiring the built-in
library (`LeanCompilerStore`, `LeanSidecar`) import it explicitly. Existing
capture and writer clients import Capture, or the ordinary `Progred`
aggregate. All graph IDs, source anchors, exact spelling, sealed Syntax,
contextual identifier/numeric checks, structural ownership and direct
kernel elaboration remain the same code and all six existing source GID
blobs are unchanged.

`lake build +Bootstrap.SeedMain:olean` was run from an empty build directory:
16 jobs in 22.976s, actual ModuleSetup 14 imports / 234,005 source bytes,
sole removed module `Progred.Builtin`. This is ~14% of the previous textual
seed source; 15→14 modules. The value is a circular-dependency edge removed
rather than a claim of faster binaries or a fully bootstrapped editor.

The actual Stage0 and exact Stage1 source run under explicit `lean --run`
(no new native executable link) yielded six byte-identical production
exports and the actual direct Stage1 check. Active lexical-token collision,
unknown type, sealed compiler AST tamper, contextual numeric merge and
restricted target all failed closed. Independently stock-compiled before
and after exact sources yielded identical `.olean`, `.ilean` and C artifacts
for all six. The five nonroot builds used the previous actual ModuleSetup;
Stage1 used an explicitly derived setup from the measured Stage0 dependency
closure. Actual Stage1 Lake ModuleSetup, native executable link, and full
native editor proof/acceptance remain later release gates, not implied by
this bounded study.

Ten actual changed/dependent source authoring and editor regression modules
also typechecked using a disposable exact-dependency symlink overlay. No
validator/parser was duplicated, no automatic external binary download,
new system requirements, or changes to normal launch workflow. Future
actual GID migration of the projection library is separate and should be
based on measured capture/display/edit evidence, not mere eligibility.

## Prospective Builtin migration: useful negative

The actual production Builtin file (35,234 bytes) captured 116 real Lean
commands in 1.90–1.95s internal parser/elaboration time through the pinned
compiler. Raw Syntax contains 4 numeral nodes, 1,419 identifier occurrences,
991 string nodes, 34,724 syntax-position occurrences, 7,214 unique source
anchors, and 157 resolved reference edges. Those are **not** editable-token
counts. The separate complete interpreted graph capture/edit test reached
a 120-second timeout before producing a candidate or edit result; no
migration was made. This isolates the parser from the subsequent
construction/encoding/transport path but does not yet identify exactly
which stage dominates. Existing `makeDocument` position deduplication and
linear anchor lookup are promising profiling targets; do not change the
canonical validator or claim authoring or native performance based on
this interpreted negative. Prefer the previously proven 10KB LeanImport
next, and profile/measure the full native Builtin capture before migration.
