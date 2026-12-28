# First actual staged exporter-root bootstrap — independent study

This candidate is intentionally separate from the supported current
three-authority repository release. It resolves one real compiler
dependency cycle, not all 17 members of the original text closure.

The entire existing **Progred/LeanBuildMain** implementation (1,294
source bytes, four actual Lean Syntax commands) is captured unchanged
into its sole authoritative V2 GID (257,373 bytes). No tracked ordinary
Lean twin remains. Its previous compiler exporter depended on itself
to discover imports from a GID root; merely deleting the twin would
create a Lake module-input cycle.

Stage0 is `Bootstrap/SeedMain.lean`, a distinct restricted seed build
tool (not another authority for LeanBuildMain). It imports the
previously approved still-textual full graph validator closure without
LeanBuildMain. The actual decoder checks stable source anchors, sealed
Syntax, editable fields, logical module identity, and actual numeric
lexical context. The CLI rejects every other logical module. It emits
the exact source of the real exporter root, to the same ignored traced
Lake compiler input as other files. No external seed binary, Python
dependency, duplicate tracked generated source, system install or
required extra launch parameter.

Stage1 (`gid_build_export`) compiles that actual GID-authoritative
module using stock Lean. A required `gidStage1Verified` build target
first runs the restricted seed direct-compiler check on its own root
GID: actual stored Syntax elaboration, active command token table,
contextual numeric token guards and kernel error check. The newly
built Stage1 executable is only executed if that check succeeds. It
then runs Stage1 on its own authoritative GID input; the Stage1 output must byte-match the **actual Stage0 compiler source**
before any other graph compiler input job can succeed. The target
uses actual graph, executable seed/checker and seed-source traces + source integrity
receipt; recomputes after edits/corruption, and deletes invalid
verification artifacts on failure. The verification job is shared
through all downstream GID export jobs. Directly building the Stage1
executable is allowed for self-verification; it is not a product
approval in itself. Normal native application linking depends on
verified GID inputs. All generated source and stage receipts live
under ignored Lake build directory.

The scope is trusted local repository build source and the pinned Lean
4.34 compiler, just as ordinary Lean source may execute metaprograms.
No arbitrary external binary deserialization and no untrusted document
Open through stage0. The direct checker is the same approved textual
closure, with interpreter support, trusted repository elaboration only. This seed uses the remaining approved full text
validator, **not** the independent source-only research probe (that
probe was shown to accept a contextual numeric merge rejected by the
full validator). Stage0 is small because the other 16 implementation
modules remain ordinary textual source; further staged bootstrap must
replace or shrink that closure by a separately reviewed Lean/Std seed,
not convert it en masse. Seed source remains a build-tool authority
separate from actual Progred implementation sources.

## Scoped verification

From an isolated configured checkout:

```sh
lake build Progred Deui progred_lean progred_play repository_colors_probe repository_scrub_probe repository_bootstrap_check sourceWorkspaceOleans
mkdir -p .lake/staged-evidence
.lake/build/bin/progred_lean export Progred/LeanBuildMain.lean.gid .lake/staged-evidence/LeanBuildMain.review.lean
lake env lean --run studies/progred-staged-root/RootVariants.lean Progred/LeanBuildMain.lean.gid .lake/staged-evidence
bash studies/progred-staged-root/make-dynamic-fixture.sh .lake/staged-evidence
# Use the authoritative native source workspace check's actual contextual
# numeric boundary fixture from a separate absolute build evidence folder.
lake build native_source_workspace_check
.lake/build/bin/native_source_workspace_check "$PWD" "$PWD/.lake/physical"
python3 studies/progred-staged-root/regression.py --out .lake/staged-evidence --invalid-boundary .lake/physical/NumericMath-invalid-boundary.lean.gid
python3 studies/progred-staged-root/fixed-point.py --out .lake/staged-fixed-point
```

The regression includes real source-backed Stage1 return-code edits:
`0 → 0x0` compiles and independently self-verifies the exact new source,
while unchanged downstream module/native artifacts are retained;
`0 → 1` deliberately compiles a broken Stage1 exporter and proves that
the verification gate rejects it before downstream product build,
including an otherwise warm/cached route. Actual fixed AST corruption,
numeric lexical-context merge through the full seed-validator helper,
actual root unknown-type edit and a deliberately trusted same-logical-module
dynamic quoted-identifier collision rejected by actual direct seed compiler,
wrong module, missing/competing source, receipt/source tamper and
no-op/format-only controls are independent. All graphs and build
artifacts restored on failure; actual palette and earlier authority
behavior are rechecked. Compiler fixed point uses the original
ModuleSetup, independently compiles both stages' source with stock
synchronous elaboration, compares exact .olean/.ilean/C and native
objects (same C basename), independently links both exporters and
checks real source exports.

This is not yet the permanent minimal independent seed for full
self-hosting. It demonstrates the stage architecture with the real
exporter root and the existing safe validator. Keep independent
until the full clean native/CI and performance bars justify release.

## Actual measured result in the exact strong-check code tree

The first static guarded staged root had a clean native build of 302
jobs in 229.09 s; the strengthened actual pre-execution direct root
check repeated the same clean native product/proof suite in 239.13 s
(uncontrolled shared cloud CPU, not a controlled 10 s overhead
claim). Full Stage1 validation took about 1.6 s on a cold trace,
and verified no-op does not rerun it. Final clean run had 139 distinct
module elaborations, no duplicate module jobs; maximum sampled child
high-water RSS 2,091,964 KiB. Actual native headless File Open of the
root graph (235 cells) gave the first scene in 25 ms and settled in
126 ms; exact exported source 1,294 bytes.

Strong-check actual native workspace 253 source modules, equations,
palette, numeric/context guards, detached compiler store, linked
palette/screen-wire edit, prior two authority real edit/restore,
smoke and 20 × 40 fuzz all passed. The explicit invalid root return
type and dynamic quoted-token guards fail closed; even when old
downstream source/native artifacts exist, a real source-backed
return1 Stage1 process failure blocks the normal build before new
downstream link. Existing three repository graph blobs are unchanged.

Independent Stage0 and Stage1 ordinary stock synchronous compiler
.olean/.ilean/C and native object bytes are exact. The separately
linked native exporter binaries themselves also reproduce exact
123,129,376 bytes SHA256
a0929b092283e545e1991bd68141ef64071ef8a011a84e3b04fd30b7f34ed9a3
in this same local pinned compiler/runtime/ABI/link environment.
Both executed exact self and downstream source exports. This is not
cross-platform binary reproducibility. See [seed strategy](seed-strategy.md)
for a measured source-seed vs optional prior exporter artifact
comparison and trust/maintenance tradeoffs.
