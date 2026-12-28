# Progred — a structured editor

Progred (projectional graph editor) keeps a document as a graph of values and named, stable cells.
Code, mathematics, pictures, controls and diagrams are projections of that
graph, not competing representations that need to be synchronized.
One structure can have several readable and editable views. A functional
language embedded in the document can define more structures, computed
projections and edits; programming is a useful application of the editor,
not its definition.

Slim is designed to make formal expressions pleasant to **read**, including
when an LLM produced the code. The projection preserves occurrence identity
and shows mathematical structure, while Plain and Raw expose the underlying
fields. Richer visual forms need not redefine Lean.

## Try it

The native desktop is the product. Start with the
[native quick start](native-first-use.md): after manually installing the
appropriate platform prerequisites, run `make run` and choose a document
or example inside the window. No filename or projection flag is needed.
The guide walks through a genuinely authored kind/projection, shared
library, CAD and Lean reading workflow. For developer setup see [Apple
silicon](native-macos.md) and [x86-64 Linux](native-linux.md). The native
application uses SDL3, WebGPU and ThorVG. A headless editor/compile/link
check, even on a real ARM64 runner, does not verify a presented Cocoa or
Linux window or physical GPU performance.

The browser is a separate pinned experiment using the actual Lean graph
editor, a Worker and Canvas with browser-native text. Historical
[v11 CI](https://github.com/jbrownson/lean-deui/actions/runs/52077537261)
produced a candidate from an exact older source profile. Normal browser
acceptance passed, but fresh Mac WebKit corrupted-column fallback failed;
that candidate was not promoted as a fully verified replacement for v10.
New native features are not automatically covered by either browser pin.
There is also a [local-process Canvas bridge](../web/README.md), strictly
for loopback development, not a public website backend.

| Native example (Examples menu) | What to try |
| --- | --- |
| Editor Tour / Custom Projections | Experiment with structured edits and inspecting the same graph. |
| Fidget Cube CAD/CAM | Change size, density or material; inspect functional geometry, actual paths and sampled stock. |
| Ideal swept-volume timeline | Scrub selected cuts and orbit before exact refinement. |
| Woven orb · implicit field | Change the textured field's frequency or material. |
| Nonogram / Evidence Map | Change a stored choice or append a real review item through its authored projection. |
| Programmable slicing / layer strategy examples | Change layer pitch, hatch, region, or ordered review; inspect actual path groups and ideal deposition. |
| Read the editor source | Read an imported source snapshot, not live-checked compiler authority. |

The native editor uses automatic graph-defined projections, optional field
and raw inspection, ordinary clicks and Undo/Redo/Save. A projection can
author reusable typed structural actions, such as appending a value to an
owned list. These are edits to the same graph, with current-value guards
and ordinary transactions. Source import/explicit check and native library
operations are distinct host capabilities; the browser does not acquire
those capabilities by displaying similar projections.

## One model, checked UI changes

The Deui UI derivative is a pure change computation: the law says applying
the generated scene edit yields the fresh scene. The Lean kernel checks
the stated laws for scene changes, structural writes, navigation,
projection coverage and undo. The editor's proof suite includes source
region byte preservation, symbolic scalar interpretation, disconnected
path transforms and typed offline review. Standard Lean axioms are
recorded by existing guards. Native libraries, physical rendering and
external machines are not formally verified by these laws.

Non-code projections are defined in GID. Functional geometry expressions
can be reified for optional Fidget or specialized exact evaluation, while
an original Lean reference interpreter remains. The actual runtime commits
progressive work only for the current generation; retained geometry memo
keys distinguish geometry-affecting changes from presentation-only changes.
The historical combined browser candidate keeps analytic, ideal-sweep and column requests separate.
See [Fidget](fidget-backend.md), [choices](choice-controls.md) and
[programmable slicing](programmable-slicing.md).

## Lean is one editable structure

There are two source-document kinds. An **imported snapshot** is a readable
representation of genuine source syntax and resolved references at import.
An **authoritative .lean.gid** stores complete pre-expansion Lean Syntax,
source information and stable graph identities. The native direct compiler
reconstructs that Syntax for Lean's actual header/command elaborator,
without feeding a text export to the source parser. Ordinary Lean still
performs elaboration, macro expansion, tactics and proof checking.

The normal native launch needs no parameters. Use File → Open for an
existing `.gid` artifact or File → Import for an individual `.lean` file, or File → Open Lean workspace, choose a local
folder, confirm trust, then select an ordinary Lean source or existing
`.lean.gid` module. Compilable ordinary source becomes an untitled
authoritative graph. The cancellable Importing card retains the previous document while a
fresh child captures real Lean syntax. The normal saved-GID Opening card
uses data-only validation without a source compiler. A failed capture
still opens an exact reading snapshot with an explicit historical failure,
never as compiler authority. Saved GIDs reopen without source execution.
Navigate → Notebook Outline uses actual document occurrences, with real
same-module reference navigation and Back. The graph is edited, checked
and saved without overwriting the ordinary `.lean`. Trusted elaboration
can run compile-time code; confirm trust only for source or folders you
trust. See [native source workspace](native-source-workspace.md).

The native graph editor supports actual numeric and identifier token
edits, bounded trailing-definition removal and a checked typed Nat
declaration append form. The latter constructs typed Syntax and commits one
ordinary graph transaction, with Undo/Redo/Save. Edit → Check authoritative
Lean document (Ctrl/Cmd+Shift+K) explicitly checks the unsaved graph in a
fresh process, returns actual Lean errors and warnings, and can navigate to
an exact owning declaration or copy the compiler diagnostic. Closing the
transient result leaves no misleading persistent validity badge; the check
does not modify the graph, saved file or history. See the [native check
workflow](native-authoritative-check.md). This is a deliberately bounded
authoring path, not arbitrary inline editing of all Lean syntax categories
or a live Lean language server. A successful native trusted import opens
an untitled authoritative graph; a failed capture remains an exact readable snapshot. Native Save preserves
the graph without overwriting the ordinary text source. File → Export Lean
Source creates a fresh ordinary .lean from the compiler-authoritative
graph; it is not Save or an elaboration claim.
The native Slim projection carries exact source provenance on supported
visible numerals and identifiers. Hold Ctrl/Cmd and click the spelling to
focus its ordinary live graph field; edit it, then Back returns to the code.
This is deliberately a focused field, not an inline text caret. Read-only
snapshots, generated/sliced/ambiguous runs and stale addresses receive no
invalid edit link. The same generic addressed-text mechanism works in a
separate non-Lean computed nested-list projection. Plain and Raw retain
ordinary structural selection. Undo is exact, though the existing reveal
behavior can scroll to a deep selection; Outline returns to the declaration.

See [authoritative Lean GID editing](authoritative-lean.md) and
[native typed append](native-typed-append.md). In the GUI, use File → Import
(or Open for saved GID), Check, Save and Export as appropriate. The following
optional CLI workflow is useful for scripted compiler review; it is not
required for opening the native editor:

```sh
lake build progred progred_lean
.lake/build/bin/progred_lean import-authoritative Progred/Toolpaths.lean /tmp/Toolpaths.lean.gid --trusted
.lake/build/bin/progred
# File → Open /tmp/Toolpaths.lean.gid
# Navigate → Notebook Outline; Ctrl/Cmd-click a supported token, edit, Back,
# Edit → Check authoritative Lean document; save the graph if desired.
.lake/build/bin/progred_lean check /tmp/Toolpaths.lean.gid --trusted
.lake/build/bin/progred_lean export /tmp/Toolpaths.lean.gid /tmp/Toolpaths-export.lean
```

The original source is not changed by import. Clean plain Lean export is
the default. An opt-in `.progred-meta.gid` sidecar can preserve the entire
graph and identities across an unchanged-source round trip. Its reuse
requires exact source bytes, module and virtual filename, and fresh real
Lean Syntax equality; stale, foreign and forged metadata is refused.
Collaborators can use ordinary exported Lean without Progred.

The [fresh mixed-source project driver](authoritative-lean.md#fresh-mixed-source-project-build)
selects exactly one source authority per module, builds a checked dependency
order, freezes reached trusted external artifacts, and atomically publishes
ordinary .olean files. It supports ordinary Lean text and GID sources
together, rejects competing/omitted/missing/cyclic inputs and refuses
stale selected dependency reuse. It deliberately rebuilds selected modules
rather than claiming an incremental cache or full Lake replacement.

Actual [native acceptance](https://github.com/jbrownson/lean-deui/actions/runs/52067876212)
freshly captured and compiled three real implementation modules from GID
(LeanData, Builtin and Display); ordinary Lean consumers imported the
results and checked proofs. A separate stock synchronous comparison
matched 1,186 logical declarations. This is a real partial bootstrap,
not a claim the entire editor is already maintained as GID.
A disposable native dogfood run also opened the actual Toolpaths implementation
GID, selected its declaration in Outline, disclosed and edited a real token,
checked it with the new native diagnostic action (2.84 s for this real module),
saved it and exported ordinary Lean with exactly the intended one-token change.
A fresh mixed build of that authoritative module plus the existing ordinary
ToolpathCheck consumer passed, including downstream behavioral guards. The
original source and all shipped settings remained unchanged. The initial
raw source disclosure was deep; the follow-up actual native
linked-text acceptance at 1440×900 and 1000×900 edits the same visible spelling
with the source folded, checks, saves and exports exactly, then compiles the
saved authoritative .olean and verifies an ordinary Lean behavioral guard.
The actual two-width visible-token and generic projection acceptance also
passed the final native Linux and Apple-silicon CI gates. This is a real
but bounded authoring workflow.

## Measured performance and limits

The checks distinguish whole user-visible work from kernel timings. On the
same native executable, using the actual Fidget cube input and async scene
path, the exact native evaluator reduced cold initial settle from 3746 ms to
993 ms, size 30→36 from 4070 ms to 1113 ms, and indexed face change from
1405 ms to 306 ms. The first partial size frame improved from 89 ms to 55 ms
and input acknowledgement stayed about 6 ms. Material/density and undo were
already cached and did not materially accelerate. The merged same-executable A/B
comparison found all 60 rendered-scene, GID, reviewed G-code and raster
files byte-identical, including rapid edit/undo. Tests pin the native CPU
pair and preserve the original Lean ray/plan algorithm. Independent actual
Linux CI reported size-edit settle 1000 ms and first
partial 53 ms; the ARM64 and Linux exact native geometry/CAM gates pass
([result](https://github.com/jbrownson/lean-deui/actions/runs/52076935015)).
These are measured native fallback figures, not a claim all geometry now
takes one second.

In the real isolated browser cold CAM study, the same size edit settled
in 18.02 s with pure Lean and 12.39 s with exact generated columns,
a 31% reduction under that specific test. The column worker computation
was 8.67 ms, while other geometry/evaluation/rendering still took seconds.
All sampled rays, actual CAM preview, reviewed G-code, raster and
canonical GID undo matched independently. Density and material changes
reuse the sampled CAM plan; density can change the independently authored
knurl finishing program. Current-only generation, unsupported graph,
malformed result and corrupt asset fallback were tested. See
[actual browser acceptance](https://github.com/jbrownson/lean-deui/actions/runs/52067876219).
In the final combined v11 static audit, with the same analytic backend,
size-edit settle was 12.44 s in the reference path and 5.82 s with exact
columns (2.14×). Actual harness-free production size edit settled in 6.54 s
in Chromium and 9.01 s in Linux WebKit. These figures are specific to the
respective checked environments; see the combined release workflow above.

Build scaling is measured separately. In a synthetic 24-dependent-module
experiment, a body-only implementation edit rebuilt 27 Lean modules in
the legacy arrangement versus 3 across the module boundary (4.61 s
versus 2.41 s). ABI changes still rebuilt the dependents. No-op builds
were about 0.4 s and two exact same-path font changes/restores did not
require a Lean rebuild. These are controlled experiments, not promises
about arbitrary project sizes. See
[the native build regression](https://github.com/jbrownson/lean-deui/actions/runs/52067876230).

The Fidget F32 high-resolution preview is explicitly approximate.
Exact F64 evaluation is used when its graph is supported, with the
original exact Lean interpreter as a fallback. Ideal spherical sweep
and sampled stock are different geometry models. Offline CAM paths and
printing previews are review artifacts: neither controller-ready
instructions nor collision, fixture, tolerance or machine-safety
validation. Do not run a physical machine based on these previews alone.

## Test the code

The native production gate runs CAD/CAM and law checks and authoritative
source/sidecar/mixed/physical authoring acceptance. Its browser compatibility
lane uses a named, verified donor revision with the real Lean32 compilation
and actual Wasm editor interaction tests; native development is not held
back by that compatibility profile. The separate browser release lane
verifies the exact static artifact for the demo. See
[an earlier merged native production run](https://github.com/jbrownson/lean-deui/actions/runs/52083057276).
Use `lake test` for the ordinary headless editor smoke; the native
development guides and individual workflow files document reproduction.

The project remains experimental and deliberately leaves arbitrary Lean
authorship, whole-editor GID self-hosting, live browser theorem checking,
a signed Mac app, machine simulation and general incremental mixed
project cache outside the current verified scope.


### Native reading design

A projection can use `heading 1 text` for its document title and
`heading 2 text` for a section title. These are ordinary graph-defined
layout expressions: their visual treatment is the editor's, while a
heading has no pointer target or editable field of its own. Use `words`
for prose captions, `faint` for explanatory metadata, and `part` for
actual stored, editable fields. The example CAD and evidence projections
use these same primitives to group related views.

The native text engine embeds the OFL Noto Sans Semibold face
(version 2.008, SHA-256
`87a8b90ece1e89746b544e4e086f85a3710e41485a8078f9be874837dfad45d5`).
It uses actual HarfBuzz measurements and outlines; the pre-existing
regular/mono faces and editable caret positions are unchanged. The local
native bridge serves the same face. The older experimental browser-native
text backend uses its own consistent browser weight and does not claim
pixel-identical native rendering.
