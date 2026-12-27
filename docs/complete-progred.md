# Progred — a structured editor

Progred keeps the document as a graph of values and named, stable cells.
Text, mathematics, pictures, controls and diagrams are projections of that
graph, not separate file formats. One structure can have several readable
and editable views. A language embedded in the document defines more
structures, computed projections and transformations; programming is a useful
application of the editor, not its definition.

The goal of Slim is to make formal expressions pleasant to **read**, even
when an LLM writes them. Its notation retains occurrence identity and structural editing. The
projection is distinct from the source language: richer visual forms can be
introduced without redefining Lean. The Plain and Raw modes show the underlying graph
instead of requiring notation to carry every implementation detail.

## Try the examples

Build using the pinned Lean 4.34 toolchain and the platform dependencies
in the root README. On a system with only HarfBuzz and ICU installed, the
local Canvas bridge is the easier demonstration (no desktop GPU stack).

```sh
lake build
lake build progred progred_web progred_lean progred_play
.lake/build/bin/progred --slim examples/odd-squares.gid
# Or use the actual Lean editor with a browser Canvas:
lake env node web/server.mjs
# Open http://127.0.0.1:4174/
```

Use the Examples menu in the native editor or the browser gallery. The
GIDs are editable copies, with standard navigation, undo, save/export and
custom projections.

| Example | What to try |
| --- | --- |
| Odd squares | Read the pipeline; change the range from 10 to 14, observe the sum. |
| Fidget cube | Inspect the authored implicit field, size/density/material, the two diagonal families and sampled stock. |
| Woven orb | Change the texture frequency or material in an analytic-only field. |
| Nonogram | Cycle a tile in the projected board; the stored mark and line checks change. |
| Evidence map | Change a challenge reference; the actual relationship in the map changes. |
| Programmable slicing | Change hatch spacing, layer pitch or selected layer; inspect contours, infill and ideal deposition. |
| Editor source | Read a genuine imported module (Progred/Toolpaths.lean); unfold a declaration to see and edit parser syntax. |

- Ctrl+8: Slim. Ctrl+1: all custom projections. Ctrl+2: Plain. Ctrl+3: Raw.
- Ctrl+G: definition. Ctrl+Shift+G: references. Ctrl+Z: undo. Ctrl+S:
  save the actual structured document.
- Click an editable value to enter an ordinary structural edit; a drawing
  can declare an explicit, validated choice on a stored field.

## What is actually checked

The Lean kernel checks the laws of the UI derivative (the scene with edits
applied equals the fresh scene), structural writes, navigation, projection
coverage and undo, source region byte preservation, symbolic expression
interpretation, disconnected path transforms and the typed offline review
boundary. Standard Lean axioms are recorded by the existing axiom guards.
The proofs do not verify native libraries, rendering fidelity, physical
machining tolerance, or arbitrary external behavior.

The non-code projections are defined in GID. The field authors can compose
scalar expressions as ordinary functions, reified as an expression when
needed for Fidget; a Lean reference interpreter is retained. The native
Fidget backend is an optional IO renderer, not an alternate geometry model.
See [Fidget](fidget-backend.md), [choices](choice-controls.md) and
[programmable slicing](programmable-slicing.md) for the specific boundaries.

Source import uses Lean's real parser and, only with trusted elaboration,
its resolved reference information. The source graph is exact and export
does not rely on a hidden copy of the original input. The editor's imported
source-reader reference graph is a snapshot until re-imported; it does not
re-elaborate source in the browser. A source check exports the current graph
and checks that spelling using the real Lean frontend.

### Mixed `.lean` and `.lean.gid` (compiler study)

The goal is another encoding of Lean, not another language. Source authority
is per module: ordinary `.lean` remains supported; `Foo.lean.gid` can hold a
GID encoding of pre-expansion Lean command syntax (including source information,
identifiers and stable cell identities). Both routes reach the real Lean
elaborator. Ambiguous simultaneous authority is rejected. Ordinary `.olean`
artifacts connect the two source encodings; ordinary Lean tools need no GID
support to import compiled modules or build an exported plain `.lean` file.

The isolated [bootstrap study](../studies/progred-gid-bootstrap/README.md)
verified this on the actual `Progred/Toolpaths.lean`: complete syntax roundtrip
for 24 commands, 20 declaration types/bodies/axioms matched, 41 actual references,
one structural tolerance literal edit, precise invalid-identifier diagnostics,
ordinary downstream import of direct `.olean` outputs, and independent stock
Lean compilation of the clean edited export. See [the checked run](https://github.com/jbrownson/lean-deui/actions/runs/52043356757).
This is not yet a full Lake source-discovery integration or a self-hosted editor.
Support for every macro, notation, tactic and module configuration is not implied.
The clean source export preserves untouched spelling; Progred-specific stable
IDs and projection settings need separate optional metadata to round-trip.

## Test the code

```sh
lake test
lake build cad_check review_check toolpath_check slicing_check slicing_graph_check orb_check raster_effect raster_bench
.lake/build/bin/cad_check examples/fidget-cube.gid preview
.lake/build/bin/review_check
.lake/build/bin/toolpath_check
.lake/build/bin/slicing_check
.lake/build/bin/slicing_graph_check examples/programmable-slice.gid
.lake/build/bin/orb_check examples/woven-orb.gid
lake env lean Spike/RasterGraphic.lean
.lake/build/bin/raster_effect
.lake/build/bin/raster_bench
bash Spike/lean-source.sh
node web/test-scene.mjs
node web/test-raster-cache.mjs
# With the local web server running:
node web/test-catalog.mjs
node web/test-bridge.mjs
node web/test-choice.mjs
```

The CAD preview is not machine-ready output. All path exports are offline,
review-only. Infill and deposition are geometrical studies, not a printer
recipe or controller. The browser bridge uses the actual native Lean editor
over a local process transport. It must not be exposed as a public server;
see the separate WebAssembly study for a browser-resident path.
