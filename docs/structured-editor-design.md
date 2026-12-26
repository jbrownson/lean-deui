# Progred as a structured editor

The document is the persistent graph, not the syntax of one programming
language and not the pixels of an application. A name is a label for a
cell, not its identity. A code expression, a design parameter, a machining
strategy, a claim and its evidence, and a puzzle clue are all ordinary
structured values.

The language embedded in this editor is useful because it lets the
document define further structures, projections, computations and
interactions. It is not the sole purpose of the editor. A projection
should make the important structure legible for a human. That matters
more, not less, when a language model can handle much of the typing:
people still have to understand, inspect and judge the result.

## Readability and editability

Slim is the proposed reading-oriented projection for the embedded
Lean/skinny expression vocabulary. It does not replace cell identity
with text; conventional mathematical and Lean notation is just one
presentation of the same GID. The Plain and Raw views remain tools for
inspecting exact structure. Where an alternative layout rearranges a
definition, it must still preserve its editable occurrences. An
interactive projection should name the actual field that an action
changes; a computed drawing is not automatically invertible.

The Lean source importer is an intermediate step toward bootstrapping:
actual Lean parser syntax is split into declaration cells and exact
token/trivia leaves, and a computed projection draws their spelling.
Export traverses the stored graph, rather than returning a hidden copy of
the input. The entire Lean language is not the smaller embedded expression
vocabulary, so parsing and reading real modules does not yet imply
self-hosted elaboration of arbitrary graph edits. Trust the supplied
source when opting into elaboration (Lean commands can execute IO).

## Geometry and manufacturing

Implicit fields are appealing as authoring values because combination,
deformation, smooth transitions and repeated patterns can be expressed
compositionally. Their sign defines the solid. The magnitude of an
arbitrary scalar field is not a distance. Geometry, sampled
visualization, and cutter compensation should not conflate those two.

A renderer can use a typed/reified expression graph, compile or specialize
it for bulk samples, and derive meshes or rasters as views. Retain an
ordinary reference evaluator for tests. Interval bounds, spatial
acceleration, and asynchronous refinement belong to the implementation
rather than to the geometry author's mathematical expression. Use a
separate representation of cutter sweeps for changing stock, instead of
building an enormous expression by unioning every sample point.

The fidget cube is a useful demanding example: the quadratic concave
face and chamfer dimensions are source values; a path strategy is a
function over a parametric contact surface, its normal, cutter geometry,
and sampling policy. The paths and their grouping can be inspected and
transformed. A preview is not the same as a machine program. A sampled
ball envelope and continuous ideal spherical swept-height visualization
do not prove tool/shaft/fixture clearance, tolerance, or machine
kinematics. Exported indexed setups must be independently reviewed and
simulated. A material tint is not a safe feed or speed prescription.

Additive fabrication should reuse the structure and strategy algebra
instead of forcing printing into the subtractive machine protocol.
Layer planes, contours, infill and deposition should become composable
functions that the author can inspect and replace.

## Native and browser

The GUI derivative sends scene changes, with laws that the incremental
scene agrees with the scene drawn fresh. Renderers consume these changes
rather than reconstructing application state. A generic raster primitive
is simply another scene shape; native ThorVG and browser Canvas should
agree on the same pixels/extent and translations.

The native bridge demonstrates that Lean can own all editor state,
selection, commits, and evaluations while Canvas only draws and forwards
events. This must not be marketed as WebAssembly. A true WebAssembly
backend must handle the matching Lean compiler/runtime/module ABI,
dynamic embedded-language evaluation, and text/platform primitives.
An external renderer or alternate transport may change performance
without changing the underlying editor's laws.
