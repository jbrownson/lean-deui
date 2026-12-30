# Progred: native quick start

Progred means **projectional graph editor**. A document is a graph of values
and named, stable cells. A form, diagram, mathematical expression or machining
view is a projection of that graph, not a second data model. Define your own
structures and projections and edit the same values through different views.
Programming is one application; Slim aims to make Lean easier to *read* and
review, including code written by language models.

Use the guide matching your checkout. Older revisions may not yet have the
Linux launcher, native export actions or additional layer-strategy examples
below. Browser releases are separate.

## Open the editor

From an up-to-date native checkout with the platform prerequisites installed:

```sh
make run
```

No filename, projection flag, source folder or environment override is needed.
Choose what to edit inside the window. Lake builds the application and its
runtime dependencies incrementally. This is a developer build, not an installer.

- **Apple silicon Mac:** [native Mac prerequisites](native-macos.md).
  Install Homebrew, Xcode tools and missing formulas yourself. `make check-deps`
  checks without installing; `make deps` prepares pinned project-local files
  in ignored `.native-macos/`. `make run` can also prepare those build files.
  It never installs or updates system packages. The executable handles the
  Cocoa main-thread requirement automatically.
- **x86-64 Linux:** [native Linux prerequisites](native-linux.md).
  Install the exact Lean toolchain and compatible graphics/text SDK yourself.
  Both `make check-deps` and `make deps` are read-only Linux checks. A graphical
  environment and Vulkan driver are required; headless tests and launcher
  checks alone do not verify a presented window.
- **Other platforms:** no supported native developer launcher yet. Ordinary
  `lake build` is a headless library/proof build with its own prerequisites.

Do not move a lone `bin/progred` binary; it requires matching runtime modules
and Lean toolchain ([runtime layout](runtime-layout.md)). ARM64 CI compile/link
and headless editor tests are not real Cocoa window or GPU validation.

## Start with an ordinary graph

1. **Examples → Editor Tour** is an interactive introduction. Click fields to
   edit, Tab to move, and use ordinary Undo/Redo. **Examples → Custom
   Projections** shows different views of the same structure. In **View**, try
   **Inspect Fields**, **Inspect Raw GID**, then **Normal View**.
2. **File → New** opens a blank notebook. Tab to its empty entry and press
   Return. Enter a text note (`"Trail survey`), then make the next entry a
   record (`{`). Add labels `stop`, `minutes`, `gear` and their values
   (`"Creek crossing`, `30`, and a list `[` of `"Tripod` and `"Tape`).
   Return commits a field or value; Tab or the next insertion point moves on.
3. Select the whole record with **Edit → Select Parent** (Ctrl/Cmd+U, twice
   if inside a list). Choose **Edit → Create Kind from Record…**, name it
   `Stop`, then **Create Projection from Fields**. **Navigate → Edit Kind Beside**
   opens the same real kind definition next to the instance. Switch to the
   definition pane and change a row/column, caption or editable `part`; the
   original instance updates in the other pane. **Edit Kind Definition**
   remains the single-pane navigation action. Create another entry and choose the new `Stop` record
   offer. Both instances share the kind and layout, but have their own values.
4. **File → Save As…** writes `.gid`; **File → Open…** reopens it without
   changing identities. Save a suitable notebook, then **File → Attach
   Library…** in another notebook to reuse its static definitions. Or select
   a local static definition and **File → Export Definition as Library…**
   to create a fresh `.library.gid` with only its static dependency closure.
   Attached definitions are read-only; edit their original file and **Reload
   Libraries** in the consumer. Static libraries don't ship arbitrary code.
   A saved consumer remembers the library's canonical local path. When
   sharing a library, attach it in a fresh consumer on the recipient's
   machine; if an existing library moves, update its stored path and reload.

For a computed layout rather than static parts, the same kind workflow
can use **Edit → Use Bounded Projection** and then export the definition
as `.portable.gid`. Attach it in another notebook; edit the source file
separately, Save and Reload in the consumer. The new records remain
ordinary editable data. See [kind authoring and reusable computed projections](kind-authoring.md#reuse-a-computed-projection-in-another-document)
and [static libraries](static-libraries.md) for the complete replayed
workflows and validation boundaries.

## Geometry and Lean use the same editor

- **Examples → Fidget Cube CAD/CAM**: change size, knurl density (5 to 8), or
  material; the actual functional field and path projections respond. Orbit
  and scrub a selected cut; watch Draft/Refining/Final and Undo the edit.
  **Ideal swept-volume timeline** and **Woven orb · implicit field** show
  other implicit geometry. Reviewed machining paths and offline G-code do
  not certify collision-free or safe operation.
- **Examples → Programmable slicing**, **Per-layer strategy composition**,
  **Spatially composed layer strategies** and **Nominal geometry and process
  clearance**: control layer pitch, hatch, region and ordered strategies,
  and inspect selected layers/path groups and ideal deposition. These are
  [geometry review](programmable-slicing.md), not printer instructions or
  validated extrusion/printability.
- **File → Open…** opens existing `.gid` or `.lean.gid`; **File → Import…**
  converts ordinary `.lean` into an untitled graph. Open
  `Progred/Colors.lean.gid` to read a real implementation module, or import
  `Progred/ProjectionFields.lean` from your own checkout. Trust only source
  you trust: Lean compile-time code can run, and Cancel can't undo executed
  code. Successful import creates compiler authority; a failed capture may
  open a clearly marked reading snapshot. Use **Navigate → Notebook Outline…**,
  Go to Definition and Go Back. Ctrl/Cmd-click a supported numeric or identifier
  token to edit its underlying field. **Edit → Check authoritative Lean
  document…** explicitly runs the real compiler and shows supported proof
  feedback, not continuous verification. Save as `.lean.gid`, never over
  the original `.lean`. **File → Export Lean Source…** creates a fresh ordinary
  `.lean` from the authoritative graph without changing its saved identity or
  itself proving that the source checks. See [authoritative Lean](authoritative-lean.md)
  and [source workspace](native-source-workspace.md). Nine real implementation
  modules are GID authorities ([bootstrap](repository-bootstrap.md)), not the
  entire editor.

## Browser boundary

Native desktop is the product. The older browser-resident editor uses actual
Lean in a Worker with Canvas; it is not current native HEAD and not a trusted
native Lean workspace. v11 normal tests passed but Mac WebKit's corrupt-column
fallback failed, so it wasn't promoted as a fully verified v10 replacement.
The separate [local Canvas bridge](../web/README.md) is loopback-only development,
never a public backend. Neither a signed native package nor new public browser
runtime is implied by this guide.
