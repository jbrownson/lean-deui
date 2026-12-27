# Read the implementation in the native editor

Run from your built, trusted Progred checkout:

```sh
lake build progred
lake exe progred --slim --source-root .
```

**File → Read trusted Lean workspace… (Ctrl/Cmd+Shift+O)** opens the
normal searchable editor browser. The module list is discovered from
ordinary `Progred/` and `Deui/` Lean files (and the two umbrella
modules); it does not bundle pre-generated snapshots. Type a module
name and select it. Only this explicit choice reads and elaborates its
source in a fresh native process of the same editor executable, using
the actual Lean frontend and the editor's compiled dependencies. This
keeps Lean's global initializer state separate from normal editor
evaluation, and the temporary GID response is removed after import. Only pass `--source-root` for code you trust: Lean
elaboration can execute compile-time code. The command is unavailable
without that option. Use the matching, built checkout, not a different
Lean project with incompatible imports.

Start with `ProjectionFields` to read the projection/field laws or
`LeanData` to read the exact source-block representation. Use
**Navigate → Notebook Outline… (Ctrl/Cmd+J)** for a searchable list
of the live notebook's ordered occurrences. This command also works
for other notebook domains; it is not a separate IDE structure.
Choose a declaration to focus its actual occurrence without a full-block
selection highlight. Click or press Tab to enter its editable structure.
A second visit to the
same focus adds no redundant Back entry. Select a real "Uses at
import" reference and use Go to Definition (Ctrl/Cmd+G); Go Back
(Ctrl/Cmd+[) returns to the actual reference site, then to the module. Definition
following takes the canonical notebook occurrence, so its syntax folds
are preserved rather than expanding an alias path.
A local use is from Lean's elaboration info trees, not inferred from
identifier spelling. Cross-module links are not synthesized.

Source opens as an **untitled GID snapshot** in Slim. It has exact
original bytes and fresh graph identities for this import; Save As
creates a GID and preserves those identities when reopened. Save paths
for Lean graphs must end in `.gid`. The ordinary `.lean` file is not
edited. The CLI `progred_lean export saved.gid output.lean` exports the
current stored source; it will not overwrite an existing destination.
This reader is separate from the authoritative direct Lean GID
compiler, and snapshot changes are not live typechecked. Importing a
module can take seconds, especially large modules; it currently uses
the ordinary synchronous document-open boundary. The chooser does not
pre-import or cache all modules. The native reader accepts up to 1 MiB
of source and 64 MiB of compact graph response. If a source file changes or
fails to elaborate, import failure preserves the previous document and
its history. The existing discard guard protects unsaved edits before
a different module can be opened.

Native interaction regression:

```sh
lake build native_source_workspace_check Progred progred
lake exe native_source_workspace_check . /tmp/progred-reader-evidence
```

This drives the genuine native editor window model with physical
marked menu/card targets, text/key events, the real module importer and
ordinary file effects (in-memory for save/open testing). The scene
captures are native scene packets for replay. Actual macOS window,
font, input and dialog behavior require graphical testing on macOS.
