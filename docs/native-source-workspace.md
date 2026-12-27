# Read the implementation in the native editor

Launch the native editor normally, with no parameters:

```sh
make run
```

**File → Open… (Ctrl/Cmd+O)** accepts ordinary GID documents and Lean
source files. Choosing a `.lean` file brings up a trust card before any
source elaboration. Choose **Trust & import source** only for code you
trust; Cancel leaves the current document and its history intact.

**File → Open Lean workspace… (Ctrl/Cmd+Shift+O)** opens a folder choice
inside the editor. The current working directory is filled in initially,
but can be replaced by another local path. **Trust & open folder** lists
ordinary `.lean` files within that folder (bounded recursive discovery;
hidden and symbolic files/directories are skipped). No source is read
or elaborated during discovery. Type a module name and select the source.
The chooser's **Change folder** action can replace the session's trusted
folder. Trust does not travel with a saved graph or persist on restart.

One selected source file is elaborated in a fresh native process of the
same editor executable, using the actual Lean frontend and the editor's
compiled dependencies. This keeps Lean's global initializer state
separate from normal editor evaluation, and the temporary response is
removed after import. Lean elaboration can execute compile-time code;
process separation is not a security sandbox. Only import code you trust.
Use source with imports available in the editor's built Lean environment,
such as its own built checkout. Importing arbitrary projects with
incompatible dependencies is not a package-manager or compiler service.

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

Source opens as an **untitled GID snapshot** using its structure’s source projection. It has exact
original bytes and fresh graph identities for this import; Save As
creates a GID and preserves those identities when reopened. Save paths
for Lean graphs must end in `.gid`. The ordinary `.lean` file is not
edited. The CLI `progred_lean export saved.gid output.lean` exports the
current stored source; it will not overwrite an existing destination.
This reader is separate from the authoritative direct Lean GID
compiler, and snapshot changes are not live typechecked. Importing a
module can take seconds, especially large modules; it currently uses
the ordinary synchronous document-open boundary, with a 60-second worker limit. The chooser does not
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

This starts the genuine native editor window model without a workspace and drives physical
marked menu/card targets, folder and file choices, explicit trust, cancellation, text/key events,
the real module importer and
ordinary file effects (in-memory for save/open testing). The scene
captures are native scene packets for replay. Actual macOS window,
font, input and dialog behavior require graphical testing on macOS.
