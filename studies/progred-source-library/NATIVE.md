# Native implementation source library preflight

The source library expands imported Lean snapshots to three actual editor
implementation modules: Progred/LeanData.lean, Progred/ProjectionFields.lean
and Progred/Display.lean. The actual native importer parses and elaborates
the selected tracked source files and checks their exact export. The
browser's existing Toolpaths fixture and all existing browser profiles are
unchanged by these native additions.

On a native checkout with the pinned Lean 4.34.0 toolchain and the same
host text dependencies as the editor:

```sh
lake build progred_lean source_library_probe
python3 studies/progred-source-library/prepare-source-library.py \
  --repo . --source-commit "$(git rev-parse HEAD)" \
  --project-dir source-library-generated \
  --evidence-dir source-library-evidence
```

Use new output directories. Each imported GID is a separately verified
snapshot of the actual selected source module, not a browser proof check
or a native authoritative compiler graph. The generator verifies source
commit bytes, exact normal-text frontend re-elaboration and source export,
actual same-module declaration links, and real outline/Back navigation
without editing the document or consuming undo. Each GID is below the
existing 16 MiB fixture asset bound. Native initial open measurements
(including runtime and layout) for the first 1c306090 source snapshots
were approximately 2.5 s, 3.4 s, and 5.3 s in the cloud. Larger files
need actual browser validation before publication. Do not commit the
generated GIDs or embed them into the Wasm library archive.

The native SourceLibrary module uses actual stored source-block occurrence
paths and CellIds, and the standard read-only Model.visit/Back behavior.
Unknown IDs are rejected. Its focusModel_readOnly proof reuses the
existing visit law. The heading correction recognizes documented and
attributed named declarations from the actual direct parser declId and
uses the original identifier byte slice, so quoted identifiers keep their
spelling. It neither changes source spelling nor invents references.

The optional hosted implementation-module profile, verified lazy fixture
delivery and outline control are a separate subsequent release. They
must be enabled only after the existing combined host profile is
independently validated.
