
# Native authoritative Lean GID editing

Progred supports two different Lean source documents:

- Imported snapshot: the existing progred_lean import command preserves source and its syntax-reading projection. Its check command re-elaborates exported text through the normal Lean frontend. It remains useful for browsing existing source, including the browser source-reader fixture.
- Authoritative .lean.gid: complete pre-expansion Lean Syntax is stored in the graph and rebuilt directly for the real Lean header/command elaborator. Lean still does the ordinary dependent elaboration, macro expansion, tactics and proof checking. There is no source-text parser on the GID-only compile path, no second source-language implementation and no hidden duplicate source string.

The native editor opens authoritative GID as an ordinary document, draws its actual code with the existing Slim source projection, and initially folds the complete compiler AST and source-order metadata. It does **not** continuously check Lean proofs as you edit; its native window title makes that clear. Use the explicit trusted check/compile commands. The browser imported source fixture remains a snapshot, not the native complete compiler frontend.

## Get started

Use the project's pinned Lean toolchain and ordinary native screen build prerequisites (see main README). In the checkout:

    lake build progred_lean progred

The CLI alone can be built without the native screen headers:

    lake build progred_lean

Import a trusted Lean module with its ordinary upstream .olean dependencies available in the project's Lean path. The module name is inferred from the actual input path relative to the current directory, just as Lean does; optionally specify --root DIR. For example, while keeping your original text untouched for explicit migration:

    .lake/build/bin/progred_lean import-authoritative Progred/Toolpaths.lean /tmp/Toolpaths.lean.gid --trusted
    .lake/build/bin/progred --slim /tmp/Toolpaths.lean.gid

The graph contains full module header, actual syntax with source spans/hygienic names/preresolution, durable command and source-anchor identities and authoritative byte chunks in real source leaf fields. Inspect ordinary Raw/Plain or expand a declaration's "Syntax tree / editable source" disclosure to edit supported spelling fields. The readable formatted view updates from the graph, not a second display text file. Save/Undo/Redo use normal editor operations. Immediate pointer-editing of the formatted inline code tokens is not yet implemented; use the actual spelling field in the source tree.

Current bounded editable literals: canonical original single-chunk Lean numeral tokens of actual numeric parser kind (ASCII digits up to 18 digits), or actual scientific parser kind in the tested restricted digits-e-minus-digits form (mantissa up to nine digits, exponent up to three digits and at most 300). A module may have zero or many such tokens. A supported edit changes the one actual source-leaf spelling field that supplies the compiler atom; typed authoring guards retain other compiler syntax/source order/chunks. A malformed supported literal is rejected at its stable source anchor. Other arbitrary raw edits may be rejected as unsupported. This is a constrained direct-frontend milestone, not general editable Lean syntax categories, a complete Lean server integration, or a full native code-linking build replacement.

Check and export the saved graph:

    .lake/build/bin/progred_lean check /tmp/Toolpaths.lean.gid --trusted
    .lake/build/bin/progred_lean export /tmp/Toolpaths.lean.gid /tmp/Toolpaths-export.lean

Export is read-only (no elaboration/IO execution of Lean source). Unchanged source exports exactly original UTF-8 bytes; validated edited spelling is exported directly, without metadata forced on collaborators. A normal Lean user can compile that .lean file. Exporting/reimporting plain text does not preserve arbitrary GID identities/metadata.

## Direct checked module artifact and mixed-source modules

Compilation requires explicit --trusted: Lean commands, macro expansion, elaborators and #eval may execute IO. A graph compiler document with unknown schema is refused, not silently reinterpreted as snapshot text.

When the .lean.gid is authoritative, keep no sibling .lean as competing compiler input. Compilation refuses same-stem .lean/.lean.gid authority collision in both directions. The original importer never deletes the input source; choose migration paths deliberately. To produce an actual checked module artifact in a suitable package/module artifact tree:

    mkdir -p /tmp/modules/Progred
    .lake/build/bin/progred_lean compile /tmp/Toolpaths.lean.gid /tmp/modules/Progred/Toolpaths.olean --trusted

The native compiler writes ordinary Lean .olean/IR with the logical module identity stored in the GID, using Lean.writeModule and actual full command state. Ordinary external Lean text can import it. Upstream modules stay normal Lean text-built .olean files, without reencoding. The destination artifact tree must contain the ordinary upstream Progred package artifacts too: Lean chooses a package root by namespace, not a per-module fallback through later LEAN_PATH entries. Use a separate disposable complete artifact tree (copy original upstream artifacts except the replaced module), or a correctly managed package build tree. Do not overwrite a different module accidentally. The CLI refuses existing output paths.

The same explicit CLI compile command accepts ordinary INPUT.lean with optional --root DIR, using Lean's normal source compiler frontend unchanged. The dedicated compiler-GID check/compile does not read a .lean copy or reparse source text. Existing source snapshots cannot be compiled directly; use import-authoritative instead. Full mixed-source Lake dependency discovery, live incremental compiler service, arbitrary structural authoring, and native C/link driver parity remain follow-on steps.

## Native regression

.github/workflows/progred-lean-authoritative.yml builds actual progred_lean, headless editor and production libraries. It imports the actual editor module Progred/Toolpaths.lean using the production CLI; exercises genuine native Slim layout, source disclosure, pointer, keyboard, ordinary Undo/Redo and Save; checks edited tolerance 1e-12→1e-8 directly changes checked unitDirection false→true. It also proves generic natural 7→8, zero-editable-token modules, old snapshot compatibility, invalid spelling diagnostics, exact unchanged/edited clean export, duplicate authority rejection and real .olean import by ordinary Lean, including stock/sweep/path downstream tests. Existing verified previous study used the same graph/compiler/ordinary editor pathway; production generalization is verified by this dedicated CI, not inferred solely from the earlier isolated result.

The compiler code is native-only CLI/library code. The browser build's lightweight LeanData fold metadata does not import the native compiler. Standard imported source snapshots are unchanged.
