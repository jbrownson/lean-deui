
# Native authoritative Lean GID editing

Progred supports two different Lean source documents:

- Imported snapshot: the existing progred_lean import command preserves source and its syntax-reading projection. Its check command re-elaborates exported text through the normal Lean frontend. It remains useful for browsing existing source, including the browser source-reader fixture.
- Authoritative .lean.gid: complete pre-expansion Lean Syntax is stored in the graph and rebuilt directly for the real Lean header/command elaborator. Lean still does the ordinary dependent elaboration, macro expansion, tactics and proof checking. There is no source-text parser on the GID-only compile path, no second source-language implementation and no hidden duplicate source string.

The normal native File → Import and trusted Lean workspace now capture ordinary compilable source as authoritative GID directly (see [native source workspace](native-source-workspace.md)); failed capture opens an explicitly non-authoritative exact reading snapshot. The native editor opens authoritative GID as an ordinary document, draws its actual code with the existing Slim source projection, and initially folds the complete compiler AST and source-order metadata. It does **not** continuously check Lean proofs as you edit; its native window title makes that clear. Use the explicit trusted check/compile commands. The browser imported source fixture remains a snapshot, not the native complete compiler frontend.

## Get started

Use the project's pinned Lean toolchain and ordinary native screen build prerequisites (see main README). In the checkout:

    lake build progred_lean progred

The CLI alone can be built without the native screen headers:

    lake build progred_lean

Import a trusted Lean module with its ordinary upstream .olean dependencies available in the project's Lean path. The module name is inferred from the actual input path relative to the current directory, just as Lean does; optionally specify --root DIR. For example, while keeping your original text untouched for explicit migration:

    .lake/build/bin/progred_lean import-authoritative Progred/Toolpaths.lean /tmp/Toolpaths.lean.gid --trusted
    .lake/build/bin/progred
    # File → Open /tmp/Toolpaths.lean.gid

The graph contains full module header, actual syntax with source spans/hygienic names/preresolution, durable command and source-anchor identities and authoritative byte chunks in real source leaf fields. Inspect ordinary Raw/Plain or expand a declaration's **Syntax** disclosure to edit supported spelling fields. The readable formatted view updates from the graph, not a second display text file. Save/Undo/Redo use normal editor operations. In the native Slim view, hold Ctrl (Command on macOS) and click a visible editable numeral or identifier. The highlighted run leads to the existing live spelling field in an ordinary focused pane, not a copied text buffer or an inline caret. Edit normally, then use Back (Ctrl/Cmd+[) to return to the declaration. No raw syntax disclosure or long scroll is needed. Unknown, fixed, retired, stale, ambiguous, sliced or elided source is not an editable link. The exact source tree remains available for structural inspection and editing; compiler Check still validates all authoritative edits. The compact selectable **Outline label** affordance reveals the declaration's independent notebook label from import when selected; it is not a second declaration heading. For an ordinary named declaration, fresh import uses the actual captured Lean declaration keyword and identifier, even when a docstring or attributes precede them; an unfamiliar or anonymous command uses the existing fallback. Changing a Lean identifier updates actual projected code and compilation without silently rewriting that label. Previously saved graphs and their custom/imported labels are not migrated implicitly.

### Read and edit real numeric literals

File → Import `examples/NumericMath.lean` for a mathematical example.
File → Open `Progred/Colors.lean.gid` to edit the actual implementation
palette, which is now stored solely as a compiler graph. Ctrl/Cmd-click a visible editable numeric
token such as `0xFCFBF8` to focus its actual spelling field. The imported
graph keeps both the complete compiler syntax and exact source bytes; no
numeric display value is substituted for the lexeme. For example the same
natural value can be written `0x2A`, `0b101010`, `0O52` or `4_2`; the
ordinary scientific token `1.25` can be changed to `125e-2`. Check the
actual saved or unsaved graph explicitly after editing.

### Read equation definitions and equation proofs

The native source projection also recognizes genuine Lean equation
declarations, such as `Progred/Toolpaths.lean`'s `Face.inverse` or the
checked mathematical example `examples/EquationMath.lean`. Open the
ordinary source with File → Import, confirm trust, then choose the
declaration in the normal notebook outline. Each actual parser
alternative is a separate case, with its pattern, direct arrow and RHS.
Short patterns align in a readable column; the RHS moves below its own
pattern if the wider row does not fit. Inter-case comments and nested
lambda/match/tactic arrows remain part of their original regions.

A recursive equation theorem shows its statement independently of the
collapsible **Proof cases** region. A genuine dependent-arrow telescope
in its return type is separated from its conclusion, rather than
flattening a whole theorem into one long row. This describes parsed
source structure, not a claim that the proof is checked. The usual
explicit trusted Check verifies the actual whole graph.

The picker, Back, source anchor links and Undo are the ordinary editor
operations. Unsupported or malformed equation/where forms fall back to
the exact original source projection. The checked partition laws
`LeanData.equationDeclaration_bytes` and
`LeanData.dependentArrowParts_bytes` guarantee every original source
byte is retained by a successful partition; layout spacing is derived
display rather than rewritten source.

Current bounded editable tokens:

- Original single-chunk Lean numeral tokens of actual numeric parser kind: decimal, hexadecimal (`0x` or `0X`), binary (`0b` or `0B`), octal (`0o` or `0O`), and genuine underscores allowed by the pinned Lean number lexer and decoder. Actual scientific-kind tokens also support decimal point and `e`/`E` with optional exponent sign. Typed numeric authoring is bounded to 128 characters per token and a written scientific exponent magnitude of 300. Unchanged tokens retain every byte of the original lexeme; replacements must remain one valid token of the same Lean parser kind (for example, hex to decimal is permitted within numeral kind; numeral to scientific is not). The editor obtains its typed value from Lean's own decoder. The direct compiler and ordinary export also verify the actual numeric lexer consumes precisely the anchored source extent, without term or command parsing: a valid isolated decimal spelling cannot silently absorb adjacent projection syntax. Larger/unsupported originals are still exact, readable, fixed, and directly compilable. Signs in prefix operations are separate syntax, not part of the numeric token.
- Original, single-component ASCII identifiers with exact original source spans and empty preresolution, under known ordinary declaration and term parser nodes. Unchanged plain names retain their original bytes. An edited name must use Lean's explicit quoted-identifier spelling, such as `«renamedValue»` or `«if»`. The inner name starts with a letter or underscore, continues with letters, digits, underscores or apostrophes, and is at most 128 characters; the anonymous placeholder `_` is excluded. Qualified, hygienic, preresolved, detached/recovered, custom syntax and quotation identifiers are not inferred or rewritten. The actual compiler `Syntax.ident` gets its raw source slice and semantic `Name` from the same edited spelling. A quoted name conflicting with an active syntax token is refused before command elaboration by an exact lookup in Lean's current token table, without source parsing.

A supported edit changes only the actual graph spelling field. Identifier edits operate on one declaration or reference occurrence at a time; they are not a global rename or scope-aware refactoring. Independently edit linked uses as needed, then explicitly check the whole graph. A malformed token is rejected at its stable source anchor; other arbitrary raw edits may be rejected as unsupported. The imported graph still retains all other complete compiler syntax. This is a constrained direct-frontend milestone, not general editable Lean syntax categories, a complete Lean server integration, or a full native code-linking build replacement.

Check and export the saved graph:

    .lake/build/bin/progred_lean check /tmp/Toolpaths.lean.gid --trusted
    .lake/build/bin/progred_lean export /tmp/Toolpaths.lean.gid /tmp/Toolpaths-export.lean

Export is read-only (no elaboration/IO execution of Lean source). Unchanged source exports exactly original UTF-8 bytes; validated edited spelling is exported directly, without metadata forced on collaborators. A normal Lean user can compile checked, supported edits exported as ordinary .lean; an unchecked or semantically invalid graph is not a promise of a successfully compiling export. The trusted direct check is separate from byte export. Exporting/reimporting plain text does not preserve arbitrary GID identities/metadata.

## Bounded structural declaration removal

A newly imported authoritative module can also permit one structural deletion: its original last non-EOF command must be a plain ordinary value definition with an actual supported Lean parser shape (simple name, no modifiers, binders, universe/termination/where/deriving arguments, and an ordinary name/literal/parenthesized/application body). The native import prints when this permission exists. There must be no owned comments or ambiguous trailing trivia. Scope/notation/macro/attribute/custom commands are not eligible; other structural insertions, deletion of earlier declarations, and reordering are refused by the authoritative decoder.

To use it, select the declaration's notebook entry itself (Select Parent, Ctrl+U, until the entry is selected), then Backspace. This is the usual graph list occurrence deletion, not a separate source-text action. Undo, Redo and Save remain ordinary graph operations. The direct compiler validates the original guarded command order, complete stored syntax and exact source-anchor ownership, removes that command from the active module, and collapses only its owned trailing source range. Stable surviving cells, list positions and source anchors keep their identities. Clean text export omits the removed declaration and preserves every earlier byte; check/compile remain direct, without parsing source.

The removed cell definition itself is retained by ordinary graph occurrence semantics; this is not garbage collection or a promise that removed content is erased from the saved GID. The module's exported interface may intentionally change, so build dependents again. Earlier surviving commands were elaborated before this final declaration. No general dependency-aware removal/refactoring is claimed. Older authoritative graphs without the explicit import-time removal guard keep their existing fixed-order behavior.

## Bounded typed trailing declaration insertion

The native authoritative library also constructs a fresh simple Nat declaration directly from a typed request. It does not parse a pasted source fragment. For example, from an authoritative module containing only ordinary definitions and theorems under the default implicit Init header:

    .lake/build/bin/progred_lean append-nat Original.lean.gid Expanded.lean.gid newValue numeral 21 --trusted
    .lake/build/bin/progred_lean append-nat Expanded.lean.gid ExpandedAgain.lean.gid nextValue succ newValue --trusted --compact

The semantic name input is a simple ASCII identifier component without quote delimiters. The builder chooses explicit canonical Lean quoted spelling, builds actual Lean command Syntax with source anchors, and constructs exactly the same source from typed tokens. The successor form requires a preceding declaration of actual Nat type in this module. Both original and expanded modules must elaborate with no errors or warnings; name collisions, unsupported headers, scoped or custom command contexts, modifiers, non-whitespace terminal trivia, missing LF ending and retained removal tombstones are rejected rather than guessed. This pilot is deliberately not general command insertion, source import, code-generation machinery, a compiler refactoring service or a claim of universal Lean syntax coverage.

Insertion preserves previous command and source anchor identities and list positions, adds fresh owned cells and retargets the existing end-of-input block. The prior source remains an exact byte prefix. The ordinary authoritative guard is regenerated only for the new eligible tail. The native API validates the resulting graph using the same decoder and actual Lean elaboration. The optional compact flag changes GID formatting only, never syntax or source. Importing consumers must be rebuilt when their module interface changes, as for normal Lean code.

The regression tests the native API's output as one ordinary atomic editor model transaction per insertion, exact Undo/Redo and Save, independent stock-captured Syntax and source positions, clean text export, direct .olean output and real downstream proofs. The native editor also exposes **Edit → Append Nat declaration…** for eligible authoritative graphs. Its transient typed form accepts a semantic declaration name and either a decimal Nat (1–18 digits) or a successor of an existing simple Nat name. The form invokes the same checked native builder; the graph is changed only by its successful atomic transaction. The CLI and native typed API remain available. Existing graph snapshots and ordinary editor behavior are unchanged.

## Scalable compiler metadata as ordinary graph cells

New native imports store complete sealed per-command compiler syntax in
ordinary referenced GID cells (EditorSyntax2). The reference occupies the
same metadata slot; original declaration cells, source anchors, their
occurrence paths, and list positions do not change. This avoids constructing
huge invisible derived layout trees for inline metadata even when the
ordinary source projection is folded. Use **Browse Cells and Libraries**
to inspect a compiler cell and **Open definition** or Raw GID to see the
complete stored value. Compiler validation still checks its existing
structure guard; direct unsupported edits and cycles are rejected.

Previously saved EditorSyntax1 documents open, export and compile directly
without migration. For explicit migration of an existing authoritative
graph, preserving the original graph identities without recapturing source:

    .lake/build/bin/progred_lean detach-compiler Original.lean.gid Detached.lean.gid

This creates a new output, checks the exact direct Syntax, bytes and anchor
identities, and refuses an existing destination. It never reads ordinary
source or runs Lean elaboration. A migrated graph remains a normal GID
document. Its full-ID textual storage size is essentially unchanged;
detachment optimizes derived layout and memory rather than compressing the
graph. CLI import-authoritative still produces the compatible V1 form.

## Checked adjacent equation moves

In the native editor, focus an ordinary top-level equation declaration
through the Outline, then **Edit → Swap adjacent Lean equations…**
(Ctrl/Cmd+Shift+M). This action moves the two *existing* genuine parser
clause values at their list slots, retaining their nested graph values,
positioned children, exact source spellings, and original anchor IDs.
Only the selected command's compiler Syntax, its existing structure guard,
and the module's source-anchor order are reconciled. No unrelated module
re-import or new cell identity is needed. The mathematical case projection
reads the actual updated graph.

The bounded trusted child uses the real Lean parser for exactly the
selected command, in its preceding direct elaboration context. It first
checks that the parsed command shape and canonical source ranges are the
precise expected permutation, and then elaborates each command once
through the normal direct compiler. The final stored graph must decode to
exactly the Syntax that was elaborated. Other commands' stored Syntax
remains authoritative; routine Check/compile still do not reparse source.
The native host independently checks the returned graph's scoped changes
and only commits it if the current generation and document revision still
match. Escape or failure keeps the unsaved graph and history unchanged.
One successful swap is a normal graph Undo/Redo step.

Currently the selectable subset is immediate recognized equation clauses
with whitespace-only ambiguous gaps; comments between clauses are
refused rather than misattached. This is not arbitrary match or binder
insertion, and successful elaboration does not imply semantic equivalence
under reordered overlapping patterns or guarantee external dependents.
The actual regression moves independent cases in `Toolpaths.Face.inverse`,
checks its original involution law, moves mathematical cases, and rejects
an overlapping wildcard order with Lean's genuine redundant-alternative
diagnostic. Exact ordinary export and downstream direct and stock builds
are checked separately.

## Native ordinary Lean export

Use **File → Export Lean Source…** (Ctrl/Cmd+Shift+X) on the current
compiler-authoritative document. This is a separate non-mutating command:
the current graph remains the document, including its file, dirty state,
undo/redo, revision and selection. A native save-style file dialog (or the
same in-window path fallback) chooses a **new** local `.lean` filename.
Existing paths, including symlinks, are never replaced by export. The
native publisher writes and syncs a private sibling then atomically links
it into a fresh destination, so a racing writer cannot be clobbered and
partial source is never visible at the requested filename. An export
does not automatically publish externally.

The payload shares the CLI's direct authoritative decoder and actual Lean
numeric lexical extent checks; invalid seals, graph/source order or
edited numeric token boundaries are rejected. Ordinary text is not
reparsed and trusted compile-time code is not executed by export.
Elaboration (including contextual identifier checks, scope and proofs)
is a separate **Check Lean** operation. The native regression exports a
dirty actual Progred implementation and an edited mathematical module,
compiles the resulting ordinary source with stock Lean, checks downstream
proofs, rejects a contextual number merge, and exercises invalid/path
cancellation, exact saved/dirty states, and the no-clobber publisher.

## Checked equation insertion

**Edit → Insert Lean equation…** (Ctrl/Cmd+Shift+T) inserts a genuine
immediate equation before an existing case. A bounded one-line draft
begins with `|` and is parsed by Lean, not a second syntax grammar. The
selected compiler command must gain precisely one immediate match
alternative within the authored byte range; after removing it the
parser shape must exactly recover the prior command, with surviving
source ranges shifted by exactly the inserted bytes. Only after that
structural check may the selected command elaborate. This catches
drafts that attempt to introduce another clause or alter an enclosing
declaration.

All old positioned alternative values and anchor identities remain.
Only the new clause and exact cloned whitespace separator obtain fresh
anchors. The stored selected command and source order are reconciled
against real compiler Syntax, and the final direct decoder must match
the elaborated candidate. The native host independently verifies the
fresh-anchor delta and unchanged unrelated records before one atomic
document transaction. Failed, abandoned or superseded checks never
commit. Comments with ambiguous ownership (including draft comments)
remain outside the supported subset. This is insertion, not arbitrary
binder, nested-match, or comment editing.

Regression tests insert a new operator case in actual
`Progred.Slim.Operator.ofName` and a first mathematical case in
`examples/EquationInsertMath.lean`; preserve existing cases and the
original zero theorem, reject unreachable, multi-clause and comment
drafts, edit the new numeric literal, Undo/Redo and Save/Open, and check
ordinary source export and downstream direct and stock builds.

## Checked selected-term splice

**Edit → Replace Lean term…** (Ctrl/Cmd+Shift+H) chooses an actual simple
definition RHS or an ordinary let-binding value, using real source
piece positions and exact canonical compiler Syntax boundaries. The
selected one-line term draft is only temporary authoring input. The same
native checked structural worker used for equation insertion parses the
selected command in its real preceding elaboration context. Its selected
subtree must occupy exactly the authored byte range, and all surrounding
parser constructors, siblings' spellings, names, preresolution and
canonical ranges (including nested siblings) must match the old command
after only the calculated offset shift. The rest of the module compiles
directly from stored Syntax; all commands elaborate once.

The source order is a positioned splice: remove just the selected old
contiguous source anchors, insert fresh ones at actual new parser
boundaries, preserve every surviving source/list position, and replace
only the existing selected graph slot. The native host independently
verifies the precise changed/retired/fresh sets, source export and root
metadata before an ordinary atomic graph write/delete history step.
Selected old cells are removed, not retained as hidden garbage; Undo
restores precisely those old identities and Redo restores the new ones.
A surviving graph reference to an anchor proposed for retirement also
rejects the edit rather than leaving a dangling reference.
A parser range that crosses outside a selected value, ambiguous comment
trivia, structural changes to unrelated syntax, errors in local scope or
downstream proofs, invalid lexical extent, or a trailing-deletion
ownership conflict rejects the transaction without mutation. This is a
reusable bounded graph splice mechanism; it is not arbitrary command,
binder, macro or tactic editing.

The regression replaces a genuine let value in actual
`Progred.Scrub.gain` with a different parser form and a mathematical
let value with an equivalent new expression that preserves the original
theorem. The real native menu/keyboard path, canceled and stale requests,
live newly inserted numeric token, direct check, Undo/Redo, Save/Open,
ordinary Lean export and downstream direct/stock compilation are tested.
Public scrub gestures return identical changed results in the direct and
stock builds; successful compilation does not claim semantic equivalence
of modified production code.

## Semantic ordinary definition and sequence reading

The ordinary native source projection recognizes actual
`declSig`/`optDeclSig` binder lists, `declValSimple` bodies,
`letDecl` value and continuation, `doSeqIndent` item lists, and known
direct loop/if/else and pattern-failure/continuation parser regions.
The semantic layout is a partition of the already captured parser
pieces, not another text grammar. Kernel-checked
`LeanSequence.plan_exact`, `telescope_exact`, `body_exact` and
`binding_exact` guarantee every successful partition preserves the
complete ordered leaf byte spelling, tag, original graph path and
stable source anchor. Whitespace-only boundary reflow may change
presentation, never graph or exported source.

Compact/stacked alternatives keep a definition's one real heading and
actual assignment/separator; narrow binding values indent naturally.
An ordinary `:= do`, or an actual final do-argument application such as
`:= Id.run do`, keeps its genuine heading at the signature and the ordered
body below. Pattern failure and successful continuation
have distinct parser boundaries; success resumes at the containing
sequence level, not under the failure branch. Original comment trivia
is visible; unfamiliar syntax and ambiguous boundaries fall back to
normal exact source reading and Raw. Only already authorized live
source tokens receive ordinary graph edit links, so a readable region
is not a claim of unrestricted structured Lean editing.

Actual saved Progred.Scrub and Completion graphs and the checked
`examples/SequenceMath.lean` regression exercise wide/narrow real
layout, true scope indentation, complete comments/separators, linked
numeric edit, direct check and exact Undo; bracketed do syntax remains
ordinary source. Existing term-splice graph format is unchanged.

## Checked term context

Select a live scalar source token in the native semantic projection or
its source-backed field, then use **Check authoritative Lean document…**
(Ctrl/Cmd+Shift+K). Confirm the existing trusted check. A successful
direct compiler check can show the selected token’s actual elaborated
type, expected type when distinct, and bounded local declaration context.
Binder status comes from Lean itself. Context is formatted from the
actual `TermInfo`, saved local context and metavariable state of the
checked selected command; no second parser or speculative evaluation is
used.

The inspection request carries the existing stable command/source anchor,
current document revision and fresh request identity. Only an exact
original scalar syntax span matches. Generated, missing, ambiguous or
budget-exceeded information is reported as unavailable, not guessed.
The existing proof-state check still works when a declaration itself is
focused. Current coverage is editable scalar identifiers and numbers,
not arbitrary rendered expressions or all custom syntax. Compiler
implementation details are omitted from the local context and bounded
output is marked. When an exact selected identifier use resolves to one original active
source anchor in this checked module, the result also offers **Go to
binding** or **Go to declaration**. A local binder link follows Lean's
actual reference identity and binder aliases within the selected command
to the existing source-backed field. A same-module constant opens its
canonical structured declaration after validating its identifier anchor.
Back returns to the exact source use. Imported/external definitions,
generated or unanchored syntax, numeric terms, self-links, conflicting
binder observations and exhausted inspection budgets have no invented
destination. This uses the existing explicit trusted check, not
automatic elaboration or a new source-editor mode. The displayed check
report is read-only; editing or Undo/Redo requires a fresh check, and
failed checks show no term context. The graph, Save state, history and
source bytes remain unchanged.

## Optional compact GID text

Ordinary graph Save and the CLI writer default to readable indented GID.
For native authoritative graphs, Save and the native worker/check transport
use a compact local table of at most twelve aliases for the most frequently
written cell IDs. The remaining references retain their full IDs. Selecting
by frequency in one scan and sorting ties by ID avoids all-cell quadratic
optional name discovery. Names come from stable ID suffixes, not frequency
rank; colliding suffixes are extended or left as full IDs. This avoids
large Git diffs when neighboring frequent IDs change rank. The same GID
grammar and exact graph roundtrip are
proved by `GidText.load_writeCompactSelective`; the regular reader also
accepts older full-ID and human-named representations. The CLI's explicit compact option
uses the same exact grammar without formatting indentation:

    .lake/build/bin/progred_lean import-authoritative Progred/Toolpaths.lean /tmp/Toolpaths.lean.gid --trusted --compact
    .lake/build/bin/progred_lean compact /tmp/Toolpaths.lean.gid /tmp/Toolpaths-compact.lean.gid
    .lake/build/bin/progred_lean compact-selective /tmp/Toolpaths.lean.gid /tmp/Toolpaths-selective.lean.gid

Optional explicit compact-copy conversion can omit only list positions
which are already exactly the reader's canonical evenly spread sequence:

    .lake/build/bin/progred_lean compact-selective /tmp/Toolpaths.lean.gid /tmp/Toolpaths-implicit.lean.gid --implicit-positions

Every noncanonical list retains all its explicit positions. This uses the
existing reader and preserves the exact graph, including each position,
source anchor and cell identity. It does not execute Lean source. The
ordinary two-argument conversion, import, native Save, and compiler
behavior are unchanged. The next ordinary Save of an implicit-position
copy will expand all positions again. Prefer explicit copies for interchange
or archival use; do not normalize actively edited tracked authoritative
files without accepting that Git diff churn.

The snapshot `import` command also accepts `--compact`. Explicit conversion works on ordinary and authoritative GID files, does not execute Lean source, and refuses an existing destination. Compact input loads/checks/compiles normally; cell identities, positions, tokens, exact source bytes and complete compiler syntax are unchanged. Quoted text (including its own whitespace and escapes) is not reformatted. Normal editor Save may return an ordinary non-compiler compact file to pretty formatting; native authoritative Save uses the selective compact form. The `compact-selective` command is an explicit lossless re-encoding, not a schema migration; existing inputs are unchanged. Compression is separate from this formatting option.

## Direct checked module artifact and mixed-source modules

Compilation requires explicit --trusted: Lean commands, macro expansion, elaborators and #eval may execute IO. A graph compiler document with unknown schema is refused, not silently reinterpreted as snapshot text.

When the .lean.gid is authoritative, keep no sibling .lean as competing compiler input. Compilation refuses same-stem .lean/.lean.gid authority collision in both directions. The original importer never deletes the input source; choose migration paths deliberately. To produce an actual checked module artifact in a suitable package/module artifact tree:

    mkdir -p /tmp/modules/Progred
    .lake/build/bin/progred_lean compile /tmp/Toolpaths.lean.gid /tmp/modules/Progred/Toolpaths.olean --trusted

The native compiler writes ordinary Lean .olean/IR with the logical module identity stored in the GID, using Lean.writeModule and actual full command state. Ordinary external Lean text can import it. Upstream modules stay normal Lean text-built .olean files, without reencoding. The destination artifact tree must contain the ordinary upstream Progred package artifacts too: Lean chooses a package root by namespace, not a per-module fallback through later LEAN_PATH entries. Use a separate disposable complete artifact tree (copy original upstream artifacts except the replaced module), or a correctly managed package build tree. Do not overwrite a different module accidentally. The CLI refuses existing output paths.

The same explicit CLI compile command accepts ordinary INPUT.lean with optional --root DIR, using Lean's normal source compiler frontend unchanged. The dedicated compiler-GID check/compile does not read a .lean copy or reparse source text. Existing source snapshots cannot be compiled directly; use import-authoritative instead. The [repository bootstrap](repository-bootstrap.md) now provides nine real GID-authoritative implementation modules. In the normal native Lake build, eight ordinary nonseed modules use the stored-Syntax frontend and Lake's actual module setup to emit ordinary .olean, .ilean and C artifacts, without a generated .lean source file. Stock text compilation of explicit independent exports is the parity oracle; ordinary imports, native objects and linked consumers are checked on both Linux and macOS. The sole exception is the staged exporter root LeanBuildMain: Stage0 still emits its exact textual compiler interchange source, and its verified Stage1 gate is required before the other graph modules build. Ordinary .lean modules continue to use stock Lake. Native File → Import of ordinary Lean source requires explicit trust before compiler execution; export remains a separate text interchange action, not normal build authority. Migrating the remaining textual implementation modules, further bootstrapping the compiler seed, live incremental compiler service, and unrestricted structural authoring remain follow-on steps.

## Optional stable-identity sidecar for ordinary Lean interchange

Ordinary `progred_lean export INPUT.lean.gid OUTPUT.lean` stays clean: the collaborator receives normal source, without special comments, hidden IDs or a requirement to install Progred. When identity preservation is explicitly desired, export a second, separately named file:

    .lake/build/bin/progred_lean export Interop.lean.gid exchange/Interop.lean \
      --sidecar exchange/Interop.progred-meta.gid

The optional sidecar contains the *entire* original authoritative GID graph, including projection metadata, stable IDs and possibly unused or removed cells. It is not necessary for ordinary Lean use. Share only the clean source when you do not intend to disclose that extra graph information. The suffix `.progred-meta.gid` does not establish a competing `.lean.gid` module authority.

To explicitly restore the previous graph, invoke import-authoritative with the sidecar and the same logical module and virtual filename spelling used for the original import. For example, if the original import was invoked with project-relative `Interop.lean`, run the new import with the same relative filename from the new project root:

    cd exchange
    /path/to/progred_lean import-authoritative Interop.lean Restored.lean.gid \
      --trusted --sidecar Interop.progred-meta.gid

The native importer requires exact source bytes, original logical module and virtual filename (filename-sensitive Lean macros must not silently get a different context), fresh ordinary Lean capture with exact complete Syntax/source information, and checked direct authoritative elaboration. It verifies the entire preserved graph, including IDs and projection data. Default restoration reproduces the original sidecar bytes; optional `--compact` changes only GID transport whitespace. This explicit import-validation parser step is not part of direct GID compilation.

If the source was edited, the metadata is corrupt/foreign, the filename or module changes, or actual Syntax differs, restoration refuses with an actionable diagnostic and writes no output graph. Omit `--sidecar` to perform normal fresh authoritative capture with new stable IDs. No guessed byte-position reconciliation or silent metadata fallback occurs. Use project-relative source filenames for relocatable imports; an absolute original virtual filename cannot be changed while preserving the exact graph. As with other trusted import/compile modes, the user explicitly authorizes ordinary Lean elaboration and its macros/initializers.

Regression tests include a deliberately forged graph with identical source text/module/filename and valid recomputed editor guards but a different checked actual Lean identifier and value. Fresh Syntax comparison rejects it. Clean source and restored direct module each compile and are consumed by ordinary Lean with no sidecar dependency. Edited text gets fresh IDs and changed checked semantics when imported normally.

## Fresh mixed-source project build

The native mixed-project driver builds an explicit set of modules from exactly one source authority each. Place authoritative `.lean.gid` modules at their logical paths under a source root, and ordinary `.lean` modules alongside them at **different** module paths. Do not leave both representations for a module. Provide a separately built, trusted coherent external artifact directory (the regular Lake library root is appropriate only for modules outside this selected source closure). For example:

    lake build progred_lean
    python3 tools/progred-build.py --root /tmp/project-source \
      --externals /tmp/upstream/lib/lean --lean "$(command -v lean)" \
      --cli "$PWD/.lake/build/bin/progred_lean" --output /tmp/fresh-build \
      --trusted Main.lean Progred/LeanData.lean.gid

The native planner reads actual Lean header Syntax directly from the authoritative GID and uses Lean's ordinary header parser only for text. It validates module names and source paths, rejects duplicate/competing/missing sources and import cycles, and inspects actual recursive imported .olean headers. An imported source file under the project root cannot be omitted in favor of a stale cached artifact; an external artifact depending on a selected module is refused too. Select those dependent modules explicitly as source. The implementation supports a single explicit external artifact root and the matching compiler sysroot.

The driver snapshots inputs, exact reachable artifact bundles and compiler identities, compiles selected modules in dependency order into a fresh independent artifact root, and publishes the complete result only after every checked compilation and input verification succeeds. The text frontend is stock Lean with synchronous command processing; the GID frontend never reparses source. Use `LEAN_PATH=/tmp/fresh-build/.lake/build/lib/lean lean Consumer.lean` to consume the result normally. The published `build.json` records the actual routes, imports, source and artifact SHA-256 values and timings. Existing output is refused. Source projects and the external root are not modified. --trusted explicitly authorizes normal Lean macro/initializer execution. Trusted metaprograms may perform IO; this is not a security sandbox.

This baseline always rebuilds every selected module, including dependents after an edit, and does not claim an incremental cache. External .olean files must come from one trusted coherent upstream build: Lean's module metadata does not encode complete dependency-byte provenance, so header inspection and byte snapshots cannot certify that arbitrary unrelated cached binaries were originally built together. The caller supplies that trust boundary; the driver never substitutes a local selected source with an external artifact. Compiler sysroot is the pinned trusted toolchain. This is a bounded checked .olean project frontend, not a replacement for Lake package resolution, native code generation/linking, generated inputs, build scripts or plugins.

The native regression builds actual LeanData, Builtin and Display authoritative GIDs plus an ordinary text proof consumer, verifies exact clean source export and fresh downstream ordinary imports, and separately checks that changing an ordinary upstream source invalidates an unchanged dependent authoritative GID and a now-false downstream theorem. It also fails on mixed cycles, missing/omitted/competing/duplicate sources and existing outputs. No partial artifact directory is published on failure.

## Native regression

.github/workflows/progred-lean-authoritative.yml builds actual progred_lean, headless editor and production libraries. It imports the actual editor module Progred/Toolpaths.lean using the production CLI; exercises genuine native Slim layout, source disclosure, pointer, keyboard, ordinary Undo/Redo and Save; checks edited tolerance 1e-12→1e-8 directly changes checked unitDirection false→true. It also proves generic natural 7→8, modules with zero editable numeric tokens, old snapshot compatibility, invalid spelling diagnostics, exact unchanged/edited clean export, duplicate authority rejection and real .olean import by ordinary Lean, including stock/sweep/path downstream tests. The identifier acceptance independently renames an originally quoted declaration and two uses, and an originally plain declaration and use to the quoted reserved word `«if»`, through actual editor pointer/keyboard fields. It checks unchanged stable anchors, exact stock-parsed and direct syntax/source information, exported source and direct .olean import, downstream proofs and evaluations, undo/redo/save, fixed qualified/dotted/macro syntax, malformed spellings, forbidden raw/preresolved/synthetic name shapes, and rejection of a genuinely registered dynamic syntax token without emitting an .olean. Existing verified previous study used the same graph/compiler/ordinary editor pathway; production generalization is verified by this dedicated CI, not inferred solely from the earlier isolated result.

The compiler code is native-only CLI/library code. The browser build's lightweight LeanData fold metadata does not import the native compiler. Standard imported source snapshots are unchanged.
