# Split source capture from the authoritative decoder

The staged root proof established that the actual exporter can be stored only
as `.lean.gid`, but the approved text seed still imported 16 implementation
modules. Its canonical `LeanAuthoritative` module also imported `LeanImport`
solely for two capture/projection functions: `heading` and `toEditor`.

These exact 5,091 bytes of code now live in `LeanAuthoritative.Capture`, in
the same namespace. Actual source capture/import call sites import that module
explicitly; `LeanInsertion` explicitly imports the existing projection helper.
Decoding, AST seals, anchor/source order, contextual numeral validator and
direct elaborator all remain in their existing canonical modules. There is
no duplicate decoder, weakened extraction route, external binary dependency,
new tracked text twin, or change to any existing GID authority. Existing
clients using the capture functions should import `Progred.LeanAuthoritative.Capture`
(or the ordinary `Progred` aggregate).

The measured actual Lake ModuleSetup `importArts` closures, not just source
text import guesses, reduce from 16 modules / 287,625 source bytes to 15 /
272,175 bytes (5.37%). Both Stage0 and Stage1 omit `Progred.LeanImport` and
`Progred.LeanAuthoritative.Capture`. Native size gains are small (144,424 B
Stage0; 1,240 B Stage1) because Lean's runtime dominates; the actual value
is unblocking a real module's future sole GID authority without a circular
build dependency. It does not mean the remaining seed is fully bootstrapped.

Scoped clean build `lake build gid_seed_export gid_build_export gidStage1Verified`
completed 48 jobs in 38.584s on the cloud Linux test host. The restricted seed
still checked the four real Stage1 Syntax commands directly before executing
the self-exported compiler root. Six production graph exports matched the
previous exact source bytes; actual dynamic syntax collision, unknown type,
sealed AST edit, restricted target and contextual numeric merge all rejected.
Separately stock-compiled Stage0 vs verified Stage1 inputs had identical
`.olean`, `.ilean` and generated C. The ordinary capture/edit UI remains
on the canonical functions; full editor cold acceptance is a separate gate.

The next potential split is to move parser capture/authoring-only functions
from `LeanCompile` or `LeanSyntax` when actual dependency and callers justify
it. Do not split/duplicate the validation kernel simply to reduce the number
of text modules. This study does not propose mandatory downloaded binaries,
new system dependencies, or an alternative launch command.
