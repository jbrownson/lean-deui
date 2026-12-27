# Mixed text/GID Progred compiler pilot

This is a reproducible, native study of using authoritative GID as the sole source
for actual implementation modules. It does not replace Lake's native C/link
driver or imply arbitrary stale downstream artifact compatibility.

The tested sources were the three actual modules from
`1c30609006e8c4f6db0e87a42b276d66f58c4ec5`, with the newer trusted native
authoring frontend. The selected graph import chain was
`Progred.LeanData → Progred.Builtin → Progred.Display`. The planner reads actual
decoded stored header imports, rejects duplicate/cyclic selections and cached
external artifacts whose transitive imports hide a selected module, and picks
a deterministic order. It does not parse the source text on the GID compile
path.

## Observed native results

| actual module | source bytes | pretty GID bytes | compact GID bytes (approx.) | direct compile seconds |
|---|---:|---:|---:|---:|
| LeanData | 13,098 | 13,593,118 | 3.51 MB | 2.97 |
| Builtin | 32,920 | 23,546,549 | 7.45 MB | 10.04 |
| Display | 30,923 | 29,771,289 | 8.37 MB | 14.43 |

The three fresh direct module artifacts came solely from the selected GIDs.
728 actual external upstream module headers were checked. Fresh ordinary
`ProjectionFields.lean` and `Spec.lean` compiled against those artifacts;
the existing `Progred/Axioms.lean` guards, ordinary downstream proof checks and
six runtime guards passed. Logical declaration comparison with independently
stock-compiled exact text exports under matching synchronous frontend options
was exact for all 1,186 declarations, including compiler-generated auxiliaries.
Default asynchronous Lean builds may generate different auxiliary names.
Rebuild affected downstream dependencies, and do not assume arbitrary stale
binary artifacts or byte-identical .olean files.

Current graph overhead is real: the three pretty GIDs total 66.91 MB for
76,941 source bytes. Typed compact formatting reduces this to 19.32 MB (71%
less) without changing graph identities, positions, complete syntax, or clean
source export. It does not yet establish a compile-time speedup. Capture and
planner/decode times are substantial, and a header index or a compact
representation could help future builds.

## Reproduce in a disposable copy

Use the pinned Lean 4.34 toolchain, a built `progred_lean` and full validated
`.lake/build/lib/lean` from the current project. Copy these six study scripts,
the selected exact module sources and ordinary `ProjectionFields`, `Spec`,
`Axioms` sources to a disposable workspace; copy the complete built package
artifact tree. Never remove source or artifacts from a working project.

Capture each selected module with
`progred_lean import-authoritative Progred/M.lean Progred/M.lean.gid --trusted`,
export to a separate file and compare exact bytes. In the disposable workspace
only, move the three selected copied .lean sources and old module artifacts
aside. Leave all upstream artifacts available.

Build the standalone planner using the same pinned native compiler and the
existing CLI's native link closure. Compile `Plan.lean` with
`lean -c Plan.c Plan.lean` under the reference Lean module path; compile its C
file with `leanc -c -O2 -DLEAN_EXPORTING Plan.c -o Plan.o`. Copy the existing
CLI `progred_lean.rsp`, verify its first object is the CLI entry point and it
contains the authoritative compiler object, replace only that first object
with the absolute Plan.o path, then link `leanc -o mixed_gid_plan @link.rsp`.
This links a study driver, not the compiled GID modules' native code.

Run:

```sh
python3 RunPlan.py --lean /path/to/pinned/bin/lean \
  --cli /path/to/progred_lean --planner ./mixed_gid_plan \
  --evidence evidence/mixed-run \
  Progred/Display.lean.gid Progred/LeanData.lean.gid Progred/Builtin.lean.gid
```

Then compile fresh ordinary `ProjectionFields.lean` and `Spec.lean` into the
disposable artifact tree, run `Probe.lean` and the real `Progred/Axioms.lean`
against that tree. For a logical declaration comparison, independently compile
the exact clean text exports in dependency order in a second disposable tree
using stock `lean -D Elab.async=false -D internal.cmdlineSnapshots=false`; run
`Compare.lean` against fresh matching-mode stock and direct GID artifacts.

Use the actual `progred_lean compact INPUT.gid OUTPUT.gid` command for compact
files (not a textual rewrite of user data). `CompactProbe.lean` checks full
graph and complete Syntax equivalence; `Measure.py` is a representation
measurement study only. The optional compact writer retains ordinary pretty
formatting as the default.
