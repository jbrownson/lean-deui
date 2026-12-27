# Check the current Lean graph in the native editor

An open authoritative Lean GID (not an imported source snapshot) has
**Edit → Check authoritative Lean document…** (Ctrl/Cmd+Shift+K).
Confirm the trusted check explicitly. Lean elaboration may execute
compile-time code; only check a graph and imports you trust.

The editor sends the current unsaved graph, not its last saved file,
to a separate process of the same native executable. The checker
decodes actual stored Lean Syntax and runs the direct frontend. It
does not parse exported text or write a compiled Lean module. The
native action has bounded graph/diagnostic transfer and a 60-second
worker time limit; longer checks may use `progred_lean check --trusted`.
It is an explicit synchronous action, not typechecking on each key.

The result card distinguishes successful elaboration from rejection and
shows error/warning/information counts. A successful elaboration with
warnings is not a proof-clean assertion (for example a `sorry`
warning remains visible). Open a diagnostic for its actual compiler
message, copy the message, or jump to the canonical declaration when
the direct compiler mapped its source location to a real active
command. Foreign, structural and otherwise unmapped diagnostics do
not gain fabricated navigation links. Back returns to the previous
reading location. The report is transient: closing it or navigating
away leaves no persistent, potentially stale validity badge. Check
again after edits. No graph content, undo/redo or saved file changes
are made by checking.

This is a native authoritative workflow, separate from optional
browser demos and ordinary imported source snapshots.
