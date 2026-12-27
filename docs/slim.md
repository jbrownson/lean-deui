# Reading functional structures in Progred

Progred has no code-reading mode to select. The graph is the document,
and a record's kind defines its presentation. The ordinary editor resolves
the kind's authored projection first; if none is declared, registered
native forms give the core graph vocabulary a usable presentation, then
generic kinded fields or raw primitives cover everything else. A declared
projection that fails leaves editable fields and a diagnostic, not a
different silently selected presentation.

Slim is the read-first notation of the registered Skinny function,
call, binder and evaluation forms, not a preset, parser, second language
or condition on a file's name. The actual functional structure requests
expression notation only in its own function and argument/body/type
slots. Notebook entries can request prose; custom projections draw each
of their parts in its ordinary semantic presentation. In particular,
a numeric field in a custom measurement or CAD record remains a data
field even if the record occurs as a function argument. A graph definition
can override registered kinds; its parts no longer inherit the overridden
native slot notation. A focused occurrence retains its graph-derived
slot role. A new file opens in its normal presentation.

The same window can show Lean source declarations, computed domain
projections, ordinary graph data and Skinny expressions. Plain and Raw
are deliberate inspection views of the same graph, not choices needed
to open a document. Editing, inference, evaluation, source authority
and identity remain independent of typography.

## Reading code

- Read declarations as `def`, anonymous functions as `fun`, with ordinary
  Lean binders, result types, and indented bodies. Long signatures and argument
  sequences flow at structural boundaries; successive `let` bindings align.
- Use Lean's familiar operator powers. The view removes parentheses only where
  parse association permits, not by arithmetic reassociation. In particular,
  `x + (y + z)` does not become `x + y + z`: the values may be floating-point.
  Function arrows associate right, while append and Boolean connectives use
  Lean's left association. `==` is Boolean equality, not a proposition.
- Known list transformations of computed inputs turn data-last call trees into
  left-to-right pipelines. A reference to the add function reads as `(· + ·)`,
  without constructing a separate anonymous function in the document.
- A long call, such as a machining strategy, exposes actual parameter labels
  with named-argument notation. The labels are still selectable references to
  those parameter identities. Unknown or incomplete calls expose their labelled
  fields, rather than guessing argument order.
- Quiet semantic colors distinguish binders, references, types, syntax, values
  and results. Integral Float values in expression slots read as `30.0`; the `.0` is display
  punctuation, and editing uses the literal's own stored text. Notebook prose
  can read as prose rather than as a quoted code expression.
- Evaluations read as `#eval … ↦ result : type`. Custom/domain projections,
  graphics, diagnostics, text editing and insertion marks still participate in
  the same document and selection model.

The notation is intentionally a projection, not a promise that copying its
pixels produces a complete valid Lean source file. It includes the graph's
names, types and custom domains, uses a typographic minus, and can present the
same Boolean predicate as `<` even though the evaluator elaborates it to a
`decide` expression. Lean source import/export is a separate task.

## Reading imported Lean theorems

The readable declaration itself now leads. Its signature and theorem
conclusion use a larger reading face; complete parser doc-comment regions
are subdued and simple definitions place their body at an indented parser
boundary. The **Outline label** and **Syntax** controls are compact metadata
in the footer, not repeated source headings. Select the label to reveal and
edit that actual name field, and expand Syntax to browse its source tree.
Plain/Raw display the original full names and fields.

The source reader can present the statement of an imported theorem as the
primary reading region and its proof as an indented, collapsible **Proof body**. It uses
the imported parser's declaration-value boundary, not a search for `:=`
(which can also occur inside a dependent binder or nested expression).
A successful split retains every byte of the original source, including
comments, modifiers and whitespace. Unrecognized, recovered, or
token-edited declaration boundaries fall back to the full source projection.

The source reader groups actual parser binders and the conclusion on
separate hierarchical rows when their parser structure and trivia permit.
It never hides or reorders binders. The editable declaration heading
is demoted to a selectable metadata row after the theorem, and its
syntax tree and resolved *Uses at import* references retain their
original slots and GID identities. Proof disclosure is the host record's
existing pane-local fold; click the triangle or use Ctrl-Up/Ctrl-Down
on its owner. The body contains derived presentation only. Layouts
with real editable parts cannot hide them through this control.
Folding does not edit or duplicate source, and does not consume undo. The proof body is a reading aid, not an assertion
that the syntax snapshot (especially after editing) elaborates or proves
anything. Exact source export is independent of this presentation; Plain
and Raw continue to expose the original graph.

Native compiler-authoritative documents additionally support Ctrl/Cmd-click on a visible editable numeral or identifier to focus its actual source leaf. Back returns to the declaration after ordinary edits and Undo/Redo. The addressed monospace layout is a generic projection primitive: it names a descendant by stable field keys/list positions, checks exact displayed text against the bound current record, and navigates without writing. Lean source also requires its unique active source anchor. Parser-only snapshots have no such authoring links, and Plain/Raw still expose the graph. This is direct navigation to the existing editor, not arbitrary inline source editing.

The theorem byte-recombination law and actual imported Toolpaths fixture
were tested in the isolated native theorem study: 25 declaration blocks,
four theorem partitions, exact 4,787-byte export, and multi-width
selection/navigation. The current published browser demonstration is a separate pinned release;
this document describes the current native editor.

## Confidence and performance

`Progred.Slim` contains the pure binding decisions and theorems about weaker
operands and parse association. `Progred.SlimChecks` checks actual GID syntax
classifications, pipeline detection, negative floating-point values, identifiers,
and proof axiom sets. `Progred.ViewLaws` additionally checks that flowing
application and declaration/let/evaluation alternatives retain the ordered
selection stops. The generic `Form.box_fill` and `Form.box_every` proofs cover
the new structural flow form. For its native precedence form, a call uses a bounded syntax shape (three record levels, lists emptied). An authored computed projection is matched against the complete original record, not that bounded shape. The normal root notebook still incrementally lays out independent entries; an explicitly authored notebook presentation receives its whole record.

To exercise these in the shipped editor:

```sh
lake build
lake build progred_play progred
lake exe progred_play examples/odd-squares.gid walk
lake exe progred_play examples/iop-tree.gid walk
lake exe progred_play examples/odd-squares.gid fuzz 20 1
lake exe progred_play smoke
```

`walk` checks forward and backward navigation at three viewport widths in normal projected presentation and explicit Plain/Raw inspection. The normal native app needs only `make run`; no projection argument.
