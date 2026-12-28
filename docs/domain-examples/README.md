# Progred beyond code: two actual documents

Both files in `examples/` are ordinary native Progred GIDs. Open them with the
editor (File → Open, or the Examples menu). Neither depends on a web page,
a special host application or a Python script to edit or
compute the view. The layout and domain computations are stored as editable
Skinny definitions inside each document.

## A logic notebook: `nonogram.gid`

A partially marked 7 × 7 nonogram. The editable rows and column clues are the
source of truth. The adjacent diagram is a computed projection of them.

- Click a tile in the projected board to cycle 0 (unknown), 1 (filled), and 2 (empty), or edit the underlying grid directly. Edit a clue in the data view. The board repaints and
  the constraint status changes. For instance, changing A1 from 1 to 2
  contradicts the first row's clue of 7.
- The document calls its own `runs`, `completions`, and `line status` functions.
  They enumerate possible completions of one line at a time, count runs,
  and check the clue exactly. Gold = still possible but unfinished; teal =
  complete; red = no valid completion (or an out-of-range mark).
- The original puzzle has a unique solution. The program is a line constraint
  checker, not an automatic global solver or proof that the entire unfinished
  puzzle remains satisfiable. The drawing declares generic field choices; the same marks remain editable in the numeric grid.
- Ctrl+2 selects Plain, exposing the underlying records; Ctrl+1 restores
  custom projections, Ctrl+8 selects Slim. The document itself contains its
  solver definitions, and below them the projection code.

## A synthetic evidence brief: `evidence.gid`

A compact technical research document for a **fictional** shading trial. It has
editable propositions and observations, with no claims about a real experiment.

- Each proposition has a stable cell identity, a headline, statement, and
  lists of support and challenge references. Each observation has its own
  identity, headline, statement, and method.
- On the right, a programmer-defined projection draws an argument
  map. The function `relationship` compares references as GID values; it
  does not compare text or indexes. Colored edges show actual support/challenge
  relations in the underlying graph. Diagram card captions derive from the
  editable headlines, and change when those headlines change. The map itself
  is derived/read-only, while its source records and projection definitions are
  editable; references can be navigated from the record view.
- Try clicking the E3 reference in the second proposition's challenge list,
  pressing Backspace, typing E4, and pressing Enter. The orange line moves
  from the wind observation to the short-observation card. Ctrl+Z undoes each
  edit. Typing C1 instead produces an unresolved reference: it identifies a
  proposition rather than an evidence record. Counts report relationships,
  not evidential strength or truth. A relation can be both support and challenge.
- Ctrl+G / Ctrl+Shift+G navigate the actual underlying cell / its uses.
  The Plain projection exposes the records; custom projection renders the
  editorial view plus the graph. The graph labels use observation/proposition
  ordinal positions, deliberately not fabricated identity names. For the
  actual named identities, see the editable reference cells at left.

The two examples demonstrate that general hierarchical and relational
structures can live in the same editor, and projections themselves can be
written using the editor's own language.

## Implementation and verification

The `make_*.py` files, `gid_builder.py`, and `ids.json` are authoring conveniences
only. They generate ordinary GID files, using stable random cell identities.
The native editor never runs these scripts. A user can modify every definition
in the GID itself and save using the normal File menu. The authoring scripts
read builtin identities from the Progred checkout. Set `PROGRED_ROOT` to a
different checkout if necessary.

`tests/check.sh` uses the built native `progred_play` executable. It checks:

- Real GID parsing, projection execution, and absence of reported diagnostics.
- Nonogram initial 1/14 completed lines, 0 contradictions; a real A1 edit
  changes this to 0/14, 1 contradiction; undo restores the initial status.
- Complete assignment satisfies all 14 lines, with zero contradictions.
- Evidence initial 5 supports, 1 challenge, 0 unresolved references.
- A real reference deletion/replacement removes and reinstates a challenge;
  undo restores the original relation. An invalid reference increments
  unresolved count. A headline edit updates both the editable source and
  the graphical card.
- View switching between Plain and custom; `unwind` reports exact document
  equality after taking all edits back for each document.

`tests/capture.sh` is an optional native GUI screenshot tool for the project's
headless Xvfb setup. The actual editor is used, not a reconstruction.

## From ad hoc data to a reusable kind

[Field notebook](../kind-authoring.md) demonstrates a third, ordinary
non-programming document made entirely with native editor input: start
with an untyped record, create its shared kind, author a projection from
the actual field identities, then add more instances and edit the shared
layout. Run the documented replay and open its resulting GID in the
local build directory to try the result.
