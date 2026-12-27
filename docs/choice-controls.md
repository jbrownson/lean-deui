# Explicit drawing choices

The view is still a pure value, and a drawing is still ordinary data. A
computed record projection may explicitly declare a choice on any one vector graphic:

- field key(field) gives the field label itself as GID data.
- choice(fields, values, shape) wraps a shape. The first argument is a
  **nonempty list of field labels**, relative to the record whose projection
  produced the drawing. For example, [field key(Row 1), field key(Column 1)]
  refers to that exact cell in a structured puzzle.
- values is an ordered list of ordinary choices: a list of machine
  representable naturals, text, booleans, floats, or GID values. Lists of
  GID values may contain cell references and structured values.
- Plain clicks on the shape cycle the actual stored field through the given
  list, including the last-to-first transition. The shape's geometry and its
  display are supplied by the document, not inferred by the editor.
- A Ctrl/Cmd-click follows the source to the existing field's occurrence,
  just as on a linked drawing graphic. Hover uses the same source outlines.
- Fields remain normally editable through part and the Plain projection.
  A drawing introduces no new keyboard navigation stops.

For example, the native nonogram document puts a choice around each of its 49
tile rectangles, using the explicit row and column keys and [0, 1, 2].
The right-hand board directly edits the same marks as the structured data view
on its left. Its own Skinny functions repaint the board and recompute clue
status. **There is no nonogram-specific action in the editor.**

## Scope and edits

A choice is not an inverse for an arbitrary computation and does not execute
a callback. Graphic.read reads the unbound description. Boxed.bindChoice
resolves it using the exact record already retained with the computed projection
answer (the form itself holds only shallow child slots). It binds to the
occurrence currently being projected, by field keys, with
no reference following in the relative path. Two occurrences of the same
record kind have different bound paths. The control carries the value at that
path when it was drawn; if it is no longer present, writable, or equal to the
expected value, an action does nothing.

The values must be distinct, at least two, and include the current value.
Otherwise the shape is not a control. Missing fields are never created by a
choice; duplicate options never make an arbitrary replacement.
Numbers outside GID's representable range do not create a control.

Boxed.cyclePress uses the editor's ordinary drawing hit regions. It runs only
when no normal pointer target has claimed the press and no modifier is held.
The actual update is one Model.write, followed by clearing selection. The
normal accounted edit, save/dirty state, projections, and undo mechanism apply.
There is no retained widget state or extra undo stack; the choice is a pure
description with a deliberate document-editing affordance.

A literal/static layout does not carry the record data required to bind a
choice; wrap it in a pure record projection function to make it interactive.
An evaluated drawing is not a control over its expression.

These are conservative owner-scoped action primitives, not an arbitrary
GUI event language. They target nested record fields, not relative list
index/position paths. The current data view is the keyboard-accessible
editing alternative; graphical controls deliberately use the existing
drawing pointer model.

## Authored structural append

An existing list becomes an authoring target through a second explicit
pure layout constructor, `append item(fields, item, shape)`. As for a
choice, `fields` is a nonempty list of field keys relative to the record
whose computed projection returns the graphic. The leaf field must contain
an actual stored list. The item may be an ordinary Skinny scalar with
an exact GID representation, or an arbitrary GID value, including a
reference to an existing cell. A nonrepresentable scalar returns the raw
shape; missing/empty field paths or non-list targets do not bind a control.

The native editor allocates a new strictly later list Position using
Position.between, with an explicit checked postcondition that the resulting
ordered entries equal the entire prior (position,value) list followed by
one new entry. Existing occurrences are never renumbered, and cell identity
is not fabricated or cloned. Repeated values are allowed. Appending a
reference shares that actual definition, rather than making an implicit
deep copy.

Boxed.bindAppend and Boxed.bindControl bind the append relative to the
actual owning record; the old Boxed.bindChoice remains independent.
The native pointer action uses the existing bound choice/write protocol
with the exact old list as its expected value and just one new candidate.
Thus a stale graphic cannot append twice; after a fresh projection, a
newly bound next append may be taken. One ordinary Model.write makes the
change, with the normal undo, redo, Save and reopen behavior. A Ctrl/Cmd
click follows the source occurrence instead of writing. No callback,
widget-local state, hidden source authority or domain-specific editor
code is introduced.

The actual Evidence brief example defines a button in its own Skinny
projection to add the E4 limitation reference to Claim 1's Challenges
list. Its computed projection disables the control once the relation has
been recorded. The data list and argument-map edge/count change together.
The actual programmable slicing example defines an ordered layer-review
queue and a button appending the current selected layer index. It draws
the list and its computed count; repeated review entries are deliberately
allowed, and the review queue does not change the separate deposit preview.
Both are ordinary GID documents and their controls can be read or replaced
as authored layout expressions. A different domain may provide an
entirely different item or list target without editing the editor.

Lean laws cover exact prefix preservation, a strictly fresh position,
growth, owner-relative binding and the existing stale/writable/atomic
write and history properties. Native acceptance physically clicks each
actual laid-out domain control, follows it with Command-click, verifies
exact graph identity and old list positions, takes Undo and Redo, Saves,
creates a new document and reopens the saved document. Evidence then has
no active control, while the layer queue can append again from its fresh
bound state. Empty, missing, non-list and malformed targets and
nonrepresentable items remain inert; the original scalar-choice nonogram
regression also continues to run.

## Laws and tests

The specification surface includes the choice binding scope, membership and
writability of a successful write, rejection of stale/invalid choices, and one
undo step to the exact pre-press document. Existing press/selection and drawing
laws remain applicable; no changes are made to native rendering primitives.
