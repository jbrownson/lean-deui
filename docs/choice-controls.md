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

This is a conservative first primitive, not an arbitrary GUI event language.
It supports nested record fields, not relative list-index/position paths.
A future general action vocabulary might express separate choice buttons,
keyboard-defined actions, drags, or view-only annotations without guessing
inverse edits. The current data view is the keyboard-accessible editing
alternative, and toggles deliberately use the existing drawing pointer model.

## Laws and tests

The specification surface includes the choice binding scope, membership and
writability of a successful write, rejection of stale/invalid choices, and one
undo step to the exact pre-press document. Existing press/selection and drawing
laws remain applicable; no changes are made to native rendering primitives.
