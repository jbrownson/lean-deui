# Grow a kind from a record

Structured editing does not have to begin with a programming language or a
schema design. Start with a plain record, add some fields, and give that
structure a reusable name when it proves useful.

**Try it with a field notebook.** The acceptance replay below writes
`.lake/build/field-notebook-evidence/field-notebook.gid` in the build
directory. File → Open that ordinary GID authored through the editor's own inputs. It contains
three records that share one kind, `Stop`. Each has a place, duration and
ordered equipment list. Every field is editable where the projection
presents it. There is no field-survey code in the application.

To make such a document from an empty editor:

1. Make an ordinary notebook entry and choose a record (`{`). Give it a
   few names and values just as you would in a note. A list can contain
   values or references to other cells.
2. Select the whole record (Edit → Select Parent, Ctrl/Cmd+U, from a
   field). Choose **Edit → Create Kind from Record…** (Ctrl/Cmd+Shift+D).
   Enter a name. This creates one normal kind definition whose fields are
   the existing label IDs; the selected record becomes the first instance.
   Other records, even identical ones, are not implicitly converted. A
   selected cell reference names one shared record; creating its kind
   changes that definition, so its other references still show that same
   record. Folded references stay selected and are not forcibly unfolded.
3. Select a field or the whole instance, then **Navigate → Edit Kind
   Definition** (Ctrl/Cmd+Shift+P). This follows the real `isa` reference to
   its definition even when the current projection does not show that
   field. The definition has ordinary editable fields for its layout and
   offers. Initially no custom layout is supplied; the ordinary kinded
   record is already fully editable. A layout built with e.g. `row`,
   `column`, `faint` and `part` can rearrange the existing fields without
   changing them. Use Back to return to the same instance.
   For live authoring, **Navigate → Edit Kind Beside**
   (Ctrl/Cmd+Shift+J, also in the selected occurrence's Actions menu)
   opens that same local definition in the adjacent pane and leaves the
   instance in place. Switch to the source pane, edit any ordinary layout
   field, and watch both original instances update in the first pane.
   Undo/Redo and Back are the ordinary graph and view operations, not an
   independent projection editor. Existing pane inspection presets stay
   independent. Imported kinds are not offered as editable targets.

4. Add a peer record and type the new kind's name; choose the **new** record
   offer (not the definition reference). The kind's existing label IDs
   are the slots of the new record. A direct authored layout opens its
   first declared `part` before the remaining fields; Tab navigates the
   actual laid-out slots.
5. Edit the kind definition from any instance. All instances see the
   same projection. This is shared graph structure, not a set of copied
   forms. Ordinary undo and redo, Save and Open all work.

For an independent source view, use the Plain or Raw presets. Choosing a
kind does not establish type constraints on arbitrary record fields.
Computed projections in particular may not possess a layout before their
inputs are known; the ordinary declared field order is the fallback.

## Give a kind a computed projection

The projection field can also hold an ordinary graph function from a record
(`Value`) to a layout (`Value`). It is not limited to a static arrangement
of parts. Try a travel-time summary:

1. Make a fresh `Stop` kind from a record with `stop`, `minutes` (30)
   and `gear` fields. Copy the instance and change its place name. Leave
   the new kind's projection empty rather than creating the static starter.
2. **Navigate → Edit Kind Definition**. Select the actual projection hole
   and choose a `lambda` record from its picker. Name it `routeLayout`,
   add the parameter `rec` with type `Value` and set its return type to
   `Value`.
3. In the body choose `column` and author three children: the editable
   `part` of the kind's actual `minutes` field, a `faint` caption
   `Total including 5 min buffer`, and `words` of the computed total.
   Use ordinary call pickers and select the local `rec` binding and the
   declared `minutes` field, not their names as text literals.

   This is the resulting expression's structure (an illustration to read,
   not source text to paste):

   ```text
   rec ↦ column [
     part minutes,
     faint "Total including 5 min buffer",
     words (show (add (count (field rec minutes)) 5))
   ]
   ```

4. Back returns to both live records, each showing 35. Edit one record's
   minutes to 45; only that record's computed total becomes 50. Undo and
   Redo work normally, as do Save and Open of the entire graph.

The function and its references belong to the document; the editor compiles
the existing graph expression and derives a layout for each record. The
actual blank-graph native acceptance checks both an independent compilation
of the authored function and the editor's per-record results. It also
checks exact stable field and binder identities, one-step input edits,
Undo/Redo and Save/Open. Run it with
`.lake/build/bin/progred_play computed-projection-test`. This is one
verified computed authoring workflow; executable projections are distinct
from the deliberately static, read-only library attachment format.

## Boundaries and laws

The command requires a populated untyped record, selected as a whole.
It refuses an existing or malformed `isa` and imported read-only storage.
The prompt captures the actual path, storage location, and record value;
accepting a stale draft makes no document change, even if a reference was
retargeted to a different cell containing the same value. The normal system-supplied fresh ID is
checked against definitions and existing mentions, so an unrelated bare
reference cannot be resolved accidentally. One Model.write installs the
definition and assigns the kind to the existing record. No old field
definitions, nested list positions, or values are rebuilt.

- `KindAuthoring.labels_perm`: the kind's ordered field list includes
  exactly the original field IDs.
- `KindAuthoring.definition_fields` and `definition_kind`: the new
  definition stores those IDs as ordinary references and itself has the
  ordinary definition kind.
- `KindAuthoring.instance_field` and `instance_kind`: only the kind marker
  is added; every other field reads exactly as it did.
- `KindAuthoring.preferParts_mem`: entry order favors the declared parts
  of a directly readable authored layout without introducing or losing
  field IDs. Plain, Raw, hidden, and unavailable-layout presentations
  fall back to declared order.
- `Model.defineKind_stale`, `defineKind_retargeted` and `defineKind_readOnly`: rejected drafts
  preserve the document. The commands and prompt are covered by the
  editor's normal `ValidStep` and scene derivative laws.

## Verification

```sh
lake build Progred progred_play
.lake/build/bin/progred_play kind-test .lake/build/field-notebook-evidence
.lake/build/bin/progred_play smoke
.lake/build/bin/progred_play .lake/build/field-notebook-evidence/field-notebook.gid walk
```

The first command-line replay runs the same native Window and Outside
editor used by the application, including actual menu, prompt, pointer
and keyboard events. It authors the notebook from scratch, checks exact
document/history effects, stale/refused cases and folded shared identity, changes its shared
projection, saves and reopens it, and optionally writes its actual
laid-out Scene packets plus the authored GID. The application does
not use the replay or any authoring script at runtime.
