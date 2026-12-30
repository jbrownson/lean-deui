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
verified computed authoring workflow. Static libraries remain a separate
read-only data format; eligible computed source can be reused through the
explicit bounded portable library format below.

## Reuse a computed projection in another document

The travel-time projection above is also a reusable, **bounded portable
projection**. Its consumer owns the records and their values; the library
owns the shared kind, field identities and projection function.

1. In the working notebook, select a Stop instance and choose **Edit →
   Use Bounded Projection** (Ctrl/Cmd+Shift+V). This marks the actual kind,
   not the whole editor. Its supported function is checked and evaluated
   by the bounded portable evaluator. Unsupported source gives a
   diagnostic rather than falling back to the native compiler.
2. **Navigate → Edit Kind Definition**, then **File → Export Definition
   as Library…** (Ctrl/Cmd+Shift+W). Choose a fresh
   `Stop.portable.gid`. Export retains exactly this kind's self-contained
   source closure, including actual helper/field IDs; it does not copy
   the notebook's instances or unrelated definitions, or change the
   working file. Ordinary static definitions still export as
   `.library.gid`.
3. In a new notebook choose **File → Attach Library…**
   (Ctrl/Cmd+Shift+A) and select `Stop.portable.gid`. Create a Stop from
   the normal picker, enter minutes 30, copy the instance and edit its
   minutes to 45. The two totals are 35 and 50. The library's source
   definitions are read-only in this notebook; the instances' actual
   fields are editable. Attachment is one Undo/Redo step including
   source attribution. Save the consumer as an ordinary `.gid`.
4. Open `Stop.portable.gid` itself in another editor window/instance
   (or save the consumer before opening it). Its descriptor points to
   the actual editable source kind. Select that reference and use
   **Navigate → Go to Definition** (Ctrl/Cmd+G); follow the kind's
   projection reference to `routeLayout` the same way. Change the
   helper literal 5 to 6, and Save the source. No native evaluation
   runs inside this source-only file. Back in the consumer, choose
   **File → Reload Libraries** (Ctrl/Cmd+Shift+E). Its values are still
   30 and 45, but the totals become 36 and 51.
5. If you make the helper incomplete (for example, Cut the selected
   literal as a graph value with no text selected), the source can
   still be saved as an editable draft within its descriptor envelope.
   Reload in the consumer refuses the invalid function and retains
   the last accepted source, outputs, document and history. Undo the
   source edit and Save, then Reload again. Opening the saved consumer
   in a new session revalidates its declared library before installing
   it; an invalid attachment is not silently installed.

The consumer saves an ordinary **portable libraries** reference with the
source path, root kind ID and profile, not a copy of the library cells.
The native cell browser identifies the originating portable file. For
sharing, give the recipient the portable source file and let them attach
it at their own local path. A source update is explicit: Reload checks
the file again with stable identities; it does not follow a new library
through some ambient name or dependency.

### What the first portable profile supports

Portable v1 checks an ordinary graph `Value → Value` projection.
It supports typed lambda, let, application, conditional and acyclic
helpers, values/lists and exact field identities, with fixed contracts
for `add`, `less`, `equals`, `show`, `not`, `field`, `part`,
`count`, `content`, `hasField`, `elements`, `length`,
`row`, `column`, `words`, `faint`, `indent`, `center` and
`border`. It does not run arbitrary Lean, recursion, IO, asynchronous
drawing/resource requests or borrowed/nested file dependencies. Only
the bounded evaluator executes imported portable projections. In a
consumer with portable attachments, native compiler-based picker hints
are conservatively unavailable; ordinary graph offers work.

Current limits include 256 KiB per portable source file, 4,096 source
cells, up to eight marked kinds (local plus attached), 8,192 total
attached portable source cells, 64 record occurrences per kind, 1,024
list elements and 16 KiB of text per supported value. A whole pass has
shared record-discovery and decode/evaluation work budgets. Disjoint
static libraries can coexist with portable references (at most 16
explicit files in such a mixed consumer); legacy unvalidated library
path lists cannot mix with them. Ordinary static-only attachment is
unchanged.

These are deliberately conservative typed/work/shape and source-ownership
checks, not a universal untrusted-GID parser, process sandbox, wall-clock
or memory guarantee. Ordinary local computed projections can still use
the existing trusted native compiler. A `.portable.gid` source must keep
that source-only filename policy even while incomplete; renaming the
descriptor or saving through an ordinary alias does not authorize native
execution.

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
not use the replay or any authoring script at runtime. The additional
`computed-projection-test` uses two independent disk-backed native editor
instances and checks the exact export, attachment, readonly source,
physical input/helper edits, failed Reload, repair and consumer Save/Open
workflow above. It separately challenges all 19 primitive contracts and
the actual bounded host refusal paths. These are headless native replays,
not physical desktop/window or general Lean-execution tests.
