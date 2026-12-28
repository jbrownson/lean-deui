# Reuse your own graph definitions in another document

A projection is a graph value, not an application-specific form. You can
make a reusable kind and projection in a normal notebook, save it as an
ordinary GID, then use it in another notebook without copying its cells.

1. Create a record and give it a kind with **Create Kind from Record**.
   Select it and choose **Create Projection from Fields**. Navigate to
   the kind definition to edit its real layout expression. Save the GID
   as its own library file.
2. In another document choose **File → Attach Library…**
   (Ctrl/Cmd+Shift+A). Choose that saved local `.gid` file. Your current
   notebook, even with unsaved edits, remains open. The external definitions
   are readonly, and their exact cell identities become available in the
   same normal completion picker as local definitions. Create an instance
   of the kind and edit its projected parts normally.
3. Save the consumer. The root's **static libraries** field lists the
   canonical paths. Neither a copy of the definitions nor an implicit
   global registry is written to your notebook. Attaching is one ordinary
   Undo/Redo step, including library source attribution.
4. In the cell browser choose **Libraries** to inspect the originating
   file and its definitions. To make changes, open the library GID itself
   in the editor. **File → Reload Libraries** (Ctrl/Cmd+Shift+E) then
   refreshes the consumer's readonly data without changing its authored
   graph, dirty status, or history. A reload refuses to drop previously
   available cell identities; it leaves the previous snapshot displayed
   on failure.

## Explicit static data boundary

The initial attach workflow intentionally accepts self-contained static GID
definitions. It does not execute imported Lean source, graph functions,
evaluation requests, dynamic projection computations or asynchronous jobs.
A kind's projection may contain ordinary recognized layout calls, provided
the layout decodes with no pending layer requests. All referenced cells
must be in that library or the builtins. Internal cell references may be
cyclic; nested file-library dependencies are not supported. A same-name
definition with a different ID is distinct, but repeated IDs and canonical
file paths, self-attachment, malformed paths, missing files and stale
dependencies are rejected. Reload is an all-or-nothing operation; path
entries are resolved relative to the document folder when typed as relative
paths, then stored canonically.

The distinct **static libraries** list is ordinary persistent graph
metadata and preserves this policy on every normal Open. If a chosen
static file has become invalid, executable, missing, or conflicts with
the document/session/other library IDs, Open fails rather than silently
installing a partial or unvalidated library snapshot. The legacy
**libraries** list and its historically trusted loader remain distinct;
a document containing only legacy paths retains its old behavior. For
marked documents, canonical path conflicts between the two lists are
rejected. Reload explicitly validates all listed files as static.
An open graph tracks the loaded cells' exact identities; across sessions the
path is persisted, not a content hash or historical snapshot. Moving the
file therefore requires editing its path and reloading; changing contents
at the same path may legitimately change the readonly definitions.

The file chooser is a native host capability, not a stored permission.
Authoritative Lean graphs (including unrecognized compiler-schema markers) cannot acquire these attachments. The existing
legacy offline CAM exporter fails explicitly on the new policy marker
until it shares this strict loader; it will not bypass the data checks.
The web viewer does not offer the native file attachment command.

## Verification

```sh
lake build progred_play Progred
.lake/build/bin/progred_play library-test .lake/build/library-evidence
```

The replay uses actual native editor input events and disk-backed file
effects, not a constructed post-attachment UI. It makes an independent
field-survey library and trip notebook, attaches the saved source from
the File menu, edits real live projected fields, inspects the readonly
definition and source attribution, and exercises exact history and
persistence. It also changes the source through the editor, reloads, and
tests duplicate/self/missing/nested/executable/unresolved/stale path
rejections and strict reopen after changes to the file. All generated
fixtures and scene packets live in the chosen build directory. No file
outside this test directory is modified.

Kernel-checked laws cover exact attachment undo/source attribution,
graph/history preservation on reload and failure, and absence of pending
requests in the validated layout exception.
