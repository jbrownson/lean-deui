# Current native-core browser candidate — source only

This is a new experimental **current-native-core** profile, not a re-pin of the
existing historical/field/v10/v11 releases. It uses the exact generic native
source at commit `ca0265a9cf6abdb3817b13a202ce2228d6e3418a`, tree
`f7e40e03e16d75e1d0e448262922366e5b7b8b31`. Re-pin deliberately if the accepted
native donor changes. Source-only staging uses source digests from independently verified native generation. The previous seven-authority donor passed actual complete browser acceptance, notice/link inventory and compression study on run 52435938812. The new nine-authority donor requires fresh equivalent verification; no public release is approved.
Do not use a generated artifact in a public site until every gate below passes
and its redistribution/notice review is complete. Native is the product.

## Actual editor, not a browser recreation

`WasmSession.lean` installs the same `Boxed.Window`, `Outside.editsAsync`,
`GidText`, `Editor` and shared `Model`/kind authoring as the native program.
The host starts `.all`; the historical transport field `slim` means
`preset.projected`, not a launch-time projection choice. All explicit native
trust/compiler/library capabilities are false and there are no native compiler
wrappers, source workers, file dialogs or local filesystem effects. The browser
Worker starts one pinned fixture and only accepts events, export, resetScene or
pasteText. Every input still goes through the real Window/Outside history and
SceneEdit/Canvas protocol. `Files.inMemory` and clipboard are session-local;
**download** the GID for durable storage. Do not imply arbitrary browser file
open, repository editing, static library attach, or native save-to-disk. No
arbitrary GID/source upload or URL code/path override is introduced.

`prepare.py` verifies the donor Git object tree, derives the independent
runtime and native proof import roles, stages only the real runtime source
closure and included resources, and fails if a native host/compiler import
enters it. Native-only proof modules retain original source blob/digest
metadata and must elaborate unchanged on exact native Lean 4.34 before the
Lean32 build. All six original proof/check roots and ten native-only modules
are explicit native targets. Runtime-imported laws still elaborate in
Lean32; exact spelling, proof and signed-coordinate compatibility anchors
preserve the actual runtime code/laws, with no new axioms or stub proofs.
`verify_runtime_closure.py` independently traverses the staged actual roots,
rejects native-only imports and extra sources, and requires matching built
Lean32 module/C/olean inventory. The strict object/link and dynamic Prelude
manifest checks remain mandatory.

This separation reflects actual hosted evidence, not a disabled check. Run
52419456875, job 162151388520, completed 120/124 modules, including real
WasmSession, WasmExecutable, Prelude, Laws and ActionLaws. The old i386
compiler timed out at 1.6 million heartbeats checking the independent
Projection theorem, and segfaulted while processing StaticLibraryCheck (signal
11, empty log; no-C retry exit 139). Spec and Axioms were blocked by those
test-only modules. All four are outside the 114-module runtime import
closure. Native 4.34 still checks the unchanged theorem, all 13 static
guards, axiom assertions and every other original proof target. The old
32-bit proof-suite portability bug is unresolved, and we do not claim its
full proof suite passes; no repeated expensive compatibility diagnostic is
required for normal browser runtime acceptance.

The existing static loader, Canvas frontend, browser text core, Emscripten
link path and worker protocol are copied into the disposable output, then
changed at unique reviewed anchors for the **new** profile only. The new pack
requires six exact markers (profile, tree, commit, browser text, no domain/source
supplement), carries explicit native-donor metadata in the hashed manifest and
release config, removes dormant source-export UI and existing diagnostic APIs,
uses one-color Progred branding and keeps normal responsive viewport behavior.
Historical source prep and old source overlays are not copied/invoked. The exact
native `field.c` already contains Emscripten fail-closed branches for optional
native geometry effects; link it in the staged build and verify actual generated
C signatures. No fabricated raster or optional column/Fidget worker is added.
The exact shared Lean fallback handles unsupported native effects. Current
browser-native text intentionally need not match native font pixels exactly.

## Reproduce source-only staging

Use the exact donor checkout, separately from this source-only candidate:

```sh
# Future authorized native CI / exact-donor preparation only; not executed here.
# This is the real repository GID exporter, not GID JSON reconstructed by Python.
lake build gidStage1Verified \
  +Progred.Scrub:olean +Progred.Completion:olean +Progred.Colors:olean \
  +Progred.OrbitCamera:olean +Progred.Toolpaths:olean +Progred.LeanImport:olean \
  +Progred.KindAuthoring:olean +Progred.ProjectionStarter:olean
lake build +Progred.Axioms:olean +Progred.Laws:olean +Progred.ActionLaws:olean \
  +Progred.ViewLaws:olean +Progred.SlimChecks:olean +Progred.ExamplesCheck:olean \
  +Progred.LeanEquationEditLaws:olean +Progred.Projection:olean +Progred.ProjectionFields:olean \
  +Progred.Spec:olean +Progred.StaticLibraryCheck:olean +Progred.Storage:olean
cmp .lake/build/gid-source/Progred/LeanBuildMain.lean \
    .lake/build/gid-stage1-verified/Progred/LeanBuildMain.lean
.lake/build/bin/gid_seed_export --check-stage1-root Progred/LeanBuildMain.lean.gid
# Inspect fresh graph blobs and generated source digests; only after verified
# native CI, verify all nine pinned source digests in profile.json.
sha256sum .lake/build/gid-source/Progred/{Scrub,Completion,Colors,OrbitCamera,Toolpaths,LeanImport,LeanBuildMain,KindAuthoring,ProjectionStarter}.lean
# From candidate checkout, staging into a new disposable directory:
python3 -B studies/progred-browser-native-core/prepare.py \
  --repo "$DONOR" --generated-root "$DONOR/.lake/build/gid-source" \
  --out "$NEW_DISPOSABLE"
python3 -B studies/progred-browser-native-core/test_prepare.py \
  --repo "$DONOR" --generated-root "$DONOR/.lake/build/gid-source" \
  --scratch "$DISPOSABLE_PARENT"
```

The nine graph Git identities and raw sizes are pinned in profile.json;
the first three have unchanged exact historical generated source hashes.
OrbitCamera, Toolpaths and LeanImport source digests are pinned from exact 73da native CI evidence, artifact 18094760046 (ZIP SHA-256 af3bcc2cb62b1d1569a0007c64517b5c6e7b4f6c40af6e5327c944352ad6daad), where the original exports compare byte-for-byte to generated native compiler inputs and both verification markers are true. All original seven graph blobs agree on the previous corrected CNC donor and 73da. KindAuthoring and ProjectionStarter are new sole GID authorities; exact captured originals from run 52424570019 match the former e2b ordinary source blobs byte-for-byte, and isolated nine-authority native integration passed run 52433092257. No runtime implementation bytes are changed by this representation migration. LeanBuildMain’s exact generated source is pinned from the prior scoped cold native archive, whose source and self-reproduced Stage1 bytes match and whose manifest binds all seven exact graph hashes. The staged exporter is itself
now a GID authority. Do not invoke an unverified Stage1 directly, synthesize
Lean text, or add tracked `.lean` twins. Use Lake's mandatory Stage0 direct
check and Stage1 self-reproduction receipt above. Verify the actual generated
source and graph bytes for all nine; the browser closure currently reaches
seven authorities (Scrub, Completion, Colors, OrbitCamera, Toolpaths,
KindAuthoring and ProjectionStarter), not the source importer or Stage1 exporter. The
browser host denies both as compiler modules. Fresh corrected-donor output hashes must match all nine pinned source digests before actual CI acceptance. `prepare.py` refuses missing or incorrect source hashes before writing any output. Source-only audit verified exact old compatibility anchors
and unchanged production browser tooling except the fail-closed file-create
stub. The previous donor passed; all actual gates must repeat for this exact donor.

## Explicit CI gates (fresh donor required)

1. Exact source/runtime boundary: record donor commit/tree, generated source
   hashes/seals and exact source manifest; fresh native ordinary export and
   proof acceptance. Install matching pinned existing Lean32/wasm toolchain
   and Emscripten in ephemeral CI only; use the existing checksum-pinned
   fetch/verification, i386 probe, patched runtime string regression, libuv
   and fixed-shell recipe. Before public packaging, independently pin/verify
   every downloaded SDK artifact byte (not just the version URL), retain the
   artifact-specific notices and static-link compliance review. No user laptop
   or system installer. The actual Lean32 fork is not the native 4.34 compiler.
2. In the disposable `studies/wasm-port` directory, compile exact target closure:
   `python3 build32.py -j 2 --emit-c Progred.WasmExecutable Progred.Prelude`.
   Fail on any module/proof/sorry, changed source hash, missing `.olean`/C, or
   extra source. Keep complete closure log and source/content evidence; no
   generated main/source compiler/SDL bridge. The older fork may require a
   specific proof or API migration; record the actual first failure, don't
   paper over it.
3. Verify exact generated not-native backend ABI against `project/native/field.c`
   and the existing fail-closed file stub. Execute `aot-spike/compile-objects.py
   --strict`, the bounded `recovery/link-aot-app.sh`, and
   `recovery/check-link-symbols.py` on its log. Require expected exports,
   no unexpected undefined symbols and actual native/browser text/geometry
   fallback behavior. Reuse exact `browser-spike/prepare-manifests.py --require-aot`
   and `browser-spike/pack.py aot` for the dynamic Init+Prelude archive. C syntax
   alone is not Emscripten ABI/link or browser runtime evidence.
4. Run `python3 static-pack/create-archive.py native-core-input.zip`,
   `python3 static-pack/pack.py native-core-input.zip native-core-release --version
   <unique-candidate-id> --profile current-native-core --text-backend browser`
   and `node static-pack/test-loader.mjs native-core-release`. Never pass
   `--ci-harness` (old raw check APIs do not certify the new donor). Verify
   actual packed fixture bytes against staged `project/examples/<id>.gid`,
   manifest/raw-Wasm/module/config hashes and same-origin paths. No source
   snapshots or native HTTP bridge. Preserve old exact v10/v11 assets/pins.
5. Real browser production-shaped acceptance below: Chromium and Linux/Mac
   WebKit, plus real Safari/iOS where available. Passive Worker observation
   and ordinary DOM pointer/keyboard/resize/download; no hidden mutation API.
   Gate all examples exposed by the actual editor's Examples menu or explicitly
   limit unsupported choices through a shared capability before release. A
   curated selector of two verified fixture IDs does not prove every embedded
   example works. No public deployment from CI. In a public repository keep the runnable
   outputs and generated compiler artifacts on the same ephemeral runner,
   retain sanitized logs and hashes only; Mac WebKit needs an authorized
   private artifact route or explicit distribution approval.

## Minimum real user acceptance (repeat for new donor)

* **Graph first:** open Odd squares and use ordinary math edit/evaluation
  (10→14, 165→455), download/Undo and compare exact original GID bytes/scene.
  In the same genuine editor, File → New and author a plain record with labels
  `place`, `minutes`, `gear`; select whole record (Select Parent), Edit → Create
  Kind from Record… → `Stop`; navigate Edit Kind Definition, create projection
  starter and use ordinary `row`/`column`/`part` fields. Back, create another
  record with same kind offer; change a shared projection and a value. Verify
  both records use one kind/cell identity and their own editable fields. Read
  Plain and projected forms of the same graph. Undo/Redo exact session graph,
  download true GID, verify distinct data/structure survives. Use actual
  `Spike/Play.lean` `kind-test` and `docs/kind-authoring.md` as the native physical
  oracle. Fresh cell IDs may differ between sessions; compare within-session
  equality and typed structure, not cross-session raw IDs. Don't create another
  JS authoring model. Native on-disk library attach/reload and trusted source
  operations are unsupported in this candidate; verify controls are absent or
  inert according to shared flags, not misleadingly advertised. A native File
  Save cannot promise persisted browser storage; use explicit Download.
* **CAD:** real Fidget cube density 5→8 (18→30 paths), size 30→36, material, orbit,
  selected prefix/timeline where exposed, exact undo and download. Compare
  graph, numerical domain output, GID and exact supported final raster to an
  independent native pure-Lean reference at the **browser's effective sampled
  resolution**; no claim pixel-identical fonts or native high-res performance.
  Label draft/refining/final accurately and require actual final image/key, not
  stale data. Report wall/first render/input/settle time. Browser pure fallback
  may be much slower; if not usable, hold CAD from public launch rather than
  claiming older v10 accelerators are present.
* **Viewport:** ordinary non-capture top-level route, laptop 1200×850 → narrow
  390×844 DPR2, orientation, zoom/DPR, mid-gesture resize and rapid edit; stage
  CSS rect fills available height/width, worker scene bounds match density,
  pointer hit remains exact; same live graph after resize. Verify touch/paste,
  narrow UI, one-color wordmark, explicit unsupported browser message.
* **Integrity:** actual HTTPS response headers COOP same-origin, COEP require-corp,
  CORP same-origin; top-level crossOriginIsolated/SAB, strict same-origin asset
  paths/no redirects. Cold/fresh missing/corrupt/truncated manifest, Wasm/module,
  font and fixture must fail visibly with exact staged error (no partial editor
  or stale final frame). Reuse direct verified-byte Wasm path, not the old
  Safari large Blob-URL fetch. This profile intentionally has no optional
  column/Fidget worker asset; a fake test cannot certify v11's Mac WebKit corrupt
  column fallback. That remains a separate gated candidate. For a future
  optional renderer, corrupt exact asset in fresh session and verify pure-Lean
  final raster and GID equality, proper generation rejection, actual bad asset
  observed (no silent stale result). A main-runtime RangeError is a failure.
* **Publication:** after all actual gates plus licensing and release approval,
  an immutable version directory with exact SHA/config pin and all verified
  bytes retained privately first. Public landing link only after approval;
  rollback by changing one link to previous verified immutable release. Keep
  marketing/watch-only separate from top-level isolated editor. No untrusted
  `web/server.mjs` native bridge (loopback only), no Site publication now.

## First integrated opt-in CI execution

`.github/workflows/progred-browser-native-core.yml` is a separate path-filtered
feature-branch push gate. It neither runs on main/schedules nor changes the
legacy pinned browser route. Only authorize a feature push after the exact native baseline is promoted.
The single Ubuntu runner verifies all nine fresh
native source hashes, the staged root direct check, all native proof roots,
Lean32 actual runtime/C closure, fixed runtime, strict object/link, verified static package and
production UI tests sequentially. The existing pinned dependency recipes
run only on an ephemeral runner. No generated Wasm, object/module archives,
SDK or executable uploads/caches; CI logs record source and release hashes. Only four synthetic fixture screenshots and one bounded measurement report may be uploaded after all tests pass.
`browser_acceptance.py` uses real DOM keyboard/pointer/download operations and
passively reads actual Worker Scene packets; math, same-editor blank record,
kind/projection/peer authoring, CAD density, viewport/orientation and fresh
DPR2, corrupt critical assets and fresh recovery are required in Chromium
and Linux WebKit. These assertions passed for the previous donor; the new donor is unverified. Do not weaken
a failure, silently substitute an older profile, or equate a Linux WebKit
pass with macOS Safari. Native math/geometry proof parity is still required;
independent full browser/reference raster equivalence, Safari and public
release authorization remain separate gates. No public artifact or deployment.

The previous exact donor's actual run 52435938812 verified 14 linked archives, 21 notice entries, the external GMP negative check, and real Chromium/WebKit acceptance. Deterministic gzip level 6 reduced its exact 401735680-byte raw module tar's compressed size from 184089664 to 171870506 bytes (6.64%); level 9 saved only another 2.33 MB at about 100 seconds CPU. This candidate applies level 6 only to the disposable staged AOT module producer; the exact raw tar and ordered member inventory must remain unchanged. Native and legacy packers stay unchanged. Browser screenshot/measurement evidence is not a runtime distribution or project license approval.

### License-aware landing package (candidate acceptance)

The owner selected MIT, matching the original Progred license. The checked
root `LICENSE` is copied byte-for-byte into `wasm-v1/compliance/Progred-LICENSE.txt`
and bound to the source recipe and runtime-specific notice manifest. Existing
Apache/MIT/NCSA/OFL notices, source pins and linked-archive checks remain.
`publicationReady` stays false: this ephemeral package is not a legal
certification, public runtime release, or deployment authorization. The new native donor is dbdb83 (direct Colors and proof reading), with all nine
persistent authority bytes unchanged. The license-only main revision 46b3d7ad
is separately pinned and proven to change only LICENSE.

The already reviewed static landing is overlaid only after the complete
production-shaped package exists. Its two images come from the exact verified
synthetic browser screenshot artifact; no executable is fetched or uploaded.
The two actual Chromium/WebKit sessions enter mathematics and CNC through
the landing CTA without runtime preload, then exercise the existing full
browser acceptance. The existing manifest, worker, code, fonts, fixtures and
all other package bytes must remain unchanged during the landing overlay.

### Direct compiler and proof-reading donor re-pin (candidate)

The native direct-Colors build creates no normal text intermediate. Browser
interchange explicitly exports each of the nine unchanged authorities into a
disposable separate directory, compares independent CLI and verified Stage1
exports and the eight normal stock intermediates, then checks original pinned
source hashes. The native exact compiler checks all prior proof roots and both
new proof-reader laws. The two updated shared LeanSequence/Prelude modules
are compiled by the actual Lean32 browser closure; the native compiler
implementation is excluded. Native proof reading is not an exposed browser
source import capability. The old archive byte pins belong to the previous
actual donor; the new donor must produce independently verified deterministic
gzip6 bytes and measured new raw/inventory hashes before release. All existing
landing, licensing, clipboard, CNC and corrupted-asset gates remain.
