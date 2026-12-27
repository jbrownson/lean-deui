"""Apply tested memo/column deltas and native stock-base delta to current Wasm.

The archived c6 source has already passed exact Git tree verification.
Immutable tested migrations plus a checked production-link delta are
compared to the actual native checkout before writing anything. Never
touches native files, never runs on the historical profile.
"""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

repo, project = (Path(p).resolve() for p in sys.argv[1:])
tested = "4e272fc378282eefa3928f8b564be0b90df5271d"
column_tested = "d9a824358b0151851992e5bead470f70314b3376"
base = "c6f3f2252dfd396efe005465c267bc69faa5a5b8"
expected = {"Progred/Prelude.lean", "Progred/Builtin.lean",
            "Progred/Skinny.lean", "Progred/Outside.lean",
            "examples/fidget-cube.gid"}
column_module = "Progred/ColumnSpecialization.lean"
links_path = "studies/wasm-port/recovery/production-column-links.json"
stock_path = "studies/wasm-port/recovery/production-stock-transforms.json"
stock_checks = "Spike/StockMemoChecks.lean"
progressive_path = "studies/wasm-port/recovery/production-progressive-transforms.json"
progressive_module = "Progred/ProgressiveRaster.lean"
progressive_tested = "0f363af206d5087e814d8bf5c2ba6f239640ea83"
deferred_path = "studies/wasm-port/recovery/production-deferred-transforms.json"
schedule_checks = "Spike/ProgressiveScheduleCheck.lean"

def git(*args):
    return subprocess.check_output(["git", "-C", str(repo), *args])

memo_transforms = json.loads(git("show", tested + ":studies/progred-cam-optimize/native-transforms.json"))
column_transforms = json.loads(git("show", column_tested + ":studies/progred-column-specialization/native-transforms.json"))
links_bytes = git("show", "HEAD:" + links_path)
assert links_bytes == (repo / links_path).read_bytes()
links = json.loads(links_bytes)
stock_bytes = git("show", "HEAD:" + stock_path)
assert stock_bytes == (repo / stock_path).read_bytes()
stock_transforms = json.loads(stock_bytes)
progressive_bytes = git("show", "HEAD:" + progressive_path)
assert progressive_bytes == (repo / progressive_path).read_bytes()
progressive_transforms = json.loads(progressive_bytes)
deferred_bytes = git("show", "HEAD:" + deferred_path)
assert deferred_bytes == (repo / deferred_path).read_bytes()
deferred_transforms = json.loads(deferred_bytes)
assert len(deferred_transforms) == 1 and deferred_transforms[0]["file"] == "examples/fidget-cube.gid"
progressive_names = {"Progred/Display.lean", "Progred/Boxed.lean", "Progred/NativeField.lean", "Progred/Outside.lean"}
assert {t["file"] for t in progressive_transforms} == progressive_names
assert {t["file"] for t in stock_transforms} == expected | {"Progred/CAD.lean"}
assert {t["file"] for t in memo_transforms} == expected | {"lakefile.lean"}
assert {t["file"] for t in column_transforms} == {"Progred/CAD.lean", "lakefile.lean"}
assert {t["file"] for t in links} == {"Progred/Prelude.lean", "Progred/Outside.lean"}
updated = {}

for t in memo_transforms + column_transforms + links + stock_transforms + progressive_transforms + deferred_transforms:
    name = t["file"]
    if name == "lakefile.lean":
        continue  # the 32-bit source archive does not include Lake
    if name not in updated:
        old = (project / name).read_bytes()
        assert old == git("show", base + ":" + name), "Wrong archived source: " + name
        updated[name] = old
    old, new = t["old"].encode("utf-8"), t["next"].encode("utf-8")
    assert updated[name].count(old) == 1, "Unexpected source: " + name
    updated[name] = updated[name].replace(old, new, 1)

# The new source is the exact tested proof module, excluding only the
# two diagnostic print commands (still present in the native regression).
module = git("show", column_tested + ":studies/progred-column-specialization/ColumnSpecialization.lean")
prints = b"\n#print axioms Expr.freezeCoords_correct\n#print axioms Expr.freezeInterpret_correct\n"
assert module.count(prints) == 1
updated[column_module] = module.replace(prints, b"", 1)
# The proof's interpreter dependency is also an exact source invariant.
symbolic = "Progred/Symbolic.lean"
updated[symbolic] = (project / symbolic).read_bytes()
assert updated[symbolic] == git("show", base + ":" + symbolic)
# The same exact native regression module runs on the generated Wasm Worker.
updated[stock_checks] = git("show", "HEAD:" + stock_checks)
assert updated[stock_checks] == (repo / stock_checks).read_bytes()
# Exact independently verified stage kernel and generation/coverage helpers.
# Production uses the same core before study-only require/tests.
stage_source = git("show", progressive_tested + ":studies/progred-progressive-profile/ProgressiveBench.lean")
marker = b"def require"
assert stage_source.count(marker) == 1
stage_core = stage_source.split(marker, 1)[0]
stage_core = stage_core.replace(b"import Progred.CamExport\nimport Lean.Data.Json\n", b"import Progred.CAD\n", 1)
stage_core = stage_core.replace(b"open Lean Progred\nnamespace Progred.ProgressiveBench", b"namespace Progred.ProgressiveRaster", 1)
# The production cancellation callback is mutex-guarded by the owner,
# unlike the isolated sequential benchmark's plain generation Ref.
old = b"def finishStage (active : IO.Ref Nat) (state : State)"
new = b"def finishStage (isCurrent : IO Bool) (state : State)"
assert stage_core.count(old) == 1
stage_core = stage_core.replace(old, new, 1)
old = b"if (\xe2\x86\x90 active.get) != s.generation then return none"
new = b"if !(\xe2\x86\x90 isCurrent) then return none"
assert stage_core.count(old) == 3
stage_core = stage_core.replace(old, new)
updated[progressive_module] = stage_core + b"\nend Progred.ProgressiveRaster\n"
updated[schedule_checks] = git("show", "HEAD:" + schedule_checks)
assert updated[schedule_checks] == (repo / schedule_checks).read_bytes()
# The native theorem hierarchy study verified these exact three overlays,
# including the byte-recombination theorem, actual source-reader scene,
# navigation, smoke and fuzz. Apply after the prior production deltas,
# before the complete native comparison. Historical Wasm stays untouched.
theorem_tested = "96da084d69b4d822ac5fc940bee0a2edbee5f55e"
theorem_snapshot = "d58fe55ad5e3dadf6b14091e4aba4b6409afeecf"
theorem_study = "studies/progred-slim-theorem/"
theorem_manifest = git("show", theorem_tested + ":" + theorem_study + "overlay-manifest.json")
assert git("rev-parse", theorem_tested + ":" + theorem_study + "overlay-manifest.json").decode().strip() == "6f3bd402c60ab5024fc3f012d99e219b14d8bb9c"
theorem_overlays = json.loads(theorem_manifest)
assert theorem_overlays["snapshot"] == theorem_snapshot
theorem_names = {"Progred/LeanData.lean", "Progred/Prelude.lean", "Progred/SlimChecks.lean"}
assert len(theorem_overlays["files"]) == 3 and {t["path"] for t in theorem_overlays["files"]} == theorem_names
for t in theorem_overlays["files"]:
    name = t["path"]
    assert git("rev-parse", theorem_snapshot + ":" + name).decode().strip() == t["base_blob_sha"]
    if name not in updated:
        archived = (project / name).read_bytes()
        assert archived == git("show", base + ":" + name), "Wrong archived theorem source: " + name
    else:
        archived = updated[name]
    assert archived == git("show", theorem_snapshot + ":" + name), "Wrong pre-theorem source: " + name
    overlay_path = theorem_study + "overlay/" + name
    assert git("rev-parse", theorem_tested + ":" + overlay_path).decode().strip() == t["overlay_blob_sha"]
    updated[name] = git("show", theorem_tested + ":" + overlay_path)

# Native authoritative compiler stays outside the browser closure. Only
# the shared pure LeanData metadata recognizer and initial folds migrate.
# Historical/snapshot documents have no compiler marker, so their folds are
# unchanged. Compare against the exact post-theorem native baseline.
authoritative_folds_base = "ebc7919aa323654d0457a3b6935b6545aa900dd1"
authoritative_folds_name = "Progred/LeanData.lean"
assert updated[authoritative_folds_name] == git("show", authoritative_folds_base + ":" + authoritative_folds_name)
authoritative_folds_path = "studies/wasm-port/recovery/authoritative-fold-transforms.json"
authoritative_folds_bytes = git("show", "HEAD:" + authoritative_folds_path)
assert authoritative_folds_bytes == (repo / authoritative_folds_path).read_bytes()
authoritative_folds = json.loads(authoritative_folds_bytes)
assert len(authoritative_folds) == 1 and authoritative_folds[0]["file"] == authoritative_folds_name
for t in authoritative_folds:
    source = updated[t["file"]]
    old, new = t["old"].encode(), t["next"].encode()
    assert source.count(old) == 1, "Authoritative fold transform anchor differs"
    updated[t["file"]] = source.replace(old, new, 1)

# Exact promotion of the verified stock component study (native + Chromium
# Wasm run 52048663201). Reconstruct the production numerical module from
# the exact previously compiled/proved sources; archive and native compare
# still guard the whole migration before touching the generated project.
stock_render_base = "220332eca9fc8057409168e12f4bca9d91b74ae3"
stock_render_module = "Progred/StockRender.lean"
stock_render_path = "studies/wasm-port/recovery/production-stock-render-transforms.json"
stock_render_bytes = git("show", "HEAD:" + stock_render_path)
assert stock_render_bytes == (repo / stock_render_path).read_bytes()
stock_render_transforms = json.loads(stock_render_bytes)
assert len(stock_render_transforms) == 5 and {t["file"] for t in stock_render_transforms} == {"Progred/Outside.lean"}
assert updated["Progred/Outside.lean"] == git("show", stock_render_base + ":Progred/Outside.lean")
for t in stock_render_transforms:
    source = updated[t["file"]]
    old, new = t["old"].encode(), t["next"].encode()
    assert source.count(old) == 1, "Stock render transform anchor differs"
    updated[t["file"]] = source.replace(old, new, 1)
stock_fast_path = "studies/progred-stock-fast/StockFast.lean"
stock_bench_path = "studies/progred-stock-profile/StockBench.lean"
assert git("rev-parse", stock_render_base + ":" + stock_fast_path).decode().strip() == "0313eb3efe42f70f1806b78372d0d3f53e47beae"
assert git("rev-parse", stock_render_base + ":" + stock_bench_path).decode().strip() == "02e0837ff92b20d0a9b6166403fd78f6a305c3fe"
fast = git("show", stock_render_base + ":" + stock_fast_path)
bench = git("show", stock_render_base + ":" + stock_bench_path)
def between(source, start, stop):
    start, stop = start.encode(), stop.encode()
    assert source.count(start) == 1 and source.count(stop) == 1
    a, b = source.index(start), source.index(stop)
    assert a < b
    return source[a:b]
stock_core = between(fast, "/-- Preserve exact original stock lattice", "private def equalFloat")
stock_light = between(bench, "structure Lighting where", "def sameFloat")
stock_rgba = between(fast, "private def rgba (", "private def decoded (").replace(b"private def rgba", b"def rgba", 1)
stock_header = "import Progred.ColumnSpecialization\nimport Init.Data.FloatArray.Basic\n\n/-! Exact numerical acceleration for the existing sampled stock preview.\nThe original CAD functions remain the independent reference; none of this\nmodule produces a cutter motion or controller code. The sweep\nfactorization theorem and numerical regression preserve the original\nsampling lattice, operation order, default/missing values and color. -/\nnamespace Progred.StockRender\nopen CAD\n\n".encode()
updated[stock_render_module] = stock_header + stock_core + stock_light + stock_rgba + b"\nend Progred.StockRender\n"

# Promote the exact verified native ideal-sweep typed projection without
# adding its native-only fixture to the browser's named/embedded examples.
# Run after all stock, theorem and authoritative-fold transforms; preserve
# their complete native comparison. No WebAssembly accelerated ideal kind
# is claimed yet (the pure reference remains available to authored values).
ideal_tested = "b2d57a231374e3ef46d95fdec2f590a9498fc3c4"
ideal_study = "studies/progred-ideal-sweep-editor/"
ideal_transforms_name = ideal_study + "transforms.json"
assert git("rev-parse", ideal_tested + ":" + ideal_transforms_name).decode().strip() == "4bd63887a5a451bd8721961a86ee3d4bcc11b2aa"
ideal_transforms_bytes = git("show", ideal_tested + ":" + ideal_transforms_name)
ideal_transforms = json.loads(ideal_transforms_bytes)
ideal_names = {"Progred/Prelude.lean", "Progred/Builtin.lean", "Progred/Skinny.lean", "Progred/Outside.lean"}
assert len(ideal_transforms) == 7 and {t["file"] for t in ideal_transforms} == ideal_names
for name in ideal_names:
    assert updated[name] == git("show", ideal_tested + ":" + name), "Wrong pre-ideal native source: " + name
for t in ideal_transforms:
    name = t["file"]
    old, new = t["old"].encode(), t["next"].encode()
    assert updated[name].count(old) == 1, "Ideal sweep transform anchor differs: " + name
    updated[name] = updated[name].replace(old, new, 1)
ideal_modules = {
    "Progred/IdealSweep.lean": ("IdealSweep.lean", "c58ea125d0d14fab2e6cca4ba6cd17636657a192"),
    "Progred/IdealField.lean": ("IdealField.lean", "acfd31bd1d9680da7b0ce58ac2c72f8699f96c3b"),
}
for name, (filename, blob) in ideal_modules.items():
    source = ideal_study + filename
    assert git("rev-parse", ideal_tested + ":" + source).decode().strip() == blob
    updated[name] = git("show", ideal_tested + ":" + source)
ideal_toolpaths = "Progred/Toolpaths.lean"
ideal_toolpaths_bytes = (project / ideal_toolpaths).read_bytes()
assert git("rev-parse", ideal_tested + ":" + ideal_toolpaths).decode().strip() == "a4c678fa67a75296bba980d3bfe15b0cbe60b38f"
assert ideal_toolpaths_bytes == git("show", ideal_tested + ":" + ideal_toolpaths) == git("show", "HEAD:" + ideal_toolpaths) == (repo / ideal_toolpaths).read_bytes()

# Exact native A/B tested original pure-Lean analytic light split and
# two-entry complete-lattice memo. The stock, ideal and authored path
# layers above are unchanged. Native-only UI test is not a Wasm dependency.
analytic_base = "89ffc673851cd81ad5786d1dc556b98c98fae451"
analytic_path = "studies/wasm-port/recovery/production-analytic-light-transforms.json"
analytic_bytes = git("show", "HEAD:" + analytic_path)
assert analytic_bytes == (repo / analytic_path).read_bytes()
analytic_transforms = json.loads(analytic_bytes)
analytic_verified = {
    "Progred/ProgressiveRaster.lean": "b2219429c5efcd61d777d5a00aded55c49eb206c0cd94da5ec843ea2192ab049",
    "Progred/NativeField.lean": "347e4c301e6aae393fba394a3ecb606711eaffc50dc6488083bfd84d1b04935b",
    "Progred/Outside.lean": "a53448bb5d03fabcfc086d3a159870a0f783c5d25e830c4251a193445e319f54",
}
assert len(analytic_transforms) == 17 and {t["file"] for t in analytic_transforms} == set(analytic_verified)
for name in analytic_verified:
    assert updated[name] == git("show", analytic_base + ":" + name), "Wrong pre-analytic native source: " + name
for t in analytic_transforms:
    name = t["file"]
    old, new = t["old"].encode(), t["next"].encode()
    assert updated[name].count(old) == 1, "Analytic light transform anchor differs: " + name
    updated[name] = updated[name].replace(old, new, 1)
for name, digest in analytic_verified.items():
    assert sha256(updated[name]).hexdigest() == digest, "Native A/B verified analytic source differs: " + name


# Exact native disclosure and ordered theorem-signature projection, tested
# against the real Toolpaths source with pointer, keyboard, undo, stored
# field visibility and exact-byte round trip. Rebase after native ideal
# sweep and authoritative-fold changes; restore all actual source modules.
disclosure_snapshot = "1e3349dbad29e2c9725bf12b955bd8276a454173"
disclosure_path = "studies/wasm-port/recovery/production-slim-disclosure-transforms.json"
disclosure_bytes = git("show", "HEAD:" + disclosure_path)
assert disclosure_bytes == (repo / disclosure_path).read_bytes()
disclosure_transforms = json.loads(disclosure_bytes)
assert disclosure_transforms["snapshot"] == disclosure_snapshot
disclosure_names = {"Progred/Builtin.lean", "Progred/Skinny.lean", "Progred/Prelude.lean",
                    "Progred/Display.lean", "Progred/Boxed.lean", "Progred/Model.lean",
                    "Progred/Editing.lean", "Progred/Projection.lean", "Progred/ProjectionFields.lean",
                    "Progred/Spec.lean", "Progred/LeanData.lean", "Progred/SlimChecks.lean"}
assert len(disclosure_transforms["files"]) == len(disclosure_names)
assert {t["path"] for t in disclosure_transforms["files"]} == disclosure_names
def disclosure_blob(data):
    from hashlib import sha1
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
for entry in disclosure_transforms["files"]:
    name = entry["path"]
    assert git("rev-parse", disclosure_snapshot + ":" + name).decode().strip() == entry["base_blob_sha"]
    if name not in updated:
        source = (project / name).read_bytes()
        assert source == git("show", base + ":" + name), "Wrong archived disclosure source: " + name
    else:
        source = updated[name]
    assert source == git("show", disclosure_snapshot + ":" + name), "Wrong pre-disclosure native source: " + name
    assert disclosure_blob(source) == entry["base_blob_sha"]
    for t in entry["transforms"]:
        old, new = t["old"].encode(), t["next"].encode()
        assert source.count(old) == 1, "Disclosure transform anchor differs: " + name
        source = source.replace(old, new, 1)
    assert disclosure_blob(source) == entry["new_blob_sha"], name
    updated[name] = source

# Preserve the previously verified disclosure source exactly, then apply
# the small authoritative-only notebook-label clarification. Native compiler
# modules are not part of this lightweight browser source projection.
label_snapshot = "1c30609006e8c4f6db0e87a42b276d66f58c4ec5"
label_path = "studies/wasm-port/recovery/production-authoritative-label-transforms.json"
label_bytes = git("show", "HEAD:" + label_path)
assert label_bytes == (repo / label_path).read_bytes()
label_manifest = json.loads(label_bytes)
assert label_manifest["snapshot"] == label_snapshot
assert len(label_manifest["files"]) == 1
entry = label_manifest["files"][0]
name = entry["path"]
assert name == "Progred/Prelude.lean"
source = updated[name]
assert source == git("show", label_snapshot + ":" + name)
assert disclosure_blob(source) == entry["base_blob_sha"]
for t in entry["transforms"]:
    old, new = t["old"].encode(), t["next"].encode()
    assert source.count(old) == 1, "Authoritative imported-label transform anchor differs: " + name
    source = source.replace(old, new, 1)
assert disclosure_blob(source) == entry["new_blob_sha"]
updated[name] = source

# Compact is an optional second layout of the same proved GID writer,
# with no change to the current browser editor's default pretty save.
compact_name = "Progred/GidText.lean"
compact_path = "studies/wasm-port/recovery/production-compact-gid-transforms.json"
compact_bytes = git("show", "HEAD:" + compact_path)
assert compact_bytes == (repo / compact_path).read_bytes()
compact_manifest = json.loads(compact_bytes)
assert compact_manifest["snapshot"] == base
assert len(compact_manifest["files"]) == 1
entry = compact_manifest["files"][0]
assert entry["path"] == compact_name
source = (project / compact_name).read_bytes()
assert source == git("show", base + ":" + compact_name)
assert disclosure_blob(source) == entry["base_blob_sha"]
for t in entry["transforms"]:
    old, new = t["old"].encode(), t["next"].encode()
    assert source.count(old) == 1, "Compact GID writer transform anchor differs"
    source = source.replace(old, new, 1)
assert disclosure_blob(source) == entry["new_blob_sha"]
updated[compact_name] = source

# Shared typed native append UI. The browser never installs the trusted
# native capability; it only carries the same pure command/draft/field
# behavior and editor proofs. Do not import native compiler or UI bridge.
append_ui_snapshot = "4ed1639920a000fea98a37f7b0969a14301f680a"
append_ui_path = "studies/wasm-port/recovery/production-native-append-ui-transforms.json"
append_ui_bytes = git("show", "HEAD:" + append_ui_path)
assert append_ui_bytes == (repo / append_ui_path).read_bytes()
append_ui = json.loads(append_ui_bytes)
assert append_ui["snapshot"] == append_ui_snapshot
append_ui_names = {"Progred/Menu.lean", "Progred/Model.lean", "Progred/Editing.lean",
                   "Progred/Window.lean", "Progred/Laws.lean", "Progred/ActionLaws.lean", "Progred/Spec.lean"}
assert len(append_ui["files"]) == 8
assert {t["path"] for t in append_ui["files"]} == append_ui_names | {"Progred/Cards.lean"}
for entry in append_ui["files"]:
    name = entry["path"]
    if name == "Progred/Cards.lean":
        continue  # exact projection-ui-overlay.py migrates this file afterwards
    assert git("rev-parse", append_ui_snapshot + ":" + name).decode().strip() == entry["base_blob_sha"]
    if name not in updated:
        source = (project / name).read_bytes()
        assert source == git("show", base + ":" + name), "Wrong archived append UI source: " + name
    else:
        source = updated[name]
    assert source == git("show", append_ui_snapshot + ":" + name), "Wrong pre-append native source: " + name
    assert disclosure_blob(source) == entry["base_blob_sha"]
    for t in entry["transforms"]:
        old, new = t["old"].encode(), t["next"].encode()
        assert source.count(old) == 1, "Native append UI transform anchor differs: " + name
        source = source.replace(old, new, 1)
    assert disclosure_blob(source) == entry["new_blob_sha"], name
    updated[name] = source
append_ui_new_names = {"Progred/LeanInsertionSpec.lean", "Progred/AppendNatDraft.lean"}
assert len(append_ui["new_files"]) == 2 and {t["path"] for t in append_ui["new_files"]} == append_ui_new_names
for entry in append_ui["new_files"]:
    name = entry["path"]
    assert name not in updated
    source = git("show", "HEAD:" + name)
    assert source == (repo / name).read_bytes()
    assert disclosure_blob(source) == entry["blob_sha"], name
    updated[name] = source

assert set(updated) == expected | {"Progred/CAD.lean", column_module, symbolic, stock_checks, progressive_module, schedule_checks, stock_render_module} | progressive_names | theorem_names | set(ideal_modules) | disclosure_names | {compact_name} | append_ui_names | append_ui_new_names

# Validate the entire transaction before writing any changed file.
for name, result in updated.items():
    production = git("show", "HEAD:" + name)
    assert result == production == (repo / name).read_bytes(), "Production memo/columns/stock/progressive differ: " + name
manifest = {
    "base": base, "testedMigration": tested, "testedColumnMigration": column_tested,
    "productionColumnLinks": sha256(links_bytes).hexdigest(),
    "productionStockTransforms": sha256(stock_bytes).hexdigest(),
    "testedProgressiveSource": progressive_tested,
    "productionProgressiveTransforms": sha256(progressive_bytes).hexdigest(),
    "productionDeferredTransforms": sha256(deferred_bytes).hexdigest(),
    "testedSlimTheoremSource": theorem_tested,
    "slimTheoremManifest": sha256(theorem_manifest).hexdigest(),
    "authoritativeFoldTransforms": sha256(authoritative_folds_bytes).hexdigest(),
    "testedStockRenderSource": stock_render_base,
    "productionStockRenderTransforms": sha256(stock_render_bytes).hexdigest(),
    "testedIdealSweepSource": ideal_tested,
    "idealSweepTransforms": sha256(ideal_transforms_bytes).hexdigest(),
    "idealSweepToolpaths": sha256(ideal_toolpaths_bytes).hexdigest(),
    "analyticLightBase": analytic_base,
    "productionAnalyticLightTransforms": sha256(analytic_bytes).hexdigest(),
    "analyticLightNativeVerifiedSources": analytic_verified,
    "idealSweepFixtureNativeOnly": True,
    "slimDisclosureSnapshot": disclosure_snapshot,
    "slimDisclosureTransforms": sha256(disclosure_bytes).hexdigest(),
    "authoritativeLabelSnapshot": label_snapshot,
    "authoritativeLabelTransforms": sha256(label_bytes).hexdigest(),
    "compactGidTransforms": sha256(compact_bytes).hexdigest(),
    "nativeAppendUIBase": append_ui_snapshot,
    "nativeAppendUITransforms": sha256(append_ui_bytes).hexdigest(),
    "nativeAppendCompilerExcluded": True,
    "productionCommit": git("rev-parse", "HEAD").decode().strip(),
    "files": {name: sha256(result).hexdigest() for name, result in sorted(updated.items())}
}
for name, result in updated.items():
    (project / name).write_bytes(result)
    print(manifest["files"][name], name)
(project / "wasm-production-overlay.json").write_text(
    json.dumps(manifest, sort_keys=True, indent=2) + "\n", encoding="utf-8")
