# Embedded GID build dependencies

The editor includes its Examples menu documents as exact source strings; opening them works independently of the working directory. The editor and completion tests also embed several GID fixtures.

Previously, every module of the `Progred` library depended on an input directory containing all GID files. An edited document invalidated unrelated editor modules. Worse, rebuilding those modules did not necessarily invalidate a test executable with its own `include_str`: if the rebuilt imports had unchanged output hashes, Lake could reuse the test's stale embedded fixture.

## Narrow module ownership

There are three independent, import-free embedded-source modules and corresponding Lake library targets:

- `Embedded.Examples`: nine menu documents, tracked by `menuExampleFiles`.
- `Embedded.OddSquares`: one shared completion/play fixture, tracked by `oddSquaresFile`.
- `Embedded.PlayFixtures`: two play-only documents, tracked by `playFixtureFiles`.

Their inputs are exact byte traces rather than normalized text traces, so a line-ending-only edit cannot leave an old embedded source in a binary. The file lists in `lakefile.lean` match their respective `include_str` declarations.

`Progred.ExampleSources` maps the menu entries to those source values. `Progred.Outside` imports that mapping; the pure `Progred.Protocol`, `ActionLaws` and other proof modules do not. The normal library build continues to parse all menu examples in `Progred.ExamplesCheck`, separately from axiom guards. The GID values and editor behavior do not change.

The initial Lake configuration migration may require a one-time build. Subsequent GID edits invalidate the appropriate input leaf and its import dependents, not the whole editor library.

## Verification

A small isolated Lake project reproduced the old and new dependency graphs:

| Changed input | Old broad dependency | Split leaf dependency |
|---|---|---|
| Menu document | Rebuilt unrelated Core modules plus consumers | Only menu leaf and actual mapping/check/app consumers |
| Test fixture | Rebuilt Core modules, smoke binary retained stale fixture | Rebuilt test leaf and smoke, exact new fixture |
| Unrelated GID | Rebuilt all Core modules | No Lean rebuild |
| Line endings only | Retained old embedded bytes | Rebuilt relevant leaf and consumers, exact new bytes |

The actual root Lake configuration was also tested in a temporary package containing the real embedded modules and GID files. The three-leaf cold build compiled only three Lean modules. Adding a newline to each of the following files individually then rebuilt exactly the indicated module:

| Edited document | Rebuilt leaf |
|---|---|
| `fidget-cube.gid` | `Embedded.Examples` |
| `odd-squares.gid` | `Embedded.OddSquares` |
| `observatory.gid` | `Embedded.PlayFixtures` |

All 12 embedded source strings matched the corresponding input files exactly on each build.

To reproduce the leaf-only test without the native editor's build dependencies, run from the repository root:

```sh
scratch=$(mktemp -d)
cp lakefile.lean lean-toolchain "$scratch/"
cp -R Embedded examples "$scratch/"
(
  cd "$scratch" || exit 1
  lake build EmbeddedExamples EmbeddedOddSquares EmbeddedPlayFixtures
  printf '\n' >> examples/fidget-cube.gid
  lake build EmbeddedExamples EmbeddedOddSquares EmbeddedPlayFixtures
  printf '\n' >> examples/odd-squares.gid
  lake build EmbeddedExamples EmbeddedOddSquares EmbeddedPlayFixtures
)
rm -rf "$scratch"
```

The real repository is unchanged by the test. After a normal grouped application build, verify all exact menu/fixture source inputs and both test consumers:

```sh
lake build Progred progred progred_web progred_play completion_probe
lake env lean --run Spike/EmbeddedCheck.lean
lake exe progred_play smoke
lake exe completion_probe
```
