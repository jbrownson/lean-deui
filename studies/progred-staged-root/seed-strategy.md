# Staged source seed vs optional reproducible prior exporter

The scoped study resolves the actual `Progred.LeanBuildMain` input
cycle with a distinct 3,156-byte textual SeedMain wrapper using the
remaining 16 trusted text modules (original closure 17, 287,055 bytes;
this wrapper does not by itself eliminate the remaining dependencies).
The root's 1,294-byte real implementation is its sole graph authority
(257,373 raw V2 bytes). The product build still uses stock Lean and
ordinary Lake dependency discovery. A full source bootstrap for all
Progred/Deui modules needs an independent seed, not a cycle hidden
behind a Makefile flag.

## Compare two viable architectures

| Concern | Independent source seed (recommended default) | Pinned prior full exporter/checker (optional experimental build tool) |
| --- | --- | --- |
| Trust | Review small distinct source, validate with stock pinned Lean/Std. Need proofs/tests of equivalence to normative GID graph validation, actual AST seals, numeric/context and dynamic identifier token checks. | Trust verified previously built compiler binary + pinned platform manifest and reproducible source provenance. Source review of pinned source revision and independent artifact generation, never arbitrary downloaded executable. |
| Maintenance | Needs maintenance when GID wire or compiler-authoritative schema evolves. Keep seed's accepted grammar backwards compatible; no full editor/UI dependency. Minimize duplicated full compiler logic. | Existing known complete decoder/checker semantics reused, but must refresh versioned seed when GID schema or Lean toolchain changes. New features require previous-seed readability until reviewed refresh. |
| User setup | Build source with already-installed pinned Lean and standard build environment. No extra launcher args or external system install. Ordinary `make run` remains the default. | Explicitly user-approved optional per-platform package provided once and verified offline in ignored build dir. Missing/mismatched artifact makes opted-in experiment fail clearly, not prompt silent system install or download. Default does not depend on it. |
| Size | Tiny reviewed source wrapper now, but native standalone checker links pinned Lean runtime (see local measurement). A genuinely independent full AST/context seed still needs implementation/proof, no size claim yet. | Local Linux checker and exporter are tens of MB compressed (see measured numbers); per-platform Mac size/reproducibility unmeasured. Artifact must not become giant opaque tracked git binary. |
| Clean build | One additional seed native link before the root compiler input; Stage1 direct verification and full product proofs traced. Current stage0 proof already works. | Prior seed executable eliminates building that extra seed wrapper, not building the actual current closure or Stage1/product. Decompression and checksum verification add one-time cost. Actual alternate route clean build has not yet been implemented or measured. |
| Fixed point | Stock compiler compiles validated exact source; full Stage1 directly checks and independently exports same graph source; compare stage artifacts and native behavior. | Same two-stage fixed-point gates, but Stage0 version/bytes recorded explicitly. Independent clean reproducible seed builds + same artifact and source on all supported platforms before optional first use. |

For a **fully authoritative Progred implementation** the source seed
must be independent of all 16 remaining exporter closure modules.
The tiny current wrapper is only a concrete staged architecture proof,
not the complete minimal checker. The independent research extractor
correctly extracts source, aliases and fixed checksums, but is
demonstrably weaker than the real compiler (contextual lexeme merge
counterexample); don't adopt it just for compactness. A true seed must
either implement sufficient exact graph/AST/source guard + pinned
Lean compiler validator independently, or use a reproducibly
bootstrapped prior complete validator. Keeping that trusted seed as
distinct source outside Progred/Deui is not a duplicate authority for
their implementation. If every file including the seed is required to
be GID, one needs a seed outside the checkout. Lean itself does this
with archived C-derived prior-stage bootstrap sources; see the
[pinned official Lean v4.34 bootstrap documentation](https://github.com/leanprover/lean4/blob/v4.34.0/doc/dev/bootstrap.md).
No stage-internal source graph can generate its own reader ex nihilo.

## Actual local artifact measurements (not release artifacts)

Measured generated x86_64 Linux executables of this exact local
strong-check study. Seed uses interpreter support for the actual
direct Lean stored-Syntax validation. Full exporter is ordinary
stock build exporter, without interpreter support. No external graphics
or app dependency: dynamically linked system libc/dl/pthread/rt/m;
the actual direct compiler check also needs current built Lean
import artefacts, not a binary alone.

| Executable | Raw unstripped B | zstd -3 B | strip-all raw B | strip-all zstd -3 B |
| --- | ---: | ---: | ---: | ---: |
| Scoped seed export + direct root checker | 235,933,712 | 53,113,249 | 166,141,736 | 46,708,237 |
| Ordinary Stage1 build exporter | 123,129,376 | 31,005,000 | 82,690,272 | 27,285,323 |

Actual temporary local `strip --strip-all` copies retained required
dynamic symbols: restricted checker directly elaborated actual Stage1
root with no source parser; stripped seed exported exact root; stripped
ordinary exporter exported exact Colors. The checker was pointed to the
real build import oleans through a temporary build-local layout. This
does not establish cross-platform binary compatibility, Mac size,
general untrusted graph safety or reproducible distributed binary hash.
The stripped test files were deleted; size and digest logs are kept.
A future generic full prior seed would need a reviewed restricted
module allowlist, source-export and direct-check API. This local seed
is still scoped to the one actual root and is not itself a packaged
generic prior artifact.

## Optional artifact protocol (proposal, not connected to make)

- Use an explicit manually provisioned or approved one-time package
  per supported target architecture and OS, stored only inside the
  ignored checkout build directory, e.g.
  `.lake/bootstrap-tools/<manifest-digest>/bin/seed`. No sudo,
  Homebrew install, global PATH mutation, opaque unverified binary,
  or automatic downloading at ordinary build time. A small explicit
  setup/check operation can verify a local archive when the person
  chooses it. Ordinary default source-seed build remains supported.
- Manifest pins previous exact source commit/tree, compiler schema and
  capabilities, official Lean release/archive SHA-256, exact compiler
  version/platform, native compiler/SDK toolchain identity and flags,
  source build provenance, artifact size and SHA-256 (compressed and
  extracted), and independent stage fixed-point verification outcome.
  Match architecture/OS and checksum **before execution**; checksum
  integrity is not authenticity by itself. Use a reviewed signed or
  otherwise authenticated release manifest if later publishing is
  authorized. No arbitrary path or binary input treated as trusted.
- Build the seed independently from reviewed source on each platform.
  Require reproducible binary output when practical, accounting for
  compiler version, path-sensitive metadata, linker build IDs and
  Mach-O UUID/signatures explicitly. Earlier fixed-point analysis
  already found a trivial ELF file-name symbol difference when using
  different generated C basenames; same logical basename produced
  exact native object bytes. Artifact reproducibility is a separate
  gate, not inferred automatically from one successful compile or
  exact source export.
- During cold Stage0, statically validate each closure GID and emit
  exact source for ordinary Lake dependency discovery. Then validate
  stored Syntax with the pinned prior trusted compiler against actual
  already-built dependency artifacts, in DAG order. No direct check
  can load not-yet-compiled imports. Before **executing new Stage1**
  require direct validation of its source graph and needed closure
  using checked artifacts; native executor may elaborate trusted repo
  commands but not user-untrusted document Open. Full Stage1
  independently verifies every Stage0 compiler input export and direct
  syntax/proof path before downstream product link. Bad stage prevents
  reuse of otherwise cached valid product artifacts under this build.
- Prior seed schema must understand all authoritative closure inputs,
  even if ordinary editor version evolves. Retain a seed-readable
  writer for that closure until explicit seed refresh. Use real
  round-trip source, ordinary/direct compilation, native behavior,
  no-op/edit/ABI-rebuild and failure controls. No silent fallback to
  old generated source; a missing/incorrect opt-in artifact fails
  clearly.

No distribution, download, publishing, checkout change outside this
isolated study, or change to the person's default build system was
performed for this comparison.
