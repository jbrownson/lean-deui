# Opt-in exact AOT object cache

The standard proof/C build, strict object compiler, bounded link, browser
verification and static release are unchanged by default. This opt-in adds
only a generated project C object cache for the current/browser/core profile.
It does not cache proofs or skip Lean source validation.

The reusable Progred Wasm workflow accepts boolean aot_object_cache (default
false). Explicitly pass true with current/browser and domain_fixtures and
source_reader false to test the first supported profile. A manual dispatch
is available where the workflow is registered; a separate explicit caller
can invoke it on the verified branch. Push runs still use the original
strict compiler. An unavailable restore service or missing runner image
identity simply leaves the normal strict path. An invoked cache compiler's
proof/C/provenance/compile integrity failure must fail closed: it must not
bypass stronger validation by silently compiling the same questionable C
with the strict path. A normal corrupt cache entry is a verified miss and
is freshly compiled.

The exact compile implementation is the verified diagnostic study source
object-cache-compile.py, blob f9dfeed7359d7156946237607f13f8a0b43bae73.
Its module count is derived from actual ci-closure.json, not the study's
88 modules. Each successful prior Lean build stamp and closure fingerprint
and actual generated C/.olean/IR output bytes are independently validated.
Object keys include exact source C digest, all ordered compiler/ABI flags,
actual immutable SDK/header and Lean include inventory, config, sanitized
compile environment, runner image/kernel/host executables and linked
libraries/Python module bytes, path and compiler script provenance.
Dependency files audit actual included headers; hits verify key, exact
dependencies and full object SHA before copying a checked immutable entry.
Compiler date/time macros are explicitly rejected. Post-compile provenance
must remain unchanged. Stale/missing/corrupt ordinary entries recompile.
No link skipping on changed C/objects. The existing ordinary link and
release verification remain unchanged.

The GitHub Actions archive namespace is deliberately separate from the
study and all proof/source/toolchain caches, trusted branch-only workflow,
runner image/profile/text and schema/script hints. Unique run+attempt keys
with same-namespace prefix restore. The archive name is only retrieval,
never the object identity. Never restore untrusted PR/foreign cache
namespaces or claim hostile-cache attestation: an actor able to forge
both metadata and object SHA would require a signed trusted output
manifest to defend against. The verified own-branch cache service is
the existing trust boundary. Save only after standard normal successful
native proof/source, object, link, real editor, static package and browser
checks, and only if new successful entries exist; current verified closure
only, 512 MiB max save eligibility. Archive transfer failure does not
invalidate a completed standard editor build. No raw env values in
provenance reports. Record actual restore/save wall, per-object hits/misses,
provenance and recheck durations.

Evidence from independent run 52052010484: cold 88 objects 77.827s
(+2.669s provenance recheck), actual different-runner 88/88 hits 11.061s
(including10.803s provenance, separate2.679s recheck and1.741s restore),
local checked one-body edit 3.071s +2.672s recheck, 87 hits/1 miss.
Exact standard object bytes, cross-run bounded link bytes and actual
browser editor tests passed. Nothing changes proof build or full link
cost. Earlier different-tool-key run correctly missed and all fresh
warm object bytes matched cold; do not relax provenance to force hits.
This opt-in must itself pass production current source tests before
making it the default or extending profile coverage.
