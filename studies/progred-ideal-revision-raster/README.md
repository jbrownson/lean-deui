# Compact exact selected-raster revision study

Isolated native experiment; no changes to Progred product or fixtures.
The source overlay starts from commit ca0265a9cf6abdb3817b13a202ce2228d6e3418a,
tree f7e40e03e16d75e1d0e448262922366e5b7b8b31. It validates exact base
source/fixture blobs, copies the study into a disposable snapshot,
and appends one temporary Lake executable target. It builds only that
headless target on arm64 using the existing pinned dependency scripts.

Current production selected-raster key invalidates all certificates
when authored world sweeps differ. This experiment tries bounded
two-byte sampled ray path descriptors plus one binary64 threshold
(max of negative base values over six normal probes) per selected ray.
It compares the exact selected prefix ordered sweep keys, builds
changed-middle removal/insertion trees only if the combined size is
at most 256, and checks strict irrelevance of both changed sets at
all replayed actual decision points and six normal probe points. The
AABBs are made from actual sampled coordinates, not an SDF assumption
or inferred continuous ray support. Exact owner equality includes
base, size bits, resolution and angle. No old time intervals are
reused across row revision, only exact selected light values.
Strict guards conservatively reject ties/near-zero and nonfinite
cases. Existing numerical rounded residual bounds are reused, with
independent full reference parity; this is not a proof of IEEE
arithmetic or machining safety.

`run.sh REPOSITORY EXISTING_DISPOSABLE_PARENT ABSOLUTE_METRICS_JSON`
uses the Mac dependency scripts. The hosted workflow uses the same
pinned dependency restore cache without saving binaries. It never
accesses the author's Mac. Runtime logs, generated files and any
compiled products remain in disposable work. The single optional
artifact is metrics JSON whitelisting aggregate case counts/timings
and static stage labels; no authored graph, GID, raster/image,
compiled binary, or raw log artifact is uploaded.

The test reads the actual cube and asymmetric GID fixtures, locally
bends a shared endpoint of two actual cube sweeps, and makes an
in-memory unique authored asymmetric middle-point edit. It compares
complete row-major RGBA bytes with independently selected world BVH
+ original CAD trace/normal/shade and raw lighting words, descriptors,
thresholds with scratch. Also covers local insert/delete/reorder/seek,
changes outside selected prefix, undo, exact owner mismatch, sentinel
repair, tangent/near-zero/nonfinite guards, cancellation and new
request. The study does not simulate actual machining/collision.

Performance **eligibility** is separate from correctness: two
alternating candidate/scratch runs per 160² and 256² local actual
cube edit, plus measured current native `IdealTimeline.render`
baseline with the same before-edit memo each time. All three paths
are independent exact final raster comparisons. Counters require
actual visible pixel change, a four-sweep changed set, zero
fallback rays and >=95% reuse; median candidate >=2× faster than
selected-only recorder scratch and >=1.3× faster than existing
product on both resolutions. The logical packed descriptor payload
must be exactly 10 bytes per corner ray sample. Whole study process
peak RSS is reported (includes runtime, scratch, independent
reference, production baseline); not inferred descriptor-only
allocation. Exit 2 denotes correctness failure, exit 3 correctness
pass but performance rejection, exit 0 means both gates eligible.
Any missing/malformed result, unverified correctness, unavailable
memory record, or slower guard rejects adoption. These thresholds
are goals, not claimed measurements.

No integration until a real native run establishes exactness and
useful speed. If rejected, keep current product implementation.
