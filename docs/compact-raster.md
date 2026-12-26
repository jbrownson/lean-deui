# Compact ephemeral raster layers

The graph's persisted `Value.blob : List UInt8` and GID format are unchanged. The raster source consumed by drawing/scene state is now a checked compact immutable byte buffer. A literal graph raster is decoded once through `RasterSource.make?`. Native or computed images can use `RasterSource.makeBytes?` directly. `RasterSource.toRaster` shares the same buffer with screen shapes rather than repacking it.

The native analytic-field effect produces actual `Graphic` values directly. It validates image dimensions and byte count at the compact boundary; malformed native output falls back to the pure reference rendering, which uses the same compact projection. `LayerOutput.compact` and the `ToLayer (List Graphic)` instance also provide a general ephemeral computed-graphics path. The original `List Value` layout path remains valid for editable/persisted graph data.

## Equality and laws

The model must have **exact** structural equality, not a probabilistic image hash or an identity comparison that considers different contents equal. Lean's logical `ByteArray` is a wrapper around `Array UInt8`, whose logical constructor wraps a list. `rasterByteDecEq` decides exact equality by structural constructor/list equality in the kernel model, using no axioms. Its compiled implementation delegates to Lean's pre-existing `ByteArray.decEq`, the trusted packed-byte equality primitive `lean_sarray_dec_eq` already used by the screen's `Raster` type. Both are decisions of precisely `a = b`; the agreement theorem follows by proof irrelevance. This uses an existing trusted implementation, not a new unchecked algorithm.

A local instance derives `RasterSource` equality with this logical decision without changing global ByteArray equality. Tests directly rebuild the current Choice-enabled `Graphic`, `LayerResult`, `ProjectionAnswer` and `Form.same_sound` and retain their same dependency set, `[propext]`. The raster source decision itself is axiom-free. Screen conversion now has an axiom-free proof of identical bytes, not just equal length.

Literal/compact projection tests compare exact graphics and final screen shapes, including two separately allocated identical buffers and a one-byte-changed buffer. The drawing form comparison rejects the changed buffer. A backend-independent effect test injects packed pixels, verifies exact output, and checks malformed size fallback and invalid request rejection.

## Isolated native benchmark

For a 512×512 image (1,048,576 bytes), a native-compiled standalone benchmark compared the old list round-trip with the compact metadata path and exact equality of separately allocated buffers. On the development cloud host:

- old byte array → list, length check, list → byte array: approximately 181 ms per image;
- compact checked metadata path: below a meaningful millisecond-resolution measurement, without copying the byte buffer;
- old list equality (equal and last-byte-changed cases): approximately 54 ms per comparison;
- compact exact packed-byte equality: approximately 0.014 ms per comparison.

These are isolated overhead measurements, not a complete editor frame or renderer benchmark. A second run after the grouped root build measured the old conversion at 15.0 ms and old equality at 25.3 ms (host contention and build settings differ), while the compact metadata path remained allocation-free and exact equality was 0.0127 ms. Treat the exact-byte approach as the durable improvement, not a universal timing ratio. The native renderer, Canvas hex transport, GPU upload, and browser drawing have their own costs. The native compiled C was inspected to confirm the new source equality calls `lean_sarray_dec_eq`.

The legacy pure `implicitPreview` still returns a graph-style layout value, as required for ordinary structure. A compact `implicitPreviewCompact` is available for direct layer producers. A possible future optimization is binary image transport rather than the current hexadecimal Canvas wire encoding; an image-resource registry should only be considered if its identity/content/lifetime invariant is made explicit.
