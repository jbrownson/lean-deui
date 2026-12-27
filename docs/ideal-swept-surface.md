# Ideal knurled surface (native editor)

Open the separate structured document in the native Progred editor:

```sh
lake exe progred examples/fidget-cube-ideal.gid
```

The document retains the same editable size, chamfer, control depth, knurl
density, engagement, ball radius, material and path strategy as the original
fidget-cube. It adds a separately labeled ideal swept-surface projection alongside
the original analytic base, sampled six-face stock, authored diagonal passes,
indexed raster and review-only CAM program. The original examples/fidget-cube.gid
is unchanged.

The ideal image is a volumetric CSG difference of the authored analytic base
and continuous spherical cutter sweeps along the actual disconnected path rows
in the six explicit indexed orientations. A bounded pure Lean specialized BVH
accelerates this field without expanding thousands of cutters into an expression
tape. This is ideal finishing geometry, not rough-stock, holder, shank, fixture,
controller or collision simulation; never treat the preview as machine validation.
The sampled machining stock and checked export remain separate.

The default authored ideal image is 96×96, with 160×160 also supported and tested.
The existing exact camera/sampling and resolution guard remain unchanged. Native
generation-safe progressive rendering uses final pixel centres. The native
typed projection plus RGBA export measured about 1.7–2.5 seconds at 96 and
4.4–4.7 seconds at 160 in the verified study; timings are total operations,
not isolated pure-let timing. Exact native pixels, prior generated-F64/JS and
Chromium Worker results agree. The public browser demo continues to expose
the original fixture; the dedicated packed swept-volume Worker is a separate
follow-up, so this new fixture is native-only for now.

Regression:

```sh
lake exe ideal_sweep_check examples/fidget-cube-ideal.gid ideal-evidence
```
