#!/bin/bash
set -euo pipefail
if [[ "$(uname -s)" != Darwin || "$(uname -m)" != arm64 ]]; then
  echo "Requires real Apple Silicon Metal hardware; no software fallback" >&2; exit 77
fi
sw_vers
system_profiler SPDisplaysDataType
sysctl -n hw.memsize
if ! xcrun swift -e 'import Metal; import Foundation; guard let d = MTLCreateSystemDefaultDevice() else { print("Metal device unavailable in this environment"); exit(77) }; print("Metal: \(d.name) unified=\(d.hasUnifiedMemory) maxBufferLength=\(d.maxBufferLength)")'; then
  echo "Metal not exposed to this execution environment. Do not run GPU benchmark." >&2
  exit 77
fi
if [[ $# == 0 ]]; then
  echo "Real Metal preflight only. No workloads dispatched."; exit 0
fi
if [[ $# != 3 || "$1" != "--historical-binary" ]]; then
  echo "Usage: $0 [--historical-binary CHECKOUT TEST_BINARY]"; exit 2
fi
checkout="$(cd "$2" && pwd -P)"
binary="$(cd "$(dirname "$3")" && pwd -P)/$(basename "$3")"
[[ "$(git -C "$checkout" rev-parse HEAD)" == 29b830638bc37bb8edc44c0808585fbf6bb3e91d ]]
[[ "$binary" == "$checkout/"* && -x "$binary" ]]
echo "Historical CPU baseline on exact archived fixture; GPU dispatch not automatic"
cd "$checkout"
# CAM_GPU is unset rather than set "0", because historical code may test presence.
env -u CAM_GPU -u CAM_GPU_STOCK CAM_PROGRESS=0.5 CAM_HEIGHT=72 \
  "$binary" cam_render_profile --ignored --nocapture --test-threads=1
