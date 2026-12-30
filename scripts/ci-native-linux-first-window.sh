#!/usr/bin/env bash
# Actual first-launch test in an isolated X server. Never uses the user's display.
set -euo pipefail
[[ "${GITHUB_ACTIONS:-}" == true && -n "${RUNNER_TEMP:-}" ]]
[[ $# == 1 && "$1" == /* && -d "$1" ]]
export FIRST_WINDOW_EVIDENCE="$1"
export original_display="${DISPLAY:-}"
unset DISPLAY WAYLAND_DISPLAY DBUS_SESSION_BUS_ADDRESS SESSION_MANAGER
export SDL_VIDEODRIVER=x11
exec xvfb-run -a -e "$FIRST_WINDOW_EVIDENCE/xvfb.log" -s '-screen 0 1440x960x24' timeout 120 bash -Eeu <<'WINDOW'
trap 'echo "First-window gate failed at line $LINENO (status $?): $BASH_COMMAND" >&2' ERR
test -n "$DISPLAY" && test "$DISPLAY" != "$original_display"
test -n "$XAUTHORITY"
# Xvfb signalling startup does not itself prove a working drawable X11
# connection. Check the actual private display before querying Vulkan.
waitX11() {
  local geometry i
  for i in {1..20}; do
    if geometry=$(timeout 2 xdotool getdisplaygeometry 2>>"$FIRST_WINDOW_EVIDENCE/x11-ready.log"); then
      printf 'X11 geometry: %s (attempt %s)\n' "$geometry" "$i" | tee -a "$FIRST_WINDOW_EVIDENCE/x11-ready.log"
      [[ "$geometry" == '1440 960' ]] || { echo 'Unexpected private X11 geometry' >&2; return 1; }
      return 0
    fi
    printf 'X11 connection unavailable (attempt %s)\n' "$i" >> "$FIRST_WINDOW_EVIDENCE/x11-ready.log"
    sleep .2
  done
  cat "$FIRST_WINDOW_EVIDENCE/x11-ready.log" >&2
  return 1
}
# Record the real software Vulkan adapter under that exact private display.
# Retry only the observed transient XCB connection failure, never an adapter,
# surface or other Vulkan error. Progred itself still runs exactly once.
ready=0
for attempt in {1..3}; do
  waitX11
  if timeout 20 vulkaninfo --summary > "$FIRST_WINDOW_EVIDENCE/vulkaninfo.txt" 2>&1; then
    ready=1
    break
  fi
  cp "$FIRST_WINDOW_EVIDENCE/vulkaninfo.txt" "$FIRST_WINDOW_EVIDENCE/vulkaninfo-attempt-$attempt.txt"
  cat "$FIRST_WINDOW_EVIDENCE/vulkaninfo.txt" >&2
  grep -Fq 'XCB failed to connect to the X server' "$FIRST_WINDOW_EVIDENCE/vulkaninfo.txt" || exit 1
  sleep .3
done
[[ "$ready" == 1 ]] || { echo 'Private Vulkan XCB preflight never succeeded' >&2; exit 1; }
grep -Ei 'llvmpipe|lavapipe' "$FIRST_WINDOW_EVIDENCE/vulkaninfo.txt"
# Ordinary make run: no filenames, projection modes or hidden launch args.
# The bounded X server and timeout own the entire test process group.
make run > "$FIRST_WINDOW_EVIDENCE/first-launch.txt" 2>&1 &
pid=$!
trap 'kill "$pid" 2>/dev/null || true' EXIT
id="$(xdotool search --sync --onlyvisible --name '^untitled - Progred$' | head -n 1)"
test -n "$id"
xdotool windowfocus "$id"
xdotool getwindowname "$id" > "$FIRST_WINDOW_EVIDENCE/title.txt"
grep -Fx 'untitled - Progred' "$FIRST_WINDOW_EVIDENCE/title.txt"
# A stable window title alone is insufficient evidence of drawn pixels.
sleep .5
import -window "$id" "$FIRST_WINDOW_EVIDENCE/first-window.png"
test "$(identify -format '%k' "$FIRST_WINDOW_EVIDENCE/first-window.png")" -gt 2
# The actual native Examples shortcut opens the bundled tour, rather than
# requiring a CLI document argument. Wait for asynchronous document work.
xdotool key --delay 100 ctrl+4
changed=0
for _ in {1..30}; do
  sleep .25
  import -window "$id" "$FIRST_WINDOW_EVIDENCE/tour-window.png"
  if compare -metric AE "$FIRST_WINDOW_EVIDENCE/first-window.png" "$FIRST_WINDOW_EVIDENCE/tour-window.png" null: 2>"$FIRST_WINDOW_EVIDENCE/pixel-difference.txt"; then
    continue
  else
    test "$?" = 1
    # A caret or focus repaint is not evidence that the notebook opened.
    # The tour lays out many rows and must change a substantial pixel count.
    if awk '($1+0)>1000 {ok=1} END {exit !ok}' "$FIRST_WINDOW_EVIDENCE/pixel-difference.txt"; then
      changed=1
      break
    fi
  fi
done
test "$changed" = 1
test "$(identify -format '%k' "$FIRST_WINDOW_EVIDENCE/tour-window.png")" -gt 2
xdotool key --delay 90 ctrl+q
wait "$pid"
trap - EXIT
echo 'First window and bundled tour presented through ordinary make run'
WINDOW
