#!/usr/bin/env bash
# Actual first-launch test in an isolated X server. Never uses the user's display.
set -euo pipefail
[[ "${GITHUB_ACTIONS:-}" == true && -n "${RUNNER_TEMP:-}" ]]
[[ $# == 1 && "$1" == /* && -d "$1" ]]
export FIRST_WINDOW_EVIDENCE="$1"
export original_display="${DISPLAY:-}"
unset DISPLAY WAYLAND_DISPLAY DBUS_SESSION_BUS_ADDRESS SESSION_MANAGER
export SDL_VIDEODRIVER=x11
exec xvfb-run -a -s '-screen 0 1440x960x24' timeout 120 bash -eu <<'WINDOW'
test -n "$DISPLAY" && test "$DISPLAY" != "$original_display"
test -n "$XAUTHORITY"
# Record the real software Vulkan adapter under the same private X server.
vulkaninfo --summary > "$FIRST_WINDOW_EVIDENCE/vulkaninfo.txt" 2>&1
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
