#!/usr/bin/env bash
# Run from the repository root after lake build progred progred_integrity.
set -eu

# All input and clipboard operations belong to the private X server.
export original_display=${DISPLAY:-}
unset DISPLAY WAYLAND_DISPLAY DBUS_SESSION_BUS_ADDRESS SESSION_MANAGER
export SDL_VIDEODRIVER=x11
# This private Xvfb has no desktop file dialog. Force the documented SDL
# unavailable-backend path so the real in-editor path prompt is deterministic
# even on a CI host that happens to have zenity or a portal installed.
export SDL_FILE_DIALOG_DRIVER=progred-private-xvfb-no-backend
exec xvfb-run -a -s '-screen 0 1440x960x24' timeout 90 bash -eu <<'TEST'
test -n "$DISPLAY" && test "$DISPLAY" != "$original_display" || exit 1
test -n "$XAUTHORITY"
.lake/build/bin/progred_integrity private-display
if [[ -n "${PROGRED_WINDOW_EVIDENCE:-}" ]]; then
  # An explicit new CI evidence directory; never overwrite a prior test.
  [[ "$PROGRED_WINDOW_EVIDENCE" == /* ]]
  dir="$PROGRED_WINDOW_EVIDENCE"
  mkdir "$dir"
else
  dir=$(mktemp -d)
fi
echo "Window test files in $dir"

start() {
  launchLog="$dir/$1-launch.log"
  .lake/build/bin/progred >"$launchLog" 2>&1 &
  pid=$!
  id=$(xdotool search --sync --onlyvisible --pid "$pid")
  xdotool windowfocus "$id" mousemove 1430 950
  waitTitle "untitled - Progred"
}

# A file action is asynchronous. Wait for the actual title, then the
# normal shot delay also allows the scene to be presented.
waitTitle() {
  for ((i=0; i<100; i++)); do
    test "$(xdotool getwindowname "$id")" != "$1" || return 0
    sleep .05
  done
  echo "Expected title $1; got $(xdotool getwindowname "$id")" >&2
  exit 1
}

# Exercise the real native File action and SDL error callback, then type
# into the editor’s actual path prompt (never guess at an external dialog).
choosePath() {
  local before now
  before=$(grep -cF "no file dialog:" "$launchLog" || true)
  keys "$1"
  for ((i=0; i<100; i++)); do
    now=$(grep -cF "no file dialog:" "$launchLog" || true)
    [[ "$now" -le "$before" ]] || break
    sleep .05
  done
  [[ "$now" -gt "$before" ]] || { echo "No platform-dialog fallback" >&2; exit 1; }
  shot "$2"
  keys ctrl+a
  xdotool type --delay 15 "$dir/notes.gid"
  keys Return
  waitTitle "notes.gid - Progred"
}

keys() { xdotool key --delay 90 "$@"; }
shot() {
  sleep .5
  import -window "$id" "$dir/$1.png"
  echo "$1  $(xdotool getwindowname "$id")"
}
same() {
  compare -metric AE "$dir/$1.png${3:-}" "$dir/$2.png${4:-}" null: 2>"$dir/difference" || {
    echo "$1 and $2 differ by $(cat "$dir/difference") pixels" >&2
    exit 1
  }
}

start initial
shot initial
test ! -e "$dir/notes.gid"
choosePath ctrl+shift+s saveAsPath
test -s "$dir/notes.gid"
shot blankSaved
keys Tab Return
xdotool type --delay 35 '"Shopping'
keys Return shift+Return
xdotool type --delay 35 eggs
shot typed
test "$(xdotool getwindowname "$id")" = "* notes.gid - Progred"
# This private X server has no clipboard owner yet.
keys ctrl+a
shot selected
keys ctrl+v
shot emptyPaste
same selected emptyPaste
keys ctrl+End Home shift+End
xdotool type --delay 35 eggs
shot rowEnd
same typed rowEnd
keys ctrl+a ctrl+x
shot cut
if compare -metric AE "$dir/typed.png" "$dir/cut.png" null: 2>/dev/null; then
  echo "Cut left the window unchanged" >&2
  exit 1
fi
keys ctrl+v
shot pasted
same typed pasted
keys ctrl+z ctrl+z
shot restored
same typed restored
xdotool type --delay 35 ' and milk'
keys ctrl+s
waitTitle 'notes.gid - Progred'
shot saved
test -s "$dir/notes.gid"
grep -Fq '"Shopping\neggs and milk"' "$dir/notes.gid"
xdotool type more
shot changed
test "$(xdotool getwindowname "$id")" = '* notes.gid - Progred'
keys ctrl+z
shot undone
test "$(xdotool getwindowname "$id")" = 'notes.gid - Progred'
same saved undone
keys ctrl+a ctrl+c ctrl+v
shot identical
same saved identical
keys ctrl+shift+z
shot redone
same changed redone
keys ctrl+z
keys shift+Up shift+Down
shot backAtAnchor
same saved backAtAnchor
keys Escape
shot unselected
keys ctrl+q
wait "$pid"

start reopen
choosePath ctrl+o openPath
shot reopened
same unselected reopened

# Identical projections, then a long line viewed from opposite ends.
xdotool windowmove "$id" 0 0 windowsize "$id" 980 470
keys ctrl+backslash ctrl+shift+backslash ctrl+1
shot paired
left='[480x270+5+80]'
right='[480x270+495+80]'
same paired paired "$left" "$right"
keys Right ctrl+End
xdotool type --delay 20 ' and a long line that extends over the edge of either pane'
shot end
keys Home
shot beginning
same end beginning "$left" "$left"
if compare -metric AE "$dir/end.png$right" "$dir/beginning.png$right" null: 2>/dev/null; then
  echo "Moving to the beginning left the active pane unchanged" >&2
  exit 1
fi
keys ctrl+z Escape ctrl+backslash

# Moving only the inactive pane must not leave it blank on New.
keys ctrl+n ctrl+backslash
shot emptySplit
same emptySplit emptySplit "$left" "$right"
keys ctrl+4
sleep .5
shot unscrolled
xdotool mousemove 795 270 click --repeat 8 --delay 95 5 mousemove 1430 950
shot scrolled
if compare -metric AE "$dir/unscrolled.png" "$dir/scrolled.png" null: 2>/dev/null; then
  echo "Scrolling the other pane left the window unchanged" >&2
  exit 1
fi
keys ctrl+n
shot newSplit
same emptySplit newSplit
keys ctrl+q
wait "$pid"
echo 'Window test passed'
TEST
