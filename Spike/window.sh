#!/usr/bin/env bash
# Run from the repository root after lake build progred.
set -eu

# All input and clipboard operations belong to the private X server.
export original_display=${DISPLAY:-}
unset DISPLAY WAYLAND_DISPLAY DBUS_SESSION_BUS_ADDRESS SESSION_MANAGER
export SDL_VIDEODRIVER=x11
exec xvfb-run -a -s '-screen 0 1440x960x24' timeout 60 bash -eu <<'TEST'
test -n "$DISPLAY" && test "$DISPLAY" != "$original_display" || exit 1
test -n "$XAUTHORITY"
dir=$(mktemp -d)
echo "Window test files in $dir"

start() {
  .lake/build/bin/progred "$dir/notes.gid" &
  pid=$!
  id=$(xdotool search --sync --onlyvisible --pid "$pid")
  xdotool windowfocus "$id" mousemove 1430 950
  sleep .5
}

keys() { xdotool key --delay 90 "$@"; }
shot() {
  sleep .5
  import -window "$id" "$dir/$1.png"
  echo "$1  $(xdotool getwindowname "$id")"
}
same() {
  compare -metric AE "$dir/$1.png" "$dir/$2.png" null: 2>"$dir/difference" || {
    echo "$1 and $2 differ by $(cat "$dir/difference") pixels" >&2
    exit 1
  }
}

start
keys Tab Return
xdotool type --delay 35 '"Shopping'
keys Return shift+Return
xdotool type --delay 35 eggs
shot typed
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
shot saved
grep -Fq '"Shopping\neggs and milk"' "$dir/notes.gid"
xdotool type more
shot changed
test "$(xdotool getwindowname "$id")" = '* notes.gid - Progred'
keys ctrl+z
shot undone
test "$(xdotool getwindowname "$id")" = 'notes.gid - Progred'
same saved undone
keys Escape
shot unselected
keys ctrl+q
wait "$pid"

start
shot reopened
same unselected reopened
keys ctrl+q
wait "$pid"
echo 'Window test passed'
TEST
