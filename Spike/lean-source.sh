#!/usr/bin/env bash
# Real parser trees spell exactly their imported source.
set -euo pipefail
cd "$(dirname "$0")/.."
exe=.lake/build/bin/progred_lean
dir="$(mktemp -d)"
trap 'rm -rf "$dir"' EXIT
roundtrip() {
  local file="$1"
  shift
  "$exe" import "$file" "$dir/source.gid" "$@"
  "$exe" export "$dir/source.gid" "$dir/restored.lean"
  cmp "$file" "$dir/restored.lean"
  if "$exe" export "$dir/source.gid" "$dir/restored.lean" >/dev/null 2>&1; then
    echo "overwrote an existing file" >&2; exit 1
  fi
  rm "$dir/source.gid" "$dir/restored.lean"
}
roundtrip Deui/Raster.lean --elaborate
roundtrip Progred/CAD.lean
cat > "$dir/trivia.lean" <<'SRC'
/- Unicode, indentation, and the comment must all survive. α → β -/
import Lean

def identity (α : Type) (x : α) : α := x

syntax "square!" term:max : term
macro_rules | `(square! $x) => `($x * $x)

def square : Nat := square! 3

theorem square_eq : square = 9 := rfl
-- EOF retains this comment, not just the parsed commands.
SRC
roundtrip "$dir/trivia.lean" --elaborate
# Edit the actual structured token leaf of a proof. The exported and
# checked bytes must change, not just the projected display.
cat > "$dir/proof.lean" <<'SRC'
import Lean
theorem result : (2 : Nat) + 2 = 4 := rfl
SRC
"$exe" import "$dir/proof.lean" "$dir/proof.gid" --elaborate
"$exe" check "$dir/proof.gid" --trusted
# Untrusted use must refuse to execute the source.
if "$exe" check "$dir/proof.gid" >/dev/null 2>&1; then
  echo "check allowed execution without trust flag" >&2; exit 1
fi
python3 - "$dir/proof.gid" "$dir/edited.gid" <<'PY2'
import sys
from pathlib import Path
text = Path(sys.argv[1]).read_text()
needle = 'exact_spelling: "4",'
assert text.count(needle) == 1
Path(sys.argv[2]).write_text(text.replace(needle, 'exact_spelling: "5",'))
PY2
"$exe" export "$dir/edited.gid" "$dir/edited.lean"
grep -q '= 5 := rfl' "$dir/edited.lean"
if "$exe" check "$dir/edited.gid" --trusted; then
  echo "invalid proof passed checking" >&2; exit 1
fi
printf 'Lean source graph: exact roundtrip, trusted syntax, edited token export, and broken proof rejection passed.\n'
