#!/usr/bin/env bash
# The actual API + native Window/worker regression after its executables
# are built. Graph copies stay in disposable work, not the artifacts.
set -euo pipefail
out="${1:?evidence directory}"
work="${2:?disposable work directory}"
mode="${3:-probe}"
base="$PWD"
mkdir -p "$out" "$work/fixture" "$work/physical"
out="$(cd "$out" && pwd)"
work="$(cd "$work" && pwd)"
case "$mode" in
  probe) worker="$base/.lake/build/bin/native_check_ui_check" ;;
  linked-main) worker="$base/.lake/build/bin/progred" ;;
  *) echo "Expected probe or linked-main worker" >&2; exit 2 ;;
esac
LEAN_PATH="$base/.lake/build/lib/lean" lean --run studies/progred-lean-check/CheckReportCheck.lean 2>&1 | tee "$out/check-api.log"
LEAN_PATH="$base/.lake/build/lib/lean" lean --run studies/progred-lean-check/CanonicalHeadingCheck.lean --fixture-only 2>&1 | tee "$out/canonical-heading.log"
cat > "$work/fixture/NativeCheckUI.lean" <<'LEAN'
def baseValue : Nat := 7
theorem baseLaw : baseValue = 7 := rfl
def spareValue : Nat := 42
-- Deliberate diagnostic fixture: acceptance must retain this warning.
theorem caution : True := by sorry
LEAN
"$base/.lake/build/bin/progred_lean" import-authoritative "$work/fixture/NativeCheckUI.lean" "$work/fixture/NativeCheckUI.lean.gid" --trusted --root "$work/fixture" --compact 2>&1 | tee "$out/import.log"
"$base/.lake/build/bin/native_check_ui_check" "$work/fixture/NativeCheckUI.lean.gid" "$work/physical" 2>&1 | tee "$out/physical.log"
test "$(cat "$work/physical/verified.txt")" = true
grep -F 'Actual native trusted check: cancel, dirty valid with warnings, dirty proof failure, exact compiler diagnostic copy, canonical declaration/Back, Undo and recheck, no saved-file writes or history changes passed' "$out/physical.log"
# These are the actual unsaved graphs exported ONLY by the regression.
# Recheck independently; on ARM64 this exercises the linked Main entry.
for kind in valid invalid; do
  "$worker" --trusted-check-worker "$work/physical/$kind-unsaved.gid" "$work/$kind-second.json"
  cmp "$work/physical/$kind-report.json" "$work/$kind-second.json"
  cp "$work/$kind-second.json" "$out/$kind-report.json"
done
echo "Exact repeated native worker reply parity passed ($mode)" | tee "$out/worker-parity.log"
cat > "$work/CheckAxioms.lean" <<'LEAN'
import Progred.NativeCheck
#print axioms Progred.NativeCheck.completed_readOnly
LEAN
lake env lean "$work/CheckAxioms.lean" 2>&1 | tee "$out/axioms.log"
grep -F "'Progred.NativeCheck.completed_readOnly' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/axioms.log"
cat > "$work/CheckReadOnlySabotage.lean" <<'LEAN'
import Progred.NativeCheck
open Progred
example (m : Model) (report : CheckReport) :
    (NativeCheck.completed m report).undo = [] := by
  exact (NativeCheck.completed_readOnly m report).2.1
LEAN
if lake env lean "$work/CheckReadOnlySabotage.lean" > "$out/sabotage.log" 2>&1; then
  echo "Incorrect clear-undo check law accepted"; exit 1
fi
grep -F 'error: Type mismatch' "$out/sabotage.log"
cp "$work/physical/"*-scene.json "$out/"
test -z "$(find "$out" -name '*.gid' -print -quit)"
printf 'true\n' > "$out/verified.txt"
