#!/usr/bin/env bash
# Authored trusted test fixture, deliberately same logical exporter-root
# name but separate source project. Never place this file beside the
# tracked authority except during a disposable negative build test.
set -euo pipefail
out="$(realpath "$1")"
mkdir -p "$out/dynamic-fixture/Progred"
cat > "$out/dynamic-fixture/Progred/LeanBuildMain.lean" <<'LEAN'
import Lean.Elab.Command
run_cmd Lean.Elab.Command.liftCoreM (Lean.Parser.addToken "«blockedType»" .global)
def main (_args : List String) : IO UInt32 := pure 0
LEAN
.lake/build/bin/progred_lean import-authoritative "$out/dynamic-fixture/Progred/LeanBuildMain.lean" "$out/DynamicRoot.original.lean.gid" --trusted --root "$out/dynamic-fixture"
lake env lean --run studies/progred-staged-root/RootBadType.lean "$out/DynamicRoot.original.lean.gid" "$out/DynamicRoot.edited.lean.gid" '«blockedType»'
lake env lean --run studies/progred-staged-root/RootBadType.lean Progred/LeanBuildMain.lean.gid "$out/LeanBuildMain.bad-type.lean.gid" '«missingStage1Type»'

# A real same-logical-root graph with a downstream import would form a
# cycle if Stage0 let it reach stock dependency discovery.
mkdir -p "$out/cycle-fixture/Progred"
cat > "$out/cycle-fixture/Progred/LeanBuildMain.lean" <<'LEAN'
import Progred.Scrub
def main (_args : List String) : IO UInt32 := pure 0
LEAN
.lake/build/bin/progred_lean import-authoritative "$out/cycle-fixture/Progred/LeanBuildMain.lean" "$out/CycleRoot.lean.gid" --trusted --root "$out/cycle-fixture"
