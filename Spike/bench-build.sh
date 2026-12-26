#!/usr/bin/env bash
# Measure a real build with explicit resource constraints; no source is
# changed. Run in a fresh checkout for cold measurement and again unchanged
# to measure no-op incremental build. Avoid concurrent heavy linkers.
set -euo pipefail
cd "$(dirname "$0")/.."
target=${1:-progred_web}
: "${LEAN_NUM_THREADS:=2}"
export LEAN_NUM_THREADS
printf 'target %s\nLean threads %s\n' "$target" "$LEAN_NUM_THREADS"
command=(lake build "$target")
if command -v taskset >/dev/null && [[ -n "${PROGRED_BUILD_CPUS:-}" ]]; then
  command=(taskset -c "$PROGRED_BUILD_CPUS" "${command[@]}")
fi
python3 - "${command[@]}" <<'PY'
import subprocess, time, sys
started=time.monotonic()
child=subprocess.Popen(sys.argv[1:])
peak_tree=peak_single=0
while child.poll() is None:
    # ps RSS is KiB on Linux and macOS. Tree sum includes shared pages in
    # multiple workers, so this is a sampled upper-bound pressure estimate.
    try:
        rows=[tuple(map(int,line.split())) for line in subprocess.check_output(
            ['ps','-axo','pid=,ppid=,rss='],text=True).splitlines()]
        owned={child.pid}
        while True:
            more={pid for pid,ppid,_ in rows if ppid in owned}
            if more <= owned: break
            owned |= more
        sizes=[rss for pid,_,rss in rows if pid in owned]
        peak_tree=max(peak_tree,sum(sizes))
        peak_single=max(peak_single,max(sizes,default=0))
    except (subprocess.SubprocessError,ValueError):
        pass
    time.sleep(.1)
print(f"elapsed {time.monotonic()-started:.3f}s; sampled process-tree peak {peak_tree/1024:.1f} MiB; single process peak {peak_single/1024:.1f} MiB")
sys.exit(child.wait())
PY
