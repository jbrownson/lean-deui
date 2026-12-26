from pathlib import Path
import os, subprocess, sys
root=Path(__file__).resolve().parent.parent
for mode in ('direct','qemu'):
    try:
        r=subprocess.run([str(root/'lean32'),'--version'],env={**os.environ,'PROGRED_LEAN32_MODE':mode},text=True,capture_output=True,timeout=30)
        out=(r.stdout+r.stderr).strip()
        print(f'{mode}: exit={r.returncode} {out}',file=sys.stderr)
        # Exact fork sometimes emits version then exits nonzero; compare identity.
        if '4.33.0-pre' in out and '5d69741' in out:
            print(mode);sys.exit(0)
    except (OSError,subprocess.TimeoutExpired) as e:print(f'{mode}: {e}',file=sys.stderr)
sys.exit('No matching 32-bit Lean compiler could execute.')
