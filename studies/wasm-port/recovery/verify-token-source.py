"""Verify native Token proof modulo the exact Lean 4.33 spelling migration."""
import re
import sys
from pathlib import Path

names = {
    "ite_eq_left": "if_pos",
    "ite_eq_right": "if_neg",
    "dite_eq_left": "dif_pos",
    "dite_eq_right": "dif_neg",
}
native = Path(sys.argv[1]).read_text()
generated = Path(sys.argv[2]).read_text()
expected = re.sub(r"\b(ite_eq_left|ite_eq_right|dite_eq_left|dite_eq_right)\b",
                  lambda m: names[m.group()], native)
if generated != expected:
    raise SystemExit("Unexpected generated Token source (beyond exact theorem spelling migration)")
print("Native Token proof source matches after the exact Lean 4.33 theorem spelling migration")
