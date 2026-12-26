from pathlib import Path
import re
root=Path(__file__).resolve().parent.parent/'project'
for f in [*root.joinpath('Progred').rglob('*.lean'),*root.joinpath('Deui').rglob('*.lean')]:
 s=f.read_text();t=re.sub(r'\b(ite_eq_left|ite_eq_right|dite_eq_left|dite_eq_right)\b',lambda m:{'ite_eq_left':'if_pos','ite_eq_right':'if_neg','dite_eq_left':'dif_pos','dite_eq_right':'dif_neg'}[m.group()],s)
 if s!=t:f.write_text(t)
f=root/'Progred/Gid.lean';s=f.read_text().replace('  withPtrEq a b (fun _ => decide (a = b)) (by intro h; simp [h])','  decide (a = b)');f.write_text(s)
f=root/'Progred/Moves.lean';s=f.read_text().replace('/-- The selection after a press at a point.','/-- Lean 4.33 compatibility: convert signed device coordinates via magnitude. -/\nprivate def signedCoordinate (n : Int) : Float :=\n  if n < 0 then -n.natAbs.toFloat else n.natAbs.toFloat\n\n/-- The selection after a press at a point.').replace('⟨p.x.count.toFloat, p.y.count.toFloat⟩','⟨signedCoordinate p.x.count, signedCoordinate p.y.count⟩');f.write_text(s)
f=root/'Progred/Laws.lean';s=f.read_text().replace('by simp [String.foldl]','by exact String.foldl_eq_foldl_toList');f.write_text(s)
