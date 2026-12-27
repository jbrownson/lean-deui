import Progred.Spec
import Progred.ProjectionFields
import Progred.LeanData
import Progred.Builtin
import Progred.Display

open Progred Deui

#guard (LeanData.checked [1,2] (.leaf "bad" [3])).bytes == [1,2]
#guard (LeanData.Piece.node "outer" [.leaf "identifier" [65], .leaf "trivia" [32]]).bytes == [65,32]
#guard (Builtin.function? Builtin.Layout.disclose).isSome
#guard (Node.disclose "proof" (.mono "rfl" "ink")).hasDisclosure
#guard !(Node.disclose "editable" (.part Kinds.name)).hasDisclosure
#guard (Node.either [.part Kinds.name,.disclose "text" (.part LeanData.spelling)]).fieldKeys == [Kinds.name,LeanData.spelling]

example (bs : List UInt8) (p : LeanData.Piece) : (LeanData.checked bs p).bytes = bs :=
  LeanData.checked_bytes bs p

example (c c' : Display.Seen) (h : Display.still c c' = true) : c' = c :=
  Display.eq_of_still c c' h

#check LeanData.theoremParts_bytes
#check LeanData.theoremSignature_bytes
#check ProjectionFields.projected
#check ProjectionFields.notebook
#print axioms LeanData.checked_bytes
#print axioms LeanData.theoremParts_bytes
#print axioms LeanData.theoremSignature_bytes
#print axioms Display.eq_of_still
#print axioms ProjectionFields.projected
#print axioms ProjectionFields.notebook
#print axioms Spec.insert_preserves
