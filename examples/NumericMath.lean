/-! The same numbers can be written in several actual Lean literal forms. -/

def hexAnswer : Nat := 0x2A
def binaryAnswer : Nat := 0b10_1010
def octalAnswer : Nat := 0O52
def decimalAnswer : Nat := 4_2
theorem sameAnswer : hexAnswer = binaryAnswer ∧ binaryAnswer = octalAnswer ∧ octalAnswer = decimalAnswer := by
  decide

def decimalFraction : Float := 1.25
def scientificFraction : Float := 1.25E+0
def negativeExponent : Float := 12_5e-2
#guard decimalFraction == scientificFraction && scientificFraction == negativeExponent

/-- Adjacent projection notation requires the actual numeric token boundary. -/
def adjacent : UInt32 := 0xA.toUInt32
#guard adjacent == 10
