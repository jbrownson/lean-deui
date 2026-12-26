def f (s : String) := [String.ofList s.toList]
def pieces : List Nat → Nat → List Char → List String
  | [], _, rest => [String.ofList rest]
  | stop :: stops, start, rest =>
    let n := stop - start
    String.ofList (rest.take n) :: pieces stops stop (rest.drop n)
def main : IO Unit := do
  IO.println (repr (f "abc"))
  IO.println (repr (pieces [4,8] 0 "one two three".toList))
