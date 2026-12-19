import Progred.Model

/-! Documents made to be timed: a notebook of as many entries as asked. -/

open Progred

/-- Ten cells that entries refer to: each a named value. -/
def shared : List CellId :=
  ["0a11b6dc2ad3a4f3b1c9d0a53c7f2e01", "1b22c7ed3be4b5a4c2dae1b64d8a3f12", "2c33d8fe4cf5c6b5d3ebf2c75e9b4a23",
   "3d44e9af5da6d7c6e4fca3d86fac5b34", "4e55fab06eb7e8d7f5adb4e97abd6c45", "5f66abc17fc8f9e8a6bec5fa8bce7d56",
   "6a77bcd28ad9aaf9b7cfd6ab9cdf8e67", "7b88cde39beabbaac8dae7bcadea9f78", "8c99def4acfbccbbd9ebf8cdbefbaa89",
   "9daaefa5bdacddccEafca9decfacbb9a".toLower].map cell!

def sharedValue (k n : Nat) : Value :=
  Value.ofKind Kinds.valueWrapper [(Kinds.name, Value.text s!"shared {k}"), (Kinds.value, Value.u64 n.toUInt64)]

/-- A notebook of `n` entries, each a record of a few fields and a list, and
a reference to one of ten shared cells, which it shows. -/
def notebook (n : Nat) : Document :=
  let record (fields : List (CellId × Value)) : Value := .record (Ordered.ofList fields)
  let entry (i : Nat) : Value :=
    record [(Kinds.name, Value.text s!"entry {i}"),
      (Kinds.fields, Value.listOf ((List.range 12).map fun j => Value.u64 (i * j).toUInt64)),
      (Kinds.function, .cell (shared[i % 10]!)),
      (Kinds.body, record [(Kinds.name, Value.text "some words that make the line long enough to wrap around"),
        (Kinds.value, Value.u64 i.toUInt64), (Kinds.params, Value.text "and a second field of text, to be sure it does")])]
  { root := some (Value.ofKind Kinds.notebook [(Kinds.entries, Value.listOf ((List.range n).map entry))]),
    cells := (List.range 10).foldl (fun cells k => cells.insert shared[k]! (sharedValue k 0)) {} }

/-- The same entries as a list at the root, which is one part. -/
def single (n : Nat) : Document :=
  let d := notebook n
  { d with root := match d.root.bind (·.field? Kinds.entries) with
      | some entries => some entries
      | none => d.root }
