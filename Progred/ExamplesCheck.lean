import Progred.ExampleSources
import Progred.GidText

/-! The normal library build checks every menu document independently
of the axiom guards, so a GID edit does not rerun proof-only modules. -/

-- Parse every bundled example with the same reader as the editor.
open Progred in
#eval show IO Unit from do
  for command in Menu.all.flatMap Menu.commands do
    if let .example which := command then
      if let .error problem ← GidText.parse which.source then
        throw (IO.userError s!"{command.label}: {problem}")
