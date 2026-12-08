import Progred.Display

/-! Selections to try a view with: what the checks of one way of drawing
against another go through. -/

open Progred

/-- The selections to try at an occurrence: typing over a value, a hole
being filled, an element, a field or an entry being added, a label typed. -/
def selectionsAt (o : Occ) : List Selection :=
  let typed (query : Bool) : Editing :=
    if query then .query { text := "ab", caret := 1 } else .draft { text := "ab", caret := 1 }
  let fresh : CellId := cell! "5e1ec7ed00000000000000000000abcd"
  match o.kind with
  | .value =>
    [{ path := o.path, editing := some (typed false) }, { path := o.path, editing := some (typed true) },
     { path := o.path, editing := some (.line 1) }]
  | .hole =>
    [{ path := o.path, stage := .pending, editing := some (typed true) },
     { path := o.path, editing := some (typed true) }, { path := o.path, stage := .pending }]
  | .insertion => [{ path := o.path, stage := .pending }, { path := o.path, stage := .pending, editing := some (typed true) }]
  | .fieldEnd =>
    [{ path := o.path, stage := .label, editing := some (typed false) },
     { path := o.path ++ [.key fresh], stage := .pending },
     { path := o.path ++ [.key Kinds.returns], stage := .pending, editing := some (typed true) },
     { path := o.path ++ [.key Kinds.type_], stage := .pending }]
  | .label => [{ path := o.path, stage := .pending }]
  | .entryPoint =>
    [{ path := Display.entriesPath ++ [.element [7, 7, 7]], stage := .pending, anchor := some o.path },
     { path := Display.entriesPath ++ [.element [7, 7, 7]], stage := .pending, anchor := some o.path,
       editing := some (typed true) }]
  | .computed => []
