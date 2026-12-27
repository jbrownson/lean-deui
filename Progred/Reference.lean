import Progred.Graph
import Progred.Boxed

/-! A reference result shows the enclosing record's projection on one line.
Keep the path of the stored use through projection. Matching text alone
cannot distinguish a field from its value or two cells with the same name. -/

namespace Progred.Graph

structure Preview where
  before : String
  hit : String
  after : String

def Preview.text (p : Preview) : String := p.before ++ p.hit ++ p.after

namespace Use

private structure Run where
  text : String
  hit : Bool := false

private def oneLine (s : String) : String := (s.replace "\n" " ").replace "\r" " "

mutual
/-- Read the compact alternative of the same form that draws the record.
Columns become space-separated phrases. Slots retain their original paths. -/
private def runs (u : Use) (slots : Array Run) : Form → List Run
  | .text s .. | .caption s .. | .line _ s .. | .wrapped s .. | .subscript s => [⟨oneLine s, false⟩]
  | .linkedText link _ => [⟨oneLine link.expected,false⟩]
  | .marked o f =>
    let parts := runs u slots f
    if o.path == u.path && o.kind == (if u.key then .label else .value) then
      [⟨String.join (parts.map (·.text)), true⟩]
    else parts
  | .slot i => slots[i]?.toList
  | .alt f _ | .indent f | .center f | .pad _ f | .border f => runs u slots f
  | .row fs => runList u slots false fs
  | .col fs .. | .flow _ _ fs => runList u slots true fs
  | .panes a b => runs u slots a ++ [⟨" · ", false⟩] ++ runs u slots b
  | .around delim f =>
    let (left, right) := match delim with
      | .paren => ("(", ")") | .bracket => ("[", "]") | .brace => ("{", "}")
    [⟨left, false⟩] ++ runs u slots f ++ [⟨right, false⟩]
  | .frame => [⟨"□", false⟩]
  | .drawing .. => [⟨"…", false⟩]
  | .rule => [⟨"/", false⟩]
  | .space _ => [⟨" ", false⟩]
  | .point | .strip .. | .disclosure _ => []

private def runList (u : Use) (slots : Array Run) (spaced : Bool) : List Form → List Run
  | [] => []
  | f :: fs => runs u slots f ++ (if spaced && !fs.isEmpty then [⟨" ", false⟩] else []) ++
      runList u slots spaced fs
end

/-- Stop at direct children. In particular a reference never expands its
definition and a notebook's entries never expand into the browser. -/
private def child (m : Model) (v : Value) : String :=
  match v with
  | .blob _ => "…"
  | .cell id => if m.preset == .raw then id.short else m.doc.shown m.library id
  | _ => summary m v

def preview (u : Use) (m : Model) : Preview := Id.run do
  let name := oneLine (child m (.cell u.cell))
  let path := u.path.dropLast
  let some (.key field) := u.path.getLast? | return ⟨"", name, ""⟩
  let some fields := u.parent | return ⟨"", name, ""⟩
  let slots := fields.toList.toArray.map fun (k, v) =>
    (⟨oneLine (child m v), !u.key && k == field⟩ : Run)
  let label := Derived.label path (.value false) (.record fields)
  let seen : Display.Seen :=
    { preset := m.preset, layouts := m.layouts, results := m.results, extraLib := m.extraLib }
  let heading := (fields.indexOf? Kinds.isa).map Form.slot
  let form := Derived.own (fun look view l => Boxed.drawn look view l heading) (seen, m.doc.cells) label
  let parts := runs u slots form
  let before := parts.takeWhile (!·.hit)
  let join := fun xs : List Run => String.join (xs.map (·.text))
  match parts.drop before.length with
  | focus :: after => return ⟨join before, focus.text, join after⟩
  | [] =>
    -- A projection can leave the key implicit or hide an entire field.
    let other := if u.key then child m ((fields.get? field).getD (.cell u.cell)) else child m (.cell field)
    let context := join before
    let lead := if context.isEmpty then "" else context ++ "  ·  "
    if u.key then return ⟨lead, name, ": " ++ oneLine other⟩
    return ⟨lead ++ oneLine other ++ ": ", name, ""⟩

end Use
end Progred.Graph
