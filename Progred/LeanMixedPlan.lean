import Progred.LeanAuthoritative
import Lean.Data.Json

/-! The native mixed-project planner reads ordinary text headers with
Lean's parser and authoritative GID headers directly from stored Syntax.
No elaboration or text parsing occurs for GID planning. The driver
builds in an independent fresh artifact root; this is not Lake. -/

open Lean Progred Lean.Elab
open Progred.LeanSyntax Progred.LeanCompile Progred.LeanAuthoritative
namespace Progred.LeanMixedPlan

structure Node where
  moduleName : Name
  source : System.FilePath
  graph : Bool
  imports : Array Import
  deriving Inhabited

private def portable : Name → Bool
  | .anonymous => true
  | .str p s => portable p && !s.isEmpty && s.toList.all (fun c =>
      ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || c == '_')
  | .num .. => false

private def checkedImports (stx : Syntax) : Except String (Array Import) := do
  let h : HeaderSyntax := ⟨stx⟩
  match h with
  | `(Parser.Module.header| $[module%$_]? $[prelude%$_]? $importsStx*) =>
    for imp in importsStx do
      match imp with
      | `(Parser.Module.import| $[public%$_]? $[meta%$_]? import $[all%$_]? $n) =>
        unless n.raw.isIdent do throw "Non-identifier import module"
      | _ => throw "Malformed import header"
    let imports := h.imports
    unless imports.all (fun i => !i.module.isAnonymous && portable i.module) do
      throw "Nonportable imported module name"
    return imports
  | _ => throw "Malformed module header"

private def readNode (root : System.FilePath) (input : String) : IO Node := do
  let path := System.FilePath.mk input
  let graph := input.endsWith ".lean.gid"
  check (graph || input.endsWith ".lean") "Expected .lean or .lean.gid source"
  let path ← IO.FS.realPath path
  let text := if graph then path.withExtension "" else path
  let gid := text.addExtension "gid"
  check (!(← text.pathExists) || !(← gid.pathExists)) s!"Competing .lean and .lean.gid: {text}"
  let (n,header) ← if graph then do
      let m ← getOK (decodeEditor (← loadGid path))
      pure (m.moduleName,m.header)
    else do
      let n ← moduleNameOfFileName path (some root)
      let (header,_,msgs) ← Parser.parseHeader (Parser.mkInputContext (← IO.FS.readFile path) path.toString)
      requireNoErrors msgs "Ordinary source header failed parsing"
      pure (n,header.raw)
  check (!n.isAnonymous && portable n) "Nonportable logical module name"
  let expected := modToFilePath root n (if graph then "lean.gid" else "lean")
  check (path == expected) s!"Source path does not agree with logical module {n}: {path}"
  return ⟨n,path,graph,← getOK (checkedImports header)⟩

private def order (nodes : List Node) : Except String (Array Node) := do
  let names := nodes.map (·.moduleName)
  unless names.eraseDups == names do throw "Duplicate input module identity"
  let mut remaining := nodes.mergeSort (fun a b => a.moduleName.toString ≤ b.moduleName.toString)
  let mut done : Array Node := #[]
  for _ in [:nodes.length] do
    let some next := remaining.find? (fun n => n.imports.all fun i =>
      !names.contains i.module || done.any (fun d => d.moduleName == i.module))
      | throw s!"Cycle among selected module headers: {remaining.map (·.moduleName)}"
    done := done.push next
    remaining := remaining.filter (fun n => n.moduleName != next.moduleName)
  return done

private structure External where
  moduleName : Name
  path : System.FilePath
  sysroot : Bool
  imports : Array Import
  deriving Inhabited

private partial def visitExternal (root external builtin : System.FilePath) (selected : List Name)
    (visited : IO.Ref (Std.HashMap Name External)) (parent name : Name) : IO Unit := do
  check (!name.isAnonymous && portable name) "Nonportable external import"
  if selected.contains name then
    throw (IO.userError s!"Cached external {parent} depends on selected module {name}; select its source explicitly")
  if (← visited.get).contains name then return
  let localText := modToFilePath root name "lean"
  let localGid := modToFilePath root name "lean.gid"
  check (!(← localText.pathExists) && !(← localGid.pathExists))
    s!"Project-local import {name} omitted; select its source explicitly"
  let path ← findOLean name
  check (← path.pathExists) s!"Missing external module artifact: {name}"
  let actual ← IO.FS.realPath path
  let expected := modToFilePath external name "olean"
  let system := modToFilePath builtin name "olean"
  check (actual == expected || actual == system) s!"Unexpected external module resolution: {name}"
  check (!(← expected.pathExists) || !(← system.pathExists)) s!"External artifact shadows compiler module {name}"
  let (data,_) ← readModuleData actual
  visited.modify (·.insert name ⟨name,actual,actual == system,data.imports⟩)
  for imp in data.imports do
    visitExternal root external builtin selected visited name imp.module

private def importJson (i : Import) : Json :=
  Json.mkObj [("module",toJson i.module.toString),("importAll",toJson i.importAll),
    ("isExported",toJson i.isExported),("isMeta",toJson i.isMeta)]

private def nodeJson (n : Node) : Json :=
  Json.mkObj [("module",toJson n.moduleName.toString),("source",toJson n.source.toString),
    ("kind",toJson (if n.graph then "gid" else "text")),("imports",Json.arr (n.imports.map importJson))]

private def externalJson (n : External) : Json :=
  Json.mkObj [("module",toJson n.moduleName.toString),("artifact",toJson n.path.toString),
    ("sysroot",toJson n.sysroot),("imports",Json.arr (n.imports.map importJson))]

/-- External directory is a caller-trusted coherent compiled snapshot.
No dependency hashes in Lean's ModuleData allow reconstructing its
provenance. We inspect actual import closure, not the caller's assertions. -/
unsafe def run (rootPath extPath : String) (inputs : List String) : IO UInt32 := do
  check (!inputs.isEmpty) "Select at least one project source"
  let root ← IO.FS.realPath rootPath
  let external ← IO.FS.realPath extPath
  let builtin ← IO.FS.realPath ((← findSysroot) / "lib" / "lean")
  let nodes ← inputs.mapM (readNode root)
  let selected := nodes.map (·.moduleName)
  let sorted ← getOK (order nodes)
  searchPathRef.set [external,builtin]
  let visited ← IO.mkRef ({} : Std.HashMap Name External)
  for n in sorted do
    for i in n.imports do
      unless selected.contains i.module do
        visitExternal root external builtin selected visited n.moduleName i.module
  let cached := (← visited.get).toList.map Prod.snd
    |>.mergeSort (fun a b => a.moduleName.toString ≤ b.moduleName.toString)
  IO.println (Json.mkObj [("schema",toJson "ProgredMixedPlan/1"),
    ("compiler",toJson Lean.versionString),("githash",toJson Lean.githash),
    ("builtin",toJson builtin.toString),("modules",Json.arr (sorted.map nodeJson)),
    ("externals",Json.arr (cached.toArray.map externalJson))]).compress
  return 0

end Progred.LeanMixedPlan
