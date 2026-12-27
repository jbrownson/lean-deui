import Progred.LeanAuthoritative
import Lean.Data.Json

/-! Isolated package-plan pilot. Decode the actual GID module header; never
parse source text for a selected graph. Upstream cached .olean imports
are checked recursively so a hidden path to a selected graph is refused
rather than silently using a stale dependent artifact. A future general
mixed build can schedule those text modules explicitly. -/

open Lean Progred
open Progred.LeanSyntax Progred.LeanCompile Progred.LeanAuthoritative
open Lean.Elab

structure PackageNode where
  moduleName : Name
  source : System.FilePath
  imports : Array Import
  deriving Inhabited

def portableName : Name → Bool
  | .anonymous => true
  | .str p s =>
    portableName p && !s.isEmpty && s.toList.all (fun c => c.isAlpha || c.isDigit || c == '_')
  | .num .. => false

def checkedHeaderImports (stx : Syntax) : Except String (Array Import) := do
  let h : HeaderSyntax := ⟨stx⟩
  -- Validate every wrapper before invoking Lean's ordinary HeaderSyntax.imports.
  match h with
  | `(Parser.Module.header| $[module%$_]? $[prelude%$_]? $importsStx*) =>
    for imp in importsStx do
      match imp with
      | `(Parser.Module.import| $[public%$_]? $[meta%$_]? import $[all%$_]? $n) =>
        unless n.raw.isIdent do throw "Non-identifier import module in stored header"
      | _ => throw "Malformed import in stored GID header"
    return h.imports
  | _ => throw "Malformed stored GID module header"

def readNode (input : String) : IO PackageNode := do
  unless input.endsWith ".lean.gid" do throw (IO.userError "Plan only accepts authoritative .lean.gid files")
  let path := System.FilePath.mk input
  unless !(← (path.withExtension "").pathExists) do
    throw (IO.userError s!"Ambiguous source authority for {input}")
  let doc ← loadGid path
  let m ← getOK (decodeEditor doc)
  let n := m.moduleName
  check (!n.isAnonymous && portableName n) "Pilot requires a portable nonempty logical module name"
  let expected := modToFilePath "." n "lean.gid"
  check ((← IO.FS.realPath path) == (← IO.FS.realPath expected))
    s!"GID path does not agree with stored logical module {n}"
  return ⟨n,expected,← getOK (checkedHeaderImports m.header)⟩

def topological (nodes : List PackageNode) : Except String (Array PackageNode) := do
  let names := nodes.map (·.moduleName)
  unless names.eraseDups == names do throw "Duplicate input module identity"
  let mut remaining := nodes.mergeSort (fun a b => a.moduleName.toString ≤ b.moduleName.toString)
  let mut done : Array PackageNode := #[]
  for _ in [:nodes.length] do
    let some next := remaining.find? (fun n => n.imports.all fun i =>
      !names.contains i.module || done.any (fun d => d.moduleName == i.module))
      | throw "Cycle among selected authoritative module headers"
    done := done.push next
    remaining := remaining.filter (fun n => n.moduleName != next.moduleName)
  return done

/-- Check actual cached artifact import headers without importing any of
their declarations or parsing their source. Compacted regions deliberately
remain mapped until this short-lived planner process exits. -/
partial def visitCached (selected : List Name) (seen : IO.Ref (Std.HashSet Name))
    (parent m : Name) : IO Unit := do
  if selected.contains m then
    throw (IO.userError s!"Cached upstream {parent} depends on selected graph {m}; schedule this text dependency explicitly")
  if (← seen.get).contains m then return
  seen.modify (·.insert m)
  let path ← findOLean m
  check (← path.pathExists) s!"Missing cached upstream module artifact {m}: {path}"
  let (data,_) ← readModuleData path
  for imp in data.imports do
    visitCached selected seen m imp.module

def importJson (selected : List Name) (i : Import) : Json :=
  Json.mkObj [("module",toJson i.module.toString),("selected",toJson (selected.contains i.module)),
    ("importAll",toJson i.importAll),("isExported",toJson i.isExported),("isMeta",toJson i.isMeta)]

def nodeJson (selected : List Name) (n : PackageNode) : Json :=
  Json.mkObj [("module",toJson n.moduleName.toString),("source",toJson n.source.toString),
    ("artifact",toJson (modToFilePath ".lake/build/lib/lean" n.moduleName "olean").toString),
    ("imports",Json.arr (n.imports.map (importJson selected)))]

def selfCheck : IO Unit := do
  let a : PackageNode := ⟨`A,"A.lean.gid",#[]⟩
  let b : PackageNode := ⟨`B,"B.lean.gid",#[{ module := `A }]⟩
  let c : PackageNode := ⟨`C,"C.lean.gid",#[{ module := `B }]⟩
  let ordered ← getOK (topological [c,b,a])
  check (ordered.map (·.moduleName) == #[`A,`B,`C]) "Topological order differs"
  check ((topological [a,a]).toOption.isNone) "Duplicate module identity accepted"
  check ((topological [{a with imports := #[{ module := `B }]},b]).toOption.isNone) "Cycle accepted"

unsafe def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "Usage: lean --run Plan.lean INPUT.lean.gid ...")
  selfCheck
  let nodes ← args.mapM readNode
  let names := nodes.map (·.moduleName)
  let ordered ← getOK (topological nodes)
  -- The planner itself runs against an immutable reference build. Artifact
  -- validation is deliberately restricted to this target root and the
  -- exact compiler's sysroot, not that reference LEAN_PATH.
  searchPathRef.set (".lake/build/lib/lean" :: (← getBuiltinSearchPath (← findSysroot)))
  let visited ← IO.mkRef ({} : Std.HashSet Name)
  for node in ordered do
    for imp in node.imports do
      unless names.contains imp.module do
        visitCached names visited node.moduleName imp.module
  let external := ((← visited.get).toList.map (·.toString)).mergeSort (· ≤ ·)
  IO.println (Json.mkObj [
    ("schema",toJson "ProgredGidPlan/1"),
    ("compiler",toJson Lean.versionString),
    ("modules",Json.arr (ordered.map (nodeJson names))),
    ("cachedExternalModules",toJson external)
  ]).compress
