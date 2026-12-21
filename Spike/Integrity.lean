import Progred.Clipboard

/-! Run with Spike/integrity.sh. The clipboard test belongs on a private display. -/

open Progred Deui

private def check (passed : Bool) (failure : String) : IO Unit :=
  unless passed do throw (IO.userError failure)

private def testSave (failure published : Bool) (length : Nat) : IO Unit := IO.FS.withTempDir fun dir => do
  let file := dir / "work.gid"
  let other := dir / ".progred-ABCDEF"
  let before := GidText.write {root := some (Value.text "original")} []
  IO.FS.writeFile other "unrelated"
  IO.FS.writeFile file before
  let value := Value.text (String.ofList (List.replicate length 'x') ++ "\x00é")
  let id ← CellId.new
  let doc : Document := {
    root := some (Value.listOne default (.cell id)),
    cells := ({} : Std.ExtTreeMap CellId Value).insert id value}
  let m : Model := {doc, file := some file.toString, stepsFromSave := some 1, saveAsked := some file.toString}
  let (saved, _) ← Outside.syncPass .onDisk .none (← Outside.Clipboard.inMemory) m
  let bytes ← IO.FS.readFile file
  check (saved.dirty == failure && saved.prompt.isSome == failure) "Wrong save status"
  check (bytes == if failure && !published then before else Protocol.savePayload m) "Damaged file"
  check ((← IO.FS.readFile other) == "unrelated" && (← dir.readDir).size == 2) "Damaged or leaked sibling"
  check ((GidText.load [] bytes).isOk) "Cannot reopen"
  if !failure then
    let fresh := dir / "new.gid"
    check ((← Outside.Files.onDisk.write fresh.toString bytes).isOk &&
      (← IO.FS.readFile fresh) == bytes) "Save as a new file"

private def testClipboard : IO Unit := do
  let screen ← Screen.Window.open "Private clipboard check" 200 100
  try
    let nul := "before\x00after"
    let gid := GidText.write {root := some (.listOne default (Value.text nul))} []
    for clip in [Clip.plain nul, .gid gid, .plain gid, .plain "plain text"] do
      check (← systemClipboard.set clip) "System refused clipboard write"
      check ((← systemClipboard.get) == clip) "Clipboard changed contents or format"
      if let .gid text := clip then
        check ((← Screen.clipboardGet) == text) "Missing plain text fallback"
  finally screen.close

def main (args : List String) : IO Unit := do
  let events := Screen.readEvents #[5, 11, 1, 0, 0x65e5, 0x672c, 3, 4, 0x65e5, 0x672c]
  let [.preedit "日本" 1 0, .text "日本"] := events.toList
    | throw (IO.userError "The screen lost a composition update or commit")
  if let ["paths", link, dangling, directory] := args then
    check (← Outside.Files.onDisk.write link "{}").isOk "Save through symlink"
    for path in [dangling, directory, link ++ "\x00other"] do
      check (!(← Outside.Files.onDisk.write path "changed").isOk) "Refuse invalid destination"
  else if args == ["private-display"] then
    testClipboard
  else
    for size in [500, 12000] do testSave (!args.isEmpty) (args == ["directory"]) size
  IO.println "Integrity checks passed"
