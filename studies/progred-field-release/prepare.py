#!/usr/bin/env python3
"""Apply opt-in renderer and static release overlays only to disposable d58fe55 checkout."""
import pathlib,shutil,subprocess,sys
here=pathlib.Path(__file__).resolve().parent
mode=sys.argv[1];root=pathlib.Path(sys.argv[2]).resolve()
host=root.parent.parent
SOURCE="d58fe55ad5e3dadf6b14091e4aba4b6409afeecf"
STUDY="96da084d69b4d822ac5fc940bee0a2edbee5f55e"
def git(*args):return subprocess.check_output(["git","-C",str(host),*args])
assert root==host/"studies/wasm-port" and git("rev-parse","HEAD").decode().strip()==SOURCE
study=host/"studies/fidget-editor"
def replace(path,before,after):
    text=path.read_text()
    assert text.count(before)==1,(path,before)
    path.write_text(text.replace(before,after,1))
if mode=="lean":
    # Pinned tested source, not the changing branch HEAD. git archive confines all files.
    data=git("archive",STUDY,"studies/fidget-editor")
    subprocess.run(["tar","-xf","-","-C",str(host)],input=data,check=True)
    replace(study/"apply.py",'host in ("434ed95392d424e78f3434c80c2785277b564865","4d62c0a9edb17eb30c3af712b672e0b625ef86ef")','host in ("'+SOURCE+'",)')
    replace(study/"verify-assets.py",'host in ("434ed95392d424e78f3434c80c2785277b564865","4d62c0a9edb17eb30c3af712b672e0b625ef86ef")','host in ("'+SOURCE+'",)')
    subprocess.run([sys.executable,str(study/"apply.py"),"lean",str(root)],check=True)
    replace(root/"project/Progred/NativeField.lean",'"Fidget · browser Wasm"','"Fidget · browser Wasm (F32 preview)"')
    assert (root/"project/examples/woven-orb.gid").exists()
elif mode=="host":
    # Preserve exact direct-byte contract guard, but distinguish its heredoc from
    # the earlier export-generation anchor used by the pinned analytic ABI overlay.
    link=root/"recovery/link-aot-app.sh"
    replace(link,"python3 - <<\'PY\'\nfrom pathlib import Path\nimport re\n",
                 "python3 - <<\'WASM_BINARY_CONTRACT\'\nfrom pathlib import Path\nimport re\n")
    replace(link,"print(\'Verified Emscripten incoming wasmBinary hook\')\nPY\n",
                 "print(\'Verified Emscripten incoming wasmBinary hook\')\nWASM_BINARY_CONTRACT\n")
    subprocess.run([sys.executable,str(study/"apply.py"),"host",str(root)],check=True)
    # Only use verified ABI/link changes. Keep original responsive front end
    # for static packaging; never ship raw CI overrides or dynamic loader.
    for name in ("browser-spike/editor.mjs","browser-spike/run.py"):
        (root/name).write_bytes(git("show",SOURCE+":studies/wasm-port/"+name))
    for file in (here/"static-pack").iterdir():
        assert file.is_file() and not file.is_symlink()
        shutil.copyfile(file,root/"static-pack"/file.name)
elif mode=="assets":
    subprocess.run([sys.executable,str(study/"apply.py"),"assets",str(root),sys.argv[3]],check=True)
    for name in ("probe.mjs","exact-probe.mjs"):
        shutil.copyfile(study/name,root/"browser-spike/fidget-assets"/name)
else:raise ValueError(mode)
