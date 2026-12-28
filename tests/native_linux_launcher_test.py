#!/usr/bin/env python3
"""Linux launcher shell and read-only probe regression, with explicit fake SDKs.

The small shared objects here test real ELF dlopen/entry checks but are
not SDL/WebGPU/ThorVG and cannot draw. Actual graphical acceptance is
separate (Spike/window.sh).
"""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
TOOLS = """#!/usr/bin/env python3
import json, os, sys
from pathlib import Path
name = Path(sys.argv[0]).name
args = sys.argv[1:]
with open(os.environ['LOG'], 'a') as log:
    log.write(json.dumps([name,args,os.getcwd(),os.environ.get('PROGRED_LINUX_NATIVE_TRACE')])+'\\n')
if name == 'cc':
    text = sys.stdin.read() if args[-1:] == ['-'] else ''
    if os.environ.get('BAD_HEADER') and os.environ['BAD_HEADER'] in text:
        sys.exit(1)
    if '-M' in args:
        print('sdk: '+os.environ['HEADER'].replace(' ', '\\\\ '))
    elif '-dM' in args:
        print('#define U_ICU_VERSION_MAJOR_NUM 99')
    elif '-fsyntax-only' not in args:
        sys.exit(2)
    elif os.environ.get('BAD_API'):
        print('fixture incompatible API', file=sys.stderr); sys.exit(1)
elif name == 'lean':
    if args == ['--version']: print('Lean (version '+os.environ.get('VERSION','4.34.0')+', fixture)')
    elif args == ['--print-prefix']: print(Path(sys.argv[0]).parent.parent)
    else: sys.exit(1)
elif name == 'lake' and args == ['--version']:
    print('Lake version 5.0.0 (Lean version '+os.environ.get('VERSION','4.34.0')+')')
elif name == 'lake':
    assert args == ['build','progred']
    assert os.environ['PROGRED_LINUX_NATIVE_TRACE']
elif name == 'progred':
    assert os.environ['PROGRED_LINUX_NATIVE_TRACE']
else:
    # An elan proxy or system installer must not participate.
    raise AssertionError('unexpected tool invocation: '+name)
"""

def run(args, cwd, env, expected=0, diagnostic=None):
    result = subprocess.run(args, cwd=cwd, env=env, text=True, capture_output=True)
    assert result.returncode == expected, (args,result.returncode,result.stdout,result.stderr)
    if diagnostic:
        assert diagnostic in result.stderr, result.stderr
    return result.stdout


def main():
    with tempfile.TemporaryDirectory(prefix="progred-linux-launcher-") as tmp:
        work = Path(tmp)
        repo = work / "checkout with spaces"
        (repo / "scripts").mkdir(parents=True)
        (repo / "native").mkdir()
        for path in ("run","Makefile","lean-toolchain","scripts/native-linux-env.sh",
                     "scripts/native-linux-check.py"):
            shutil.copy2(ROOT / path, repo / path)
        for name in ("screen.c","text.c"):
            (repo / "native" / name).write_text("/* compiler fixture */")
        binpath = work / "bin"
        binpath.mkdir()
        dispatcher = binpath / "fixture-tool"
        dispatcher.write_text(TOOLS)
        dispatcher.chmod(0o755)
        for tool in ("cc","lean","lake","elan","curl","sudo","apt-get","apt","wget"):
            (binpath / tool).symlink_to(dispatcher)
        # The direct fake lean/lake must not alias elan: the fixture dispatcher
        # is shared source but distinct inodes emulate actual executables.
        for tool in ("lean","lake","elan"):
            (binpath / tool).unlink()
            shutil.copy2(dispatcher, binpath / tool)
        local = work / "sdk with spaces"
        (local / "include").mkdir(parents=True)
        (local / "lib").mkdir()
        header = local / "include" / "fixture.h"
        header.write_text("fixture header")
        real_cc = shutil.which("cc")
        assert real_cc
        # Separate shared objects are actually loaded by ctypes, even though
        # they are test stubs. Real missing SONAME/symbol checks are exercised.
        libraries = {
            "libSDL3.so.0": "SDL_Init SDL_CreateWindow SDL_ShowOpenFileDialog",
            "libwgpu_native.so": "wgpuCreateInstance wgpuInstanceCreateSurface wgpuSurfacePresent",
            "libthorvg-1.so.1": "tvg_engine_init tvg_wgcanvas_create",
            "libvulkan.so.1": "vkGetInstanceProcAddr",
            "libharfbuzz.so.0": "hb_font_draw_glyph hb_buffer_create",
            "libicuuc.so.99": "ubrk_open_99 utext_openUTF8_99",
        }
        for name,symbols in libraries.items():
            subprocess.run([real_cc,"-shared","-fPIC","-x","c","-","-o",str(local/"lib"/name)],
                           input="\n".join(f"void {symbol}(void) {{}}" for symbol in symbols.split()),
                           text=True,check=True)
        log = work / "log"
        log.touch()
        env = dict(os.environ, PATH=str(binpath)+os.pathsep+os.environ["PATH"],
                   PROGRED_LINUX_SDK=str(local),LOG=str(log),HEADER=str(header))
        # Do not inherit external paths or trace from the running developer.
        for key in ("LD_LIBRARY_PATH","C_INCLUDE_PATH","PROGRED_LINUX_NATIVE_TRACE"):
            env.pop(key,None)

        def calls():
            return [json.loads(line) for line in log.read_text().splitlines()]

        run(["make","check-deps"],repo,env)
        run(["make","deps"],repo,env)
        assert not (repo/".lake").exists()
        assert not any(row[0] in ("lake","progred","curl","sudo","apt-get","apt","wget") and row[1] != ["--version"] for row in calls())
        run(["make","check-deps"],repo,dict(env,BAD_HEADER="SDL3/SDL.h"),2,"header <SDL3/SDL.h>")
        run(["make","run"],repo,dict(env,BAD_API="1"),2,"fixture incompatible API")
        run(["make","check-deps"],repo,dict(env,VERSION="4.33.0"),2,"does not match")
        run(["make","check-deps"],repo,dict(env,PROGRED_LINUX_SDK="relative"),2,"existing absolute")
        # Remove the actual fake shared library (no system lib has this ICU
        # version in this controlled check), then put it back.
        lib = local/"lib"/"libicuuc.so.99"
        hidden = lib.with_suffix(".hidden")
        lib.rename(hidden)
        run(["make","check-deps"],repo,env,2,"libicuuc.so.99")
        hidden.rename(lib)

        # Fake output executable so we can test argument forwarding without
        # invoking the real Lean compiler or adding an actual graphical test.
        editor = repo/".lake/build/bin/progred"
        editor.parent.mkdir(parents=True)
        editor.symlink_to(dispatcher)
        log.write_text("")
        run(["make"],repo,env)
        assert [row[0] for row in calls() if row[0] in ("lake","progred") and row[1] != ["--version"]] == ["lake"]
        log.write_text("")
        run(["make","run"],repo,env)
        run(["make","run"],repo,env)
        primary = [row for row in calls() if row[0] in ("lake","progred") and row[1] != ["--version"]]
        assert [(r[0],r[1]) for r in primary] == [("lake",["build","progred"]),("progred",[])]*2
        assert len({r[3] for r in primary}) == 1 and primary[0][3]
        old_trace = primary[0][3]
        header.write_text("changed fixture header")
        run(["make","run"],repo,env)
        assert calls()[-1][3] != old_trace

        # An installed elan toolchain is resolved directly; an absent one
        # fails without invoking the download proxy even once.
        elan_home = work / "elan"
        for tool in ("lean","lake"):
            (binpath/tool).unlink()
            (binpath/tool).hardlink_to(binpath/"elan")
        log.write_text("")
        run(["make","check-deps"],repo,dict(env,ELAN_HOME=str(elan_home)),2,"Missing installed Lean")
        assert not any(r[0] in ("lean","lake","elan") for r in calls())
        installed = elan_home/"toolchains/leanprover--lean4---v4.34.0/bin"
        installed.mkdir(parents=True)
        for tool in ("lean","lake"):
            shutil.copy2(dispatcher,installed/tool)
        run(["make","check-deps"],repo,dict(env,ELAN_HOME=str(elan_home)))
        assert not any(r[0] == "elan" for r in calls())
        print("Linux launcher: missing/compatible SDK, no installer or check output, "
              "actual ELF loader stub rejection, no-argument launch, stable/changed trace, "
              "pinned installed elan selection verified (fixture, no GUI).")

if __name__ == "__main__":
    main()
