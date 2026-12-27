#!/usr/bin/env python3
"""Shell-control-flow regression with explicitly fake SDK tools.

The native Mac workflow separately exercises the real downloads, build,
linked editor, trusted source worker and warm no-op. This fast test covers
argument/env forwarding, failure propagation, and receipt invalidation
without installing anything on the test host.
"""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
FORMULAS = "cmake ninja meson pkgconf zstd harfbuzz icu4c@78".split()

# All simulated tools/outputs are confined to the temporary fixture.
DISPATCH = r'''#!/usr/bin/env python3
import json, os, sys
from pathlib import Path
name = Path(sys.argv[0]).name
args = sys.argv[1:]
if name == "fixture-tool":
    name, *args = args
with open(os.environ["FIXTURE_LOG"], "a") as log:
    log.write(json.dumps([name, args, os.getcwd()]) + "\n")
if name == "uname":
    print({"-s":"Darwin", "-m":"arm64"}[args[0]])
elif name == "xcode-select":
    print("/fixture/xcode")
elif name == "brew":
    packages = Path(os.environ["FIXTURE_PACKAGES"])
    if args == ["list", "--formula"]:
        print(packages.read_text(), end="")
    elif args[0] in ("install", "update", "upgrade"):
        raise AssertionError("the build must never install/update system packages")
    elif args[0] == "--prefix":
        print(Path(os.environ["FIXTURE_TEXT"]) / args[1])
    elif args[:2] == ["list", "--versions"]:
        print("fixture")
    else:
        sys.exit(2)
elif name == "deps":
    sys.exit(int(os.environ.get("FIXTURE_SETUP_FAIL", "0")))
elif name == "lake":
    assert os.environ["FIXTURE_ENV"] == "sourced"
    sys.exit(int(os.environ.get("FIXTURE_BUILD_FAIL", "0")))
elif name == "progred":
    assert os.environ["FIXTURE_ENV"] == "sourced"
elif name == "lean":
    print("Lean (version 4.34.0, fixture)")
elif name == "lipo":
    assert args[-2:] == ["-verify_arch", "arm64"]
elif name == "stat":
    assert args[:3] == ["-L", "-f", "%N|%z|%m|%c|%i"]
    for file in args[3:]:
        try:
            st = Path(file).stat()
        except FileNotFoundError:
            sys.exit(1)
        print(f"{file}|{st.st_size}|{st.st_mtime_ns}|{st.st_ctime_ns}|{st.st_ino}")
elif name == "curl":
    # The receipt miss must reach the true install path, but never use the
    # network here. Deliberate failure also tests removal of an old receipt.
    sys.exit(74)
else:
    raise AssertionError(f"unexpected tool {name}: {args}")
'''


def run(args, cwd, env, code=0, error=None):
    p = subprocess.run(args, cwd=cwd, env=env, text=True, capture_output=True)
    assert p.returncode == code, (args, p.returncode, p.stdout, p.stderr)
    if error:
        assert error in p.stderr, (p.stdout, p.stderr)
    return p.stdout


def log(env):
    return [json.loads(line) for line in Path(env["FIXTURE_LOG"]).read_text().splitlines()]


def clear(env):
    Path(env["FIXTURE_LOG"]).write_text("")


def create_file(path, text="fixture\n"):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)


def main():
    with tempfile.TemporaryDirectory(prefix="progred-launch-test-") as temp:
        work = Path(temp).resolve()
        bin_dir = work / "bin"
        bin_dir.mkdir()
        dispatcher = bin_dir / "fixture-tool"
        dispatcher.write_text(DISPATCH)
        dispatcher.chmod(0o755)
        for tool in ("uname", "xcode-select", "brew", "stat", "curl",
                     "cmake", "ninja", "meson", "pkg-config", "zstd", "unzip", "lake", "lipo", "otool"):
            (bin_dir / tool).symlink_to(dispatcher)
        packages = work / "packages"
        packages.write_text("\n".join(FORMULAS[:-2]) + "\n")
        text_root = work / "brew"
        env = dict(os.environ, PATH=str(bin_dir) + os.pathsep + os.environ["PATH"],
                   FIXTURE_LOG=str(work / "log"), FIXTURE_PACKAGES=str(packages),
                   FIXTURE_TEXT=str(text_root))
        # Inherited CI's real prefix must not participate in the fixture.
        env.pop("PROGRED_MACOS_DEPS", None)
        clear(env)

        repo = work / "launcher checkout"
        repo.mkdir()
        shutil.copy2(ROOT / "run", repo / "run")
        shutil.copy2(ROOT / "Makefile", repo / "Makefile")
        scripts = repo / "scripts"
        scripts.mkdir()
        create_file(scripts / "native-macos-deps.sh",
                    f'#!/usr/bin/env bash\nexec "{dispatcher}" deps "$@"\n')
        create_file(scripts / "native-macos-env.sh", "export FIXTURE_ENV=sourced\n")
        editor = repo / ".lake/build/bin/progred"
        editor.parent.mkdir(parents=True)
        editor.symlink_to(dispatcher)
        caller = work / "other directory"
        caller.mkdir()

        run([str(repo / "run"), "--help"], caller, env)
        assert not log(env)
        run(["make"], repo, env, 2, "brew install harfbuzz icu4c@78")
        assert not [c for c in log(env) if c[0] in ("deps", "lake", "progred") or
                    c[1][:1] in (["install"], ["update"], ["upgrade"])]
        # Simulate the developer supplying prerequisites independently.
        packages.write_text("\n".join(FORMULAS) + "\n")
        clear(env)
        run([str(repo / "run"), "path with spaces.gid"], caller, env)
        calls = log(env)
        assert not [c for c in calls if c[1][:1] in (["install"], ["update"], ["upgrade"])]
        assert [c[1] for c in calls if c[0] == "deps"] == [["--ensure"]]
        assert [c[1:] for c in calls if c[0] == "lake"] == [
            [["build", "progred"], str(repo)]]
        assert [c[1:] for c in calls if c[0] == "progred"] == [
            [["path with spaces.gid"], str(caller)]]

        clear(env)
        run(["make"], repo, env)
        assert [c[1] for c in log(env) if c[0] == "lake"] == [["build", "progred"]]
        assert not [c for c in log(env) if c[0] == "progred" or c[1][:1] == ["install"]]
        clear(env)
        # Ordinary native launch forwards no hidden mode, projection,
        # workspace or source arguments.
        run(["make", "run"], repo, env)
        assert [c[1] for c in log(env) if c[0] == "lake"] == [["build", "progred"]]
        assert [c[1] for c in log(env) if c[0] == "progred"] == [[]]
        clear(env)
        run(["make", "run", "ARGS='path with spaces.gid'"], repo, env)
        assert [c[1] for c in log(env) if c[0] == "lake"] == [["build", "progred"]]
        assert [c[1] for c in log(env) if c[0] == "progred"] == [["path with spaces.gid"]]
        clear(env)
        run(["make", "deps"], repo, env)
        assert [c[1] for c in log(env) if c[0] == "deps"] == [["--ensure"]]
        assert not [c for c in log(env) if c[0] in ("lake", "progred")]
        clear(env)
        run(["make", "check-deps"], repo, env)
        assert [c[1] for c in log(env) if c[0] == "deps"] == [["--check"]]
        assert not [c for c in log(env) if c[0] in ("lake", "progred")]
        clear(env)
        run([str(repo / "run")], repo, dict(env, FIXTURE_SETUP_FAIL="31"), 31)
        assert not [c for c in log(env) if c[0] in ("lake", "progred")]
        clear(env)
        run([str(repo / "run")], repo, dict(env, FIXTURE_BUILD_FAIL="32"), 32)
        assert not [c for c in log(env) if c[0] == "progred"]
        clear(env)
        run([str(repo / "run")], repo, dict(env, PROGRED_MACOS_DEPS="relative"), 1)
        assert not [c for c in log(env) if c[0] in ("deps", "lake", "progred")]

        # Run the real installer's --ensure path against a controlled
        # receipt. A hit must skip downloads, CMake, unzip, and Meson; a miss
        # must refuse to treat the old receipt as success.
        cache_repo = work / "cache checkout"
        (cache_repo / "scripts").mkdir(parents=True)
        for name in ("native-macos-deps.sh", "native-macos-env.sh"):
            shutil.copy2(ROOT / "scripts" / name, cache_repo / "scripts" / name)
        shutil.copy2(ROOT / "lean-toolchain", cache_repo / "lean-toolchain")
        base = work / "shared prefix"
        prefix = base / "prefix"
        env["PROGRED_MACOS_DEPS"] = str(base)
        hb = text_root / "harfbuzz"
        icu = text_root / "icu4c@78"
        lean_files = [base / "lean" / x for x in (
            "bin/lean", "bin/lake", "include/lean/lean.h", "lib/lean/Init.olean",
            "lib/lean/Lean.olean")]
        prefix_files = [prefix / x for x in (
            "include/SDL3/SDL.h", "include/SDL3/SDL_metal.h", "include/webgpu/webgpu.h",
            "include/thorvg-1/thorvg_capi.h", "lib/libSDL3.0.dylib",
            "lib/libwgpu_native.dylib", "lib/libthorvg-1.1.dylib",
            "lib/pkgconfig/wgpu_native.pc")]
        text_files = [hb / "include/harfbuzz/hb.h", hb / "lib/libharfbuzz.0.dylib",
                      icu / "include/unicode/ubrk.h", icu / "include/unicode/utext.h",
                      icu / "lib/libicuuc.78.dylib"]
        for path in lean_files[:2]:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.symlink_to(dispatcher)
        for path in lean_files[2:] + prefix_files + text_files:
            create_file(path)
        installer = cache_repo / "scripts/native-macos-deps.sh"
        source = cache_repo / "scripts/native-macos-env.sh"
        stamp = base / ".ready-v1"

        def write_receipt():
            rows = [f"prefix={prefix}"]
            for path in (installer, cache_repo / "lean-toolchain"):
                rows.append(hashlib.sha256(path.read_bytes()).hexdigest() + "  -")
            for path in lean_files + prefix_files:
                st = path.stat()
                rows.append(f"{path}|{st.st_size}|{st.st_mtime_ns}|{st.st_ctime_ns}|{st.st_ino}")
            create_file(stamp, "\n".join(rows) + "\n")

        write_receipt()
        not_created = work / "absent prefix"
        clear(env)
        run(["bash", str(installer), "--check"], caller,
            dict(env, PROGRED_MACOS_DEPS=str(not_created)), 1, "Run make deps")
        assert not not_created.exists()
        assert not [c for c in log(env) if c[0] == "curl"]
        clear(env)
        assert "Native dependencies ready:" in run(["bash", str(installer), "--check"], caller, env)
        assert not [c for c in log(env) if c[0] in ("curl", "cmake", "meson", "unzip")]
        # A checkout path change must not invalidate an unchanged recipe
        # sharing the same canonical external install directory.
        other_repo = work / "second checkout"
        shutil.copytree(cache_repo, other_repo)
        clear(env)
        assert "Native dependencies ready:" in run(
            ["bash", str(other_repo / "scripts/native-macos-deps.sh"), "--ensure"], caller, env)
        assert not [c for c in log(env) if c[0] in ("curl", "cmake", "meson", "unzip")]

        def trace():
            return run(["bash", "-c",
                        'source "$1" && printf "%s\\n" "$PROGRED_MACOS_NATIVE_TRACE"',
                        "fixture", str(source)], caller, env).strip()

        old_trace = trace()
        assert len(old_trace) == 64 and old_trace == trace()
        text_files[0].write_text("new Homebrew header\n")
        assert trace() != old_trace
        clear(env)
        assert "Native dependencies ready:" in run(
            ["bash", str(installer), "--ensure"], caller, env)
        assert not [c for c in log(env) if c[0] in ("curl", "cmake", "meson", "unzip")]
        old_trace = trace()
        prefix_files[0].write_text("changed header\n")
        assert trace() != old_trace
        clear(env)
        old_receipt = stamp.read_bytes()
        run(["bash", str(installer), "--check"], caller, env, 1, "Run make deps")
        assert old_receipt == stamp.read_bytes()
        assert not [c for c in log(env) if c[0] in ("curl", "cmake", "meson", "unzip")]
        clear(env)
        run(["bash", str(installer), "--ensure"], caller, env, 74)
        assert not stamp.exists()
        assert not (base / ".install-lock").exists()
        assert [c for c in log(env) if c[0] == "curl"]

        write_receipt()
        prefix_files[1].unlink()
        clear(env)
        run(["bash", str(installer), "--ensure"], caller, env, 74)
        assert not stamp.exists()
        assert not (base / ".install-lock").exists()
        assert [c for c in log(env) if c[0] == "curl"]
        create_file(prefix_files[1])
        write_receipt()
        # Same install, different recipe -> must not reuse the old receipt.
        with installer.open("a") as f:
            f.write("\n# changed recipe in the fixture\n")
        clear(env)
        run(["bash", str(installer), "--ensure"], caller, env, 74)
        assert not stamp.exists()
        assert [c for c in log(env) if c[0] == "curl"]

    print("Native Make/launcher shell fixture PASS: manual system prerequisites, forwarding, failure status, build/setup/check, read-only stale check, shared prefix hit, changed/missing header and recipe invalidation (no real SDK installation).")


if __name__ == "__main__":
    main()
