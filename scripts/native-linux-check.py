#!/usr/bin/env python3
"""Read-only native SDK check; stdout is the stable Lake trace only."""
import ctypes
import hashlib
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys

root = Path(sys.argv[1])
headers = (
    "SDL3/SDL.h", "webgpu/webgpu.h", "thorvg-1/thorvg_capi.h",
    "harfbuzz/hb.h", "unicode/ubrk.h", "unicode/utext.h",
)
missing = []
dependencies = set()
for header in headers:
    result = subprocess.run(["cc", "-M", "-MT", "sdk", "-x", "c", "-"],
                            input=f"#include <{header}>\n", text=True, capture_output=True)
    if result.returncode:
        missing.append(f"header <{header}>")
    else:
        paths = shlex.split(result.stdout.replace("\\\n", " ").split(":", 1)[1])
        dependencies.update(Path(p).resolve() for p in paths if p != "-")
# Check both exact dynamic names and representative symbols used by screen.c.
# Loading a library does not open an SDL window or create a GPU device.
def load(name, symbols):
    try:
        library = ctypes.CDLL(name, mode=ctypes.RTLD_GLOBAL)
        for symbol in symbols:
            getattr(library, symbol)
    except (OSError, AttributeError) as exc:
        missing.append(f"{name}: {exc}")

load("libvulkan.so.1", ["vkGetInstanceProcAddr"])
load("libSDL3.so.0", ["SDL_Init", "SDL_CreateWindow", "SDL_ShowOpenFileDialog"])
load("libwgpu_native.so", ["wgpuCreateInstance", "wgpuInstanceCreateSurface", "wgpuSurfacePresent"])
load("libthorvg-1.so.1", ["tvg_engine_init", "tvg_wgcanvas_create"])
load("libharfbuzz.so.0", ["hb_font_draw_glyph", "hb_buffer_create"])
# Match native/text.c's ICU soname/symbol naming with the selected headers.
version = subprocess.run(["cc", "-dM", "-E", "-x", "c", "-"],
                         input="#include <unicode/uversion.h>\n", text=True, capture_output=True)
major = re.search(r"^#define U_ICU_VERSION_MAJOR_NUM (\d+)$", version.stdout, re.M)
if major:
    number = major.group(1)
    load(f"libicuuc.so.{number}", [f"ubrk_open_{number}", f"utext_openUTF8_{number}"])
else:
    missing.append("ICU header version (unicode/uversion.h)")
if not missing:
    # Check the actual editor's C API use, not merely header presence.
    # -fsyntax-only writes no compiler output, and does not link or draw.
    lean_prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
    for source in ("screen.c", "text.c"):
        args = ["cc", "-fsyntax-only", "-Werror=implicit-function-declaration",
                "-Werror=incompatible-pointer-types", "-I", str(Path(lean_prefix) / "include")]
        if source == "text.c":
            args += [f'-DDEUI_FONT_{name}="unused"' for name in ("SANS", "MONO", "STRONG")]
        result = subprocess.run(args + [str(root / "native" / source)],
                                text=True, capture_output=True)
        if result.returncode:
            missing.append(f"{source}: installed headers do not compile the native API ("
                           + result.stderr.strip()[:1500] + ")")
if missing:
    print("Missing or incompatible Linux native SDK prerequisites:", file=sys.stderr)
    for issue in missing:
        print(f"  - {issue}", file=sys.stderr)
    print("Install matching headers and runtime libraries yourself. See docs/native-linux.md "
          "(SDL 3.4.20, wgpu-native 29.0.1.1, ThorVG 1.1.4 with WebGPU/C API, "
          "HarfBuzz and ICU). Optional PROGRED_LINUX_SDK selects a local prefix.",
          file=sys.stderr)
    sys.exit(1)
# Header metadata and include configuration are sufficient to invalidate
# cached C objects if an SDK path or header changes. A changed header can
# affect the compiled ABI even if the .c source is unchanged.
trace = hashlib.sha256()
for value in (os.environ.get("C_INCLUDE_PATH", ""), os.environ.get("LD_LIBRARY_PATH", ""),
              str(root), (root / "lean-toolchain").read_text()):
    trace.update(value.encode() + b"\0")
for path in sorted(dependencies):
    stat = path.stat()
    trace.update(f"{path}|{stat.st_size}|{stat.st_mtime_ns}|{stat.st_ctime_ns}|{stat.st_ino}\n".encode())
print(trace.hexdigest())
