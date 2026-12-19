#!/usr/bin/env bash
# Run from the repository root. Limit the test child alone. The small
# payload used to report a successful save after losing buffered bytes.
set -eu
lake build progred_integrity
bin=.lake/build/bin/progred_integrity
"$bin"
python3 - "$bin" <<'PY'
from pathlib import Path
import resource, signal, subprocess, sys, tempfile
with tempfile.TemporaryDirectory() as folder:
    parent = Path(folder)
    target, link, dangling = (parent / name for name in ["work.gid", "link", "dangling"])
    target.write_text("original")
    target.chmod(0o640)
    link.symlink_to(target.name)
    dangling.symlink_to("missing")
    subprocess.run([sys.argv[1], "paths", link, dangling, parent], check=True)
    assert link.is_symlink() and target.read_text() == "{}"
    assert target.stat().st_mode & 0o777 == 0o640
    assert dangling.is_symlink() and not dangling.exists()
    assert set(parent.iterdir()) == {target, link, dangling}

def limit():
    signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
    resource.setrlimit(resource.RLIMIT_FSIZE, (320, 320))
subprocess.run([sys.argv[1], "limited"], preexec_fn=limit, capture_output=True, check=True)
PY

# Fail the file sync, the rename, and the directory sync independently.
# Only the last failure happens after publication.
dir=$(mktemp -d)
trap 'rm -f "$dir/fault.so"; rmdir "$dir"' EXIT
cc -shared -fPIC -o "$dir/fault.so" -x c - -ldl <<'C'
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
int rename(const char *src, const char *dest) {
    if (!strcmp(getenv("FAIL_AT"), "rename") && strstr(src, "/.progred-")) {
        errno = EIO;
        return -1;
    }
    return ((__typeof__(&rename))dlsym(RTLD_NEXT, "rename"))(src, dest);
}
int fsync(int fd) {
    struct stat s;
    if (fstat(fd, &s)) return -1;
    if (!strcmp(getenv("FAIL_AT"), S_ISDIR(s.st_mode) ? "directory" : "file")) {
        errno = EIO;
        return -1;
    }
    return ((__typeof__(&fsync))dlsym(RTLD_NEXT, "fsync"))(fd);
}
C
for stage in file rename directory; do
  FAIL_AT=$stage LD_PRELOAD="$dir/fault.so" "$bin" "$stage"
done
