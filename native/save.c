// The single commit point is rename for Save or an exclusive link for Export.
// Before it, only our private sibling
// has been changed. A directory sync failure afterwards needs a different
// message: the new file is already visible.
#define _GNU_SOURCE
#include <lean/lean.h>
#include <errno.h>
#include <fcntl.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

static int publish_file(const char *path, const char *data, size_t length, int *published, int exclusive) {
  int directory = -1, file = -1, created = 0, error = 0;
  char *target = NULL, *parent = NULL, *temporary = NULL;
  struct stat old;
  int exists = lstat(path, &old) == 0;
  if (!exists && errno != ENOENT) return errno;
  if (exclusive && exists) return EEXIST; // Includes dangling symlinks.
  if (exists && S_ISLNK(old.st_mode)) {
    target = realpath(path, NULL);
    if (!target) return errno; // Do not replace a dangling link.
    path = target;
    if (stat(path, &old)) goto failed;
  }
  if (exists) {
    if (!S_ISREG(old.st_mode)) { errno = EINVAL; goto failed; }
    if (access(path, W_OK)) goto failed;
  }
  parent = strdup(path);
  if (!parent) goto failed;
  char *slash = strrchr(parent, '/');
  if (slash) slash[1] = 0;
  else parent[0] = 0;
  directory = open(*parent ? parent : ".", O_DIRECTORY | O_RDONLY | O_CLOEXEC);
  if (directory < 0) goto failed;
  if (asprintf(&temporary, "%s.progred-XXXXXX", parent) < 0) {
    temporary = NULL;
    goto failed;
  }
  file = mkostemp(temporary, O_CLOEXEC);
  if (file < 0) goto failed;
  created = 1;
  while (length) {
    ssize_t n = write(file, data, length);
    if (n < 0 && errno == EINTR) continue;
    if (n < 0) goto failed;
    if (n == 0) { errno = EIO; goto failed; }
    data += n;
    length -= n;
  }
  if (exists && fchmod(file, old.st_mode & 0777)) goto failed;
  if (fsync(file)) goto failed;
  int closed = close(file);
  file = -1;
  if (closed) goto failed;
  if (exclusive) {
    // Hard-link the fully written private sibling into a NEW name. link
    // cannot clobber a destination created concurrently (including a
    // symlink or hardlink). Unlike O_EXCL + write, no partial export is
    // visible. It is the single publication point for exports.
    if (link(temporary, path)) goto failed;
    *published = 1;
    if (unlink(temporary)) goto failed;
    created = 0;
  } else {
    if (rename(temporary, path)) goto failed;
    *published = 1;
    created = 0;
  }
  if (fsync(directory)) goto failed;
  goto done;
failed:
  error = errno;
done:
  if (file >= 0) close(file);
  if (created) unlink(temporary);
  if (directory >= 0) close(directory);
  free(temporary);
  free(parent);
  free(target);
  return error;
}

lean_obj_res progred_replace_file(b_lean_obj_arg path, b_lean_obj_arg text) {
  int published = 0;
  const char *name = lean_string_cstr(path);
  int error = !*name || strlen(name) != (lean_string_size(path) - 1) ? EINVAL :
    publish_file(name, lean_string_cstr(text), (lean_string_size(text) - 1), &published, 0);
  if (!error) return lean_io_result_mk_ok(lean_box(0));
  char message[512];
  snprintf(message, sizeof message, "%s%s",
    published ? "File replaced, directory sync failed: " : "Could not save: ", strerror(error));
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(message)));
}

lean_obj_res progred_create_file(b_lean_obj_arg path, b_lean_obj_arg text) {
  int published = 0;
  const char *name = lean_string_cstr(path);
  int error = !*name || strlen(name) != (lean_string_size(path) - 1) ? EINVAL :
    publish_file(name, lean_string_cstr(text), (lean_string_size(text) - 1), &published, 1);
  if (!error) return lean_io_result_mk_ok(lean_box(0));
  char message[512];
  snprintf(message, sizeof message, "%s%s",
    published ? "Export created, cleanup or directory sync failed: " :
    (error == EEXIST ? "Export destination already exists; choose a new file: " : "Could not export: "),
    strerror(error));
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(message)));
}
