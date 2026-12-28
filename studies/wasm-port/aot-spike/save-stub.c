/* Wasm host uses in-memory Files; fail closed if native onDisk is accidentally invoked. */
#include <lean/lean.h>
LEAN_EXPORT lean_obj_res progred_replace_file(b_lean_obj_arg path,b_lean_obj_arg text) {
  (void)path;(void)text;
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("native file replacement unavailable in Wasm host")));
}

LEAN_EXPORT lean_obj_res progred_create_file(b_lean_obj_arg path,b_lean_obj_arg text) {
  (void)path;(void)text;
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("native file creation unavailable in Wasm host")));
}

/* Host owns returned IO results. Release after checking tag/printing errors. */
LEAN_EXPORT void progred_release_result(lean_obj_arg result) {
  lean_dec(result);
}
