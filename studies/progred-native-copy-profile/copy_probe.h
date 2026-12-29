#ifndef PROGRED_COPY_PROBE_H
#define PROGRED_COPY_PROBE_H
/* Disposable generated-C builds only. Include the official header first.
   Object-like aliases leave subsequently emitted extern prototypes valid.
   Wrapper declarations intentionally preserve the actual Lean C ABI. */
#include <lean/lean.h>
LEAN_EXPORT lean_obj_res pp_array_set(lean_obj_arg a, b_lean_obj_arg i, lean_obj_arg v);
LEAN_EXPORT lean_obj_res pp_array_uset(lean_obj_arg a, size_t i, lean_obj_arg v);
LEAN_EXPORT lean_obj_res pp_array_fset(lean_obj_arg a, b_lean_obj_arg i, lean_obj_arg v);
LEAN_EXPORT lean_obj_res pp_array_push(lean_obj_arg a, lean_obj_arg v);
LEAN_EXPORT lean_obj_res pp_byte_array_set(lean_obj_arg a, b_lean_obj_arg i, uint8_t v);
LEAN_EXPORT lean_obj_res pp_byte_array_uset(lean_obj_arg a, size_t i, uint8_t v);
LEAN_EXPORT lean_obj_res pp_byte_array_fset(lean_obj_arg a, b_lean_obj_arg i, uint8_t v);
LEAN_EXPORT lean_obj_res pp_byte_array_push(lean_obj_arg a, uint8_t v);
LEAN_EXPORT lean_obj_res pp_float_array_set(lean_obj_arg a, b_lean_obj_arg i, double v);
LEAN_EXPORT lean_obj_res pp_float_array_uset(lean_obj_arg a, size_t i, double v);
LEAN_EXPORT lean_obj_res pp_float_array_fset(lean_obj_arg a, b_lean_obj_arg i, double v);
LEAN_EXPORT lean_obj_res pp_float_array_push(lean_obj_arg a, double v);

#define lean_array_set pp_array_set
#define lean_array_uset pp_array_uset
#define lean_array_fset pp_array_fset
#define lean_array_push pp_array_push
#define lean_byte_array_set pp_byte_array_set
#define lean_byte_array_uset pp_byte_array_uset
#define lean_byte_array_fset pp_byte_array_fset
#define lean_byte_array_push pp_byte_array_push
#define lean_float_array_set pp_float_array_set
#define lean_float_array_uset pp_float_array_uset
#define lean_float_array_fset pp_float_array_fset
#define lean_float_array_push pp_float_array_push
#endif
