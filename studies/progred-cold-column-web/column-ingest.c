#include <lean/lean.h>
#include <stdint.h>
#include <string.h>
/* Confirm these world-erased IO signatures in generated Lean32 C at link. */
extern lean_obj_res progred_columns_take_origins(lean_obj_arg);
extern lean_obj_res progred_columns_accept(lean_obj_arg,lean_obj_arg,lean_obj_arg);
#define MAX_COLUMN_BYTES 622104u
static lean_obj_res bad(const char *message) {
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(message)));
}
LEAN_EXPORT lean_obj_res progred_columns_copy_origins(const char *ticket,uint8_t *dst,uint32_t n) {
  if (!ticket || strnlen(ticket,513)>512 || n>MAX_COLUMN_BYTES || n%24 || !n || !dst)
    return bad("Invalid column origin copy");
  lean_object *r=progred_columns_take_origins(lean_mk_string(ticket));
  if (!lean_io_result_is_ok(r)) return r;
  lean_object *a=lean_io_result_get_value(r); /* borrowed; r owns the value */
  if (!lean_is_sarray(a) || lean_sarray_elem_size(a)!=1 || lean_sarray_size(a)!=n) {
    lean_dec(r);return bad("Column origin copy length mismatch");
  }
  memcpy(dst,lean_sarray_cptr(a),n);
  lean_dec(r);
  return lean_io_result_mk_ok(lean_box(0));
}
LEAN_EXPORT lean_obj_res progred_columns_ingest(const char *meta,const uint8_t *origins,uint32_t on,
                                               const uint8_t *brackets,uint32_t bn) {
  if (!meta || strnlen(meta,1100001)>1100000 || on>MAX_COLUMN_BYTES || bn>MAX_COLUMN_BYTES ||
      on!=bn || on%24 || (on&&!origins) || (bn&&!brackets))
    return bad("Invalid column origin echo/bracket transfer");
  lean_object *a=lean_alloc_sarray(1,on,on),*b=lean_alloc_sarray(1,bn,bn);
  if(on)memcpy(lean_sarray_cptr(a),origins,on);
  if(bn)memcpy(lean_sarray_cptr(b),brackets,bn);
  return progred_columns_accept(lean_mk_string(meta),a,b); /* consumes all */
}
