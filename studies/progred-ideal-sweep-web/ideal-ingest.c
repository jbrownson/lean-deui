#include <lean/lean.h>
#include <stdint.h>
#include <string.h>
/* Verify generated pinned Lean32 C declarations and final linker ABI.
 * IO world argument is erased in this cauli fork, as in the Fidget shim. */
extern lean_obj_res progred_ideal_take_payload(lean_obj_arg);
extern lean_obj_res progred_ideal_accept(lean_obj_arg,lean_obj_arg);

static lean_obj_res bad(const char *message) {
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(message)));
}

LEAN_EXPORT lean_obj_res progred_ideal_copy(const char *ticket,uint8_t *dst,uint32_t n) {
  if (!ticket || strnlen(ticket,513)>512 || n>5600000 || n%56 || (n&&!dst))
    return bad("Invalid SWEEP1 copy request");
  lean_object *r=progred_ideal_take_payload(lean_mk_string(ticket));
  if (!lean_io_result_is_ok(r)) return r; /* caller consumes result */
  lean_object *a=lean_io_result_get_value(r); /* borrowed; r owns it */
  if (!lean_is_sarray(a) || lean_sarray_elem_size(a)!=1 || lean_sarray_size(a)!=n) {
    lean_dec(r);
    return bad("SWEEP1 copied payload length mismatch");
  }
  if(n)memcpy(dst,lean_sarray_cptr(a),n);
  lean_dec(r);
  return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res progred_ideal_ingest(const char *meta,const uint8_t *bytes,uint32_t n) {
  if (!meta || strnlen(meta,1100001)>1100000 || n>102400 || (n&&!bytes))
    return bad("Invalid SWEEP1 binary reply");
  lean_object *a=lean_alloc_sarray(1,n,n);
  if(n)memcpy(lean_sarray_cptr(a),bytes,n);
  return progred_ideal_accept(lean_mk_string(meta),a); /* consumes both */
}
