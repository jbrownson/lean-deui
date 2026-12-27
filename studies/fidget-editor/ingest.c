#include <lean/lean.h>
#include <stdint.h>
#include <string.h>
extern lean_obj_res progred_fidget_accept(lean_obj_arg,lean_obj_arg,lean_obj_arg);
LEAN_EXPORT lean_obj_res progred_fidget_ingest(const char* meta,const uint8_t* bytes,uint32_t n) {
  if (!meta || strlen(meta)>1100000 || n>4194304 || (n && !bytes))
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("Invalid analytic binary transfer")));
  lean_object* a=lean_alloc_sarray(1,n,n);
  if(n)memcpy(lean_sarray_cptr(a),bytes,n);
  return progred_fidget_accept(lean_mk_string(meta),a,lean_box(0));
}
