/* Actual Deui Font/Pixels/Breaks extern ABI, backed by local browser JS imports.
 * Existing Lean definitions/laws remain unchanged. All indexes are Unicode
 * scalars; use explicit UTF-8 byte length rather than strlen.
 */
#include <lean/lean.h>
#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
extern uint32_t db_fonts_ready(void);
extern uint32_t db_width(uint32_t,uint32_t,const char*,uint32_t);
extern uint32_t db_height(uint32_t,uint32_t),db_rise(uint32_t,uint32_t);
extern uint32_t db_carets(uint32_t,uint32_t,const char*,uint32_t,uint32_t*,uint32_t);
extern uint32_t db_breaks(uint32_t,const char*,uint32_t,uint32_t*,uint32_t);
static void fail(const char *what){fprintf(stderr,"Browser text ABI: %s\n",what);abort();}
static uint32_t bytes(b_lean_obj_arg t){
 size_t n=lean_string_size(t);if(n==0||n-1>UINT32_MAX)fail("bad String bytes");return (uint32_t)(n-1);
}
static uint32_t *buffer(b_lean_obj_arg t,uint32_t *cap){
 size_t len=lean_string_len(t);
 if(len>(SIZE_MAX/sizeof(uint32_t)-2)/2)fail("too many scalar positions");
 *cap=(uint32_t)(2*len+2);
 uint32_t *a=malloc((size_t)*cap*sizeof(uint32_t));if(!a)fail("allocation");return a;
}
static lean_obj_res array(uint32_t *a,uint32_t n,uint32_t cap){
 if(n>cap)fail("array capacity");
 lean_object *out=lean_mk_empty_array();
 for(uint32_t i=0;i<n;i++)out=lean_array_push(out,lean_uint32_to_nat(a[i]));
 free(a);return out;
}
LEAN_EXPORT uint32_t deui_browser_text_ready(void){return db_fonts_ready();}
LEAN_EXPORT uint32_t deui_text_width(uint8_t f,uint32_t z,b_lean_obj_arg s){return db_width(f,z,lean_string_cstr(s),bytes(s));}
LEAN_EXPORT uint32_t deui_text_height(uint8_t f,uint32_t z){return db_height(f,z);}
LEAN_EXPORT uint32_t deui_text_rise(uint8_t f,uint32_t z){return db_rise(f,z);}
LEAN_EXPORT lean_obj_res deui_text_carets(uint8_t f,uint32_t z,b_lean_obj_arg s){
 uint32_t cap,*a=buffer(s,&cap),n=db_carets(f,z,lean_string_cstr(s),bytes(s),a,cap);
 if(n!=lean_string_len(s)+1||n>cap||a[0]!=0)fail("caret count");
 for(uint32_t i=1;i<n;i++)if(a[i]<a[i-1])fail("nonmonotone caret");
 return array(a,n,cap);
}
LEAN_EXPORT lean_obj_res deui_text_breaks(uint8_t k,b_lean_obj_arg s){
 uint32_t cap,*a=buffer(s,&cap),n=db_breaks(k,lean_string_cstr(s),bytes(s),a,cap);
 if(n>cap||k>2)fail("break count");
 if(k==1&&n%2!=0)fail("word pairs");
 if(k!=1&&(n==0||a[0]!=0||a[n-1]!=lean_string_len(s)))fail("break endpoints");
 for(uint32_t i=0;i<n;i++)if(a[i]>lean_string_len(s)||(i&&a[i]<a[i-1]))fail("break bounds");
 return array(a,n,cap);
}
