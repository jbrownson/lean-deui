#include <lean/lean.h>
#include <stdio.h>
#include <string.h>
extern void lean_initialize_runtime_module(void);
static int verify(const char *text,const uint32_t *expected,unsigned count) {
  lean_obj_res l=lean_string_data(lean_mk_string(text));
  lean_object *tail=l;
  for(unsigned i=0;i<count;i++){
    if(lean_is_scalar(tail)||lean_obj_tag(tail)!=1){fprintf(stderr,"FAIL: premature nil in '%s'\n",text);return 1;}
    uint32_t c=lean_unbox_uint32(lean_ctor_get(tail,0));
    if(c!=expected[i]){fprintf(stderr,"FAIL: char %u != %u\n",c,expected[i]);return 2;}
    tail=lean_ctor_get(tail,1);
  }
  if(!lean_is_scalar(tail)||lean_unbox(tail)!=0){fprintf(stderr,"FAIL: List.nil not tagged scalar for '%s'\n",text);return 3;}
  lean_obj_res back=lean_string_mk(l);
  if(strcmp(lean_string_cstr(back),text)!=0){fprintf(stderr,"FAIL: roundtrip '%s'\n",text);return 4;}
  lean_dec_ref(back); printf("PASS '%s': %u Unicode scalars; immediate nil; exact round trip\n",text,count);return 0;
}
int main(void) {
  lean_initialize_runtime_module();
  const uint32_t a[]={97,98,99}, b[]={67,97,102,101,0x301}, c[]={0x1f469,0x200d,0x1f4bb};
  int errors=0;errors+=verify("",0,0);errors+=verify("abc",a,3);errors+=verify("Cafe\xCC\x81",b,5);errors+=verify("\xF0\x9F\x91\xA9\xE2\x80\x8D\xF0\x9F\x92\xBB",c,3);return errors?1:0;
}
