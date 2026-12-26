#include <lean/lean.h>
#include <stdint.h>
#include <stdio.h>
extern void lean_initialize_runtime_module(void);
extern uint32_t deui_text_width(uint8_t,uint32_t,b_lean_obj_arg);
extern uint32_t deui_text_height(uint8_t,uint32_t);
extern uint32_t deui_text_rise(uint8_t,uint32_t);
extern lean_obj_res deui_text_carets(uint8_t,uint32_t,b_lean_obj_arg);
extern lean_obj_res deui_text_breaks(uint8_t,b_lean_obj_arg);
static void print_array(lean_object *x) {
  putchar('[');for(size_t i=0;i<lean_array_size(x);i++)printf("%s%zu",i?",":"",lean_unbox(lean_array_get_core(x,i)));putchar(']');lean_dec(x);
}
int main(void){
  lean_initialize_runtime_module();
  const char *samples[]={"ffi, a←b · 12.5 mm", "Cafe\xCC\x81", "日本語 café", "\xF0\x9F\x91\xA9\xE2\x80\x8D\xF0\x9F\x92\xBB", "a  b\nnext", ""};
  for(size_t i=0;i<sizeof(samples)/sizeof(samples[0]);i++){
    lean_object *s=lean_mk_string(samples[i]);printf("sample %zu\n",i);
    for(uint8_t f=0;f<2;f++)for(uint32_t z=13;z<26;z+=12){printf("  font %u size %u: %u,%u,%u ",f,z,deui_text_width(f,z,s),deui_text_height(f,z),deui_text_rise(f,z));print_array(deui_text_carets(f,z,s));puts("");}
    for(uint8_t k=0;k<3;k++){printf("  breaks %u: ",k);print_array(deui_text_breaks(k,s));puts("");}lean_dec(s);
  }
}
