/* Same real native text.c / generated direct-link text-static.c, and real
 * Lean String/Array ABI. Execute native dynamic, native direct, and Wasm.
 * Output JSONL plus terminal sentinel; never print success on a partial run. */
#include <lean/lean.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <locale.h>
#include <harfbuzz/hb.h>
#include <unicode/uchar.h>
#include <unicode/icudataver.h>
#include "text.h"
extern void lean_initialize_runtime_module(void);
extern uint32_t deui_text_width(uint8_t,uint32_t,b_lean_obj_arg);
extern uint32_t deui_text_height(uint8_t,uint32_t);
extern uint32_t deui_text_rise(uint8_t,uint32_t);
extern lean_obj_res deui_text_carets(uint8_t,uint32_t,b_lean_obj_arg);
extern lean_obj_res deui_text_breaks(uint8_t,b_lean_obj_arg);
extern int deui_web_text_install(const void*,size_t);
extern void *deui_web_outline(uint8_t,uint32_t,const char*);
#ifndef TEXT_DATA_BYTES
#error Must pin data size from verified extracted release asset
#endif
static const struct {const char *id,*s;} samples[] = {
  {"empty",""},{"spaces","  a  b  "},{"ascii","ffi, a←b · 12.5 mm"},
  {"A","A"},{"V","V"},{"AV","AV"},{"To","To"},{"ffi","ffi"},
  {"office","office efficient affinity"},
  {"lean","∀ x, α → β ← 12.5 mm"},{"nfc","café"},{"nfd","café"},
  {"combining","é"},{"zwj","👩‍💻"},{"flag","🇺🇸"},
  {"variation","✈️"},{"crlf","a\r\nb"},{"words","a  b"},
  {"nbsp","a b c"},{"cjk","日本語カタカナ café"},
  {"thai","ภาษาไทยภาษาไทย"},{"lao","ພາສາລາວພາສາລາວ"},
  {"khmer","ភាសាខ្មែរ"},{"mixed","abc العربية"},{"hebrew","שלום"}
};
static int require(int ok, const char *what) {
  if (!ok) fprintf(stderr,"FAIL: %s\n",what);
  return ok;
}
static int load_data(const char *path) {
  FILE *f=fopen(path,"rb"); if(!f) return 0;
  if(fseek(f,0,SEEK_END)) {fclose(f);return 0;}
  long got=ftell(f);
  if(got<0 || (size_t)got != (size_t)TEXT_DATA_BYTES || fseek(f,0,SEEK_SET)){fclose(f);return 0;}
  uint8_t *mem=malloc((size_t)got+15); if(!mem){fclose(f);return 0;}
  void *data=(void*)(((uintptr_t)mem+15u)&~(uintptr_t)15u);
  size_t n=fread(data,1,(size_t)got,f); fclose(f);
  if(n!=(size_t)got){free(mem);return 0;}
  /* Never free after registering: ICU owns a borrowed pointer for lifetime. */
  return deui_web_text_install(data,n);
}
static size_t number(lean_object *a,size_t i) {
  lean_object *x=lean_array_get_core(a,i);
  if(!lean_is_scalar(x)){fprintf(stderr,"non-small Nat in tiny corpus\n");exit(1);}
  return lean_unbox(x);
}
static void print_array(lean_object *a) {
  putchar('[');
  for(size_t i=0;i<lean_array_size(a);++i)printf("%s%zu",i?",":"",number(a,i));
  putchar(']');
}
static int exact(lean_object *a,const size_t *w,size_t n) {
  if(lean_array_size(a)!=n)return 0;
  for(size_t i=0;i<n;i++)if(number(a,i)!=w[i])return 0;
  return 1;
}
static int breaks(const char *id,lean_object *s) {
  size_t len=lean_string_len(s);
  printf("{\"kind\":\"breaks\",\"id\":\"%s\",\"length\":%zu,\"values\":[",id,len);
  for(uint8_t k=0;k<3;k++){
    lean_object *a=deui_text_breaks(k,s);
    size_t n=lean_array_size(a);
    for(size_t i=0;i<n;i++){
      if(!require(number(a,i)<=len && (!i || number(a,i)>=number(a,i-1)),"in-range ordered breaks"))return 0;
    }
    if(k!=1 && !require(n>0 && number(a,0)==0 && number(a,n-1)==len,"boundary endpoints"))return 0;
    if(k==1 && !require(!(n&1),"word pairs"))return 0;
    if(k==0){
      const size_t combining[]={0,2},zwj[]={0,3},crlf[]={0,1,3,4};
      if((!strcmp(id,"combining")||!strcmp(id,"flag")) && !require(exact(a,combining,2),"combined grapheme"))return 0;
      if(!strcmp(id,"zwj") && !require(exact(a,zwj,2),"ZWJ grapheme"))return 0;
      if(!strcmp(id,"crlf") && !require(exact(a,crlf,4),"CRLF grapheme"))return 0;
    }
    if(k==1){
      const size_t pairs[]={0,1,3,4};
      if(!strcmp(id,"words") && !require(exact(a,pairs,4),"word intervals"))return 0;
      if(!strcmp(id,"thai") && !require(n>=4,"Thai dictionary segmentation"))return 0;
    }
    if(k)putchar(','); print_array(a); lean_dec(a);
  }
  puts("]}");return 1;
}
static int shape(const char *id,const char *text,lean_object *s,uint8_t f,uint32_t z) {
  uint32_t w=deui_text_width(f,z,s),h=deui_text_height(f,z),r=deui_text_rise(f,z);
  lean_object *a=deui_text_carets(f,z,s);
  size_t n=lean_array_size(a);
  if(!require(n==lean_string_len(s)+1 && r<=h && n>0 &&
      number(a,0)==0 && number(a,n-1)==w,"caret array & metric endpoints"))return 0;
  uint8_t *buf=deui_web_outline(f,z,text);
  if(!require(buf!=NULL,"packed outline allocation"))return 0;
  uint32_t counts[2];memcpy(counts,buf,8);
  uint32_t nc=counts[0],np=counts[1];
  size_t pad=((size_t)nc+3u)&~(size_t)3u;
  const uint8_t *cmd=buf+8;
  const float *xy=(const float*)(buf+8+pad);
  DeuiOutline direct={0};deui_text_outline(f,(float)z,text,0,0,&direct);
  if(!require(direct.ncmds==nc && direct.npts==np &&
       (!nc || !memcmp(direct.cmds,cmd,nc)) &&
       (!np || !memcmp(direct.pts,xy,2*(size_t)np*sizeof(float))),"bridge exactly preserves native outline"))return 0;
  size_t need=0;
  for(size_t i=0;i<nc;i++){
    if(cmd[i]==DEUI_MOVE||cmd[i]==DEUI_LINE)need+=2;
    else if(cmd[i]==DEUI_CUBIC)need+=6;
    else if(cmd[i]!=DEUI_CLOSE)return 0;
  }
  if(!require(need==2*(size_t)np,"outline point count"))return 0;
  if(!strcmp(id,"empty")&&!require(w==0&&nc==0&&np==0,"empty text geometry"))return 0;
  if(!strcmp(id,"AV")&&!require(nc>0&&np>0,"actual glyph paths"))return 0;
  printf("{\"kind\":\"shape\",\"id\":\"%s\",\"font\":%u,\"size\":%u,\"width\":%u,\"height\":%u,\"rise\":%u,\"carets\":",id,f,z,w,h,r);
  print_array(a);lean_dec(a);printf(",\"commands\":[");
  for(size_t i=0;i<nc;i++)printf("%s%u",i?",":"",cmd[i]);
  printf("],\"points\":[");
  for(size_t i=0;i<2*(size_t)np;i++){
    if(!require(isfinite(xy[i]),"finite outline point"))return 0;
    printf("%s%.9g",i?",":"",(double)xy[i]);
  }
  puts("]}");free(buf);deui_outline_free(&direct);return 1;
}
/* Intentionally no fallback/alternate data. Bad header/too small must fail. */
LEAN_EXPORT int deui_probe_bad_data(void) {
  static _Alignas(16) uint8_t bad[32];
  return (!deui_web_text_install(NULL,0) && !deui_web_text_install(bad,16) &&
          !deui_web_text_install(bad,sizeof bad)) ? 0 : 1;
}
static int run(const char *path) {
  setlocale(LC_ALL,"C");
  if(!require(load_data(path),"verified ICU data installation"))return 1;
  lean_initialize_runtime_module();
  UVersionInfo data,icu,unicode;UErrorCode err=U_ZERO_ERROR;
  u_getDataVersion(data,&err);u_getVersion(icu);u_getUnicodeVersion(unicode);
  if(!require(U_SUCCESS(err)&&data[0]==76&&data[1]==1&&icu[0]==76&&icu[1]==1&&unicode[0]==16&&!strcmp(hb_version_string(),"10.2.0"),"pinned HB/ICU/Unicode/data versions"))return 1;
  printf("{\"kind\":\"versions\",\"hb\":\"%s\",\"icu\":\"%u.%u\",\"data\":\"%u.%u\",\"unicode\":\"%u.%u\"}\n",hb_version_string(),icu[0],icu[1],data[0],data[1],unicode[0],unicode[1]);
  const uint32_t sizes[]={13,15,25,96};
  for(size_t i=0;i<sizeof samples/sizeof samples[0];i++){
    lean_object *s=lean_mk_string(samples[i].s);
    if(!breaks(samples[i].id,s))return 1;
    for(uint8_t f=0;f<3;f++)for(size_t z=0;z<sizeof sizes/sizeof sizes[0];z++)
      if(!shape(samples[i].id,samples[i].s,s,f,sizes[z]))return 1;
    lean_dec(s);
  }
  lean_object *a=lean_mk_string("A"),*v=lean_mk_string("V"),*av=lean_mk_string("AV");
  uint32_t sum=deui_text_width(0,96,a)+deui_text_width(0,96,v);
  uint32_t kerned=deui_text_width(0,96,av);
  lean_dec(a);lean_dec(v);lean_dec(av);
  if(!require(kerned<sum,"Noto Sans AV kerning must actually occur"))return 1;
  printf("{\"kind\":\"kerning\",\"sum\":%u,\"kerned\":%u}\n",sum,kerned);
  lean_object *heading=lean_mk_string("Modern heading");
  uint32_t regular=deui_text_width(0,26,heading),strong=deui_text_width(2,26,heading);
  lean_dec(heading);
  if(!require(regular!=strong,"semibold must be the real distinct bundled face"))return 1;
  printf("{\"kind\":\"done\",\"samples\":%zu,\"shapes\":%zu}\n",sizeof samples/sizeof samples[0],12*(sizeof samples/sizeof samples[0]));
  return 0;
}
LEAN_EXPORT int deui_probe_run(void) {return run("/icudt76l.dat");}
#ifndef __EMSCRIPTEN__
int main(int argc,char **argv){
  if(argc!=2)return 2;
  if(!strcmp(argv[1],"--bad-data"))return deui_probe_bad_data();
  return run(argv[1]);
}
#endif
