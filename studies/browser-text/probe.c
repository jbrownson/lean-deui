#include <pthread.h>
#include <stdint.h>
#include <stdatomic.h>
#include <stdio.h>
#include <string.h>
#include <emscripten.h>
extern uint32_t db_fonts_ready(void),db_thread_role(void);
extern void db_trace(uint32_t,uint32_t);
extern uint32_t db_width(uint32_t,uint32_t,const char*,uint32_t);
extern uint32_t db_height(uint32_t,uint32_t),db_rise(uint32_t,uint32_t);
extern uint32_t db_carets(uint32_t,uint32_t,const char*,uint32_t,uint32_t*,uint32_t);
extern uint32_t db_breaks(uint32_t,const char*,uint32_t,uint32_t*,uint32_t);
static const char *samples[]={
 "", "AV", "office ffi", "é", "é", "👩‍💻", "🇺🇸", "a\r\nb",
 "lambda λ → ∀ ℕ ≤ ∑", "words, spaces and wrap", "中文漢字かな", "ภาษาไทย",
 "עברית العربية", "a verylongunbrokenword", "⟨ x, y ⟩"
};
#define NS (sizeof(samples)/sizeof(samples[0]))
#define CAP 256
static const uint32_t sizes[]={15,25,96};
#define NZ (sizeof(sizes)/sizeof(sizes[0]))
typedef struct {uint32_t n,a[CAP];} Vec;
typedef struct {uint32_t w,h,r;Vec c;} Shape;
typedef struct {uint32_t fonts,role;Vec breaks[NS][3];Shape shape[NS][2][NZ];uint32_t kern,unKern;} Result;
static Result result[3]; // main runtime worker and two genuine pthreads
static pthread_t t[2];
static _Atomic uint32_t finished;
static void *measure(void *arg){
 Result *r=arg;uint32_t who=(uint32_t)(r-result);db_trace(10,who);
 r->fonts=db_fonts_ready();r->role=db_thread_role();db_trace(11,who);
 if(!r->fonts){atomic_fetch_add_explicit(&finished,1,memory_order_release);return NULL;}
 for(uint32_t i=0;i<NS;i++){
  const char *s=samples[i];uint32_t n=(uint32_t)strlen(s);
  for(uint32_t k=0;k<3;k++){Vec *v=&r->breaks[i][k];v->n=db_breaks(k,s,n,v->a,CAP);}
  for(uint32_t f=0;f<2;f++)for(uint32_t j=0;j<NZ;j++){
   Shape *x=&r->shape[i][f][j];uint32_t z=sizes[j];
   x->w=db_width(f,z,s,n);x->h=db_height(f,z);x->r=db_rise(f,z);
   x->c.n=db_carets(f,z,s,n,x->c.a,CAP);
  }
 }
 r->kern=db_width(0,96,"AV",2);r->unKern=db_width(0,96,"A",1)+db_width(0,96,"V",1);
 db_trace(12,who);atomic_fetch_add_explicit(&finished,1,memory_order_release);
 return NULL;
}
static void vec(const Vec *v){printf("[");for(uint32_t i=0;i<v->n;i++)printf("%s%u",i?",":"",v->a[i]);printf("]");}
EMSCRIPTEN_KEEPALIVE int deui_browser_probe_start(void){
 atomic_store_explicit(&finished,0,memory_order_relaxed);db_trace(1,0);
 if(pthread_create(&t[0],NULL,measure,&result[1]))return 1;
 db_trace(2,0);
 if(pthread_create(&t[1],NULL,measure,&result[2]))return 2;
 db_trace(3,0);measure(&result[0]);db_trace(4,0);return 0;
}
static int finish(int blocking){
 if(!blocking&&atomic_load_explicit(&finished,memory_order_acquire)!=3)return -1;
 db_trace(5,0);pthread_join(t[0],NULL);db_trace(6,0);
 pthread_join(t[1],NULL);db_trace(7,0);
 // No print/proxy calls in children while main worker joins. Shared results.
 for(uint32_t thread=0;thread<3;thread++){
  Result *r=&result[thread];
  if(r->fonts!=1||r->role!=(thread!=0)||!(r->kern<r->unKern))return 3;
  printf("{\"thread\":%u,\"fonts\":%u,\"role\":%u,\"kern\":%u,\"unKern\":%u}\n",thread,r->fonts,r->role,r->kern,r->unKern);
  for(uint32_t i=0;i<NS;i++){
   printf("{\"thread\":%u,\"id\":%u,\"breaks\":[",thread,i);
   for(uint32_t k=0;k<3;k++){if(k)printf(",");vec(&r->breaks[i][k]);}printf("]}\n");
   for(uint32_t f=0;f<2;f++)for(uint32_t j=0;j<NZ;j++){
    Shape *x=&r->shape[i][f][j];
    printf("{\"thread\":%u,\"id\":%u,\"font\":%u,\"size\":%u,\"width\":%u,\"height\":%u,\"rise\":%u,\"carets\":",thread,i,f,sizes[j],x->w,x->h,x->r);
    vec(&x->c);printf("}\n");
   }
  }
 }
 return 0;
}
EMSCRIPTEN_KEEPALIVE int deui_browser_probe_poll(void){return finish(0);}
EMSCRIPTEN_KEEPALIVE int deui_browser_probe(void){
 int code=deui_browser_probe_start();return code?code:finish(1);
}
