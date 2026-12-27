// Optional native Fidget backend for the geometry integration spike.
// Only the IO worker calls this. The pure field representation remains Lean.
#include <lean/lean.h>
#include <stdint.h>
#include <stdlib.h>
#if !defined(__EMSCRIPTEN__)
#include <dlfcn.h>
#include <pthread.h>
typedef void* (*compile_fn)(const uint8_t*,size_t);
typedef void (*free_fn)(void*);
typedef int32_t (*render_fn)(const void*,uint32_t,float,float,float,uint32_t,uint8_t*,size_t);
static pthread_once_t once=PTHREAD_ONCE_INIT;
static compile_fn compile_field;
static free_fn release_field;
static render_fn render_field;
static void load_backend(void) {
  const char* path=getenv("PROGRED_FIDGET_LIB");
  if(!path) {
#ifdef __APPLE__
    path="libgeometry_spike.dylib";
#else
    path="libgeometry_spike.so";
#endif
  }
  void* library=dlopen(path,RTLD_NOW|RTLD_LOCAL);
  if(!library)return;
  compile_field=(compile_fn)dlsym(library,"gs_compile");
  release_field=(free_fn)dlsym(library,"gs_free");
  render_field=(render_fn)dlsym(library,"gs_render");
  if(!compile_field||!release_field||!render_field){
    compile_field=NULL;release_field=NULL;render_field=NULL;dlclose(library);
  }
  // Successful loads stay resident; the native runtime owns worker threads.
}
#endif
static lean_obj_res failure(const char* msg) {
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
}
lean_obj_res progred_fidget_render(b_lean_obj_arg graph, uint32_t res,
    double scale,uint32_t color,lean_obj_arg world) {
  (void)world;
#if defined(__EMSCRIPTEN__)
  return failure("Fidget native library unavailable on this target");
#else
  if(res<8||res>1024||!(scale>0.0)||scale>1000000.0)
    return failure("Invalid Fidget preview dimensions");
  pthread_once(&once,load_backend);
  if(!compile_field || !release_field || !render_field)
    return failure("Optional Fidget module missing or incompatible");
  void* compiled=compile_field((const uint8_t*)lean_string_cstr(graph),lean_string_size(graph)-1);
  if(!compiled){return failure("Nonrepresentable Fidget expression");}
  size_t bytes=(size_t)res*res*4;
  lean_object* rgba=lean_alloc_sarray(1,bytes,bytes);
  int32_t code=render_field(compiled,res,(float)scale,.83f,.65f,color,lean_sarray_cptr(rgba),bytes);
  release_field(compiled);
  if(code){lean_dec(rgba);return failure("Fidget raster failed");}
  return lean_io_result_mk_ok(rgba);
#endif
}


// Exact native scalar evaluator for presentation only. The checked ray
// tracer, normal, lattice, planner and reviewed/exported G-code remain Lean.
// The tape is immutable, bounded, and uses the existing FIELD1 encoding.
#include <math.h>
#include <float.h>
#include <string.h>
#if !defined(__EMSCRIPTEN__)
_Static_assert(sizeof(double)==8 && DBL_MANT_DIG==53 && FLT_RADIX==2,
               "The exact field evaluator needs binary64");
enum { EF_COORD, EF_CONST, EF_ABS, EF_NEG, EF_SQUARE, EF_ADD, EF_SUB,
       EF_MUL, EF_DIV, EF_MIN, EF_MAX };
#define EF_LIMIT 1024
typedef struct {
  uint8_t op;
  uint16_t left, right;
  double constant;
} ef_instr;
typedef struct {
  unsigned count, root;
  ef_instr code[EF_LIMIT];
} ef_tape;

static lean_external_class *ef_class;
static pthread_once_t ef_once=PTHREAD_ONCE_INIT;
static void ef_free(void *ptr) { free(ptr); }
static void ef_foreach(void *ptr, b_lean_obj_arg f) { (void)ptr; (void)f; }
static void ef_init(void) {
  ef_class=lean_register_external_class(ef_free,ef_foreach);
}

// Parse unsigned decimal digits with full overflow and delimiting checks.
static int ef_number(const char **p,const char *end,uint64_t *out) {
  if(*p==end || **p<'0' || **p>'9') return 0;
  uint64_t n=0;
  while(*p<end && **p>='0' && **p<='9') {
    unsigned d=(unsigned)(**p-'0');
    if(n>(UINT64_MAX-d)/10) return 0;
    n=n*10+d;
    ++*p;
  }
  *out=n;return 1;
}
static int ef_sep(const char **p,const char *end,char ch) {
  if(*p==end || **p!=ch) return 0;
  ++*p;return 1;
}
static int ef_token(const char **p,const char *end,const char *s) {
  size_t n=strlen(s);
  if((size_t)(end-*p)<n || memcmp(*p,s,n)!=0) return 0;
  *p+=n;return 1;
}
static int ef_parse(const char *p,size_t len,ef_tape *t) {
  const char *end=p+len;
  if(!ef_token(&p,end,"FIELD1\n"))return 0;
  t->count=0;
  while(p<end) {
    uint64_t a=0,b=0;
    if(ef_token(&p,end,"root ")) {
      if(!ef_number(&p,end,&a)||a>=t->count||!ef_sep(&p,end,'\n')||p!=end)return 0;
      t->root=(unsigned)a;return 1;
    }
    if(t->count==EF_LIMIT)return 0;
    ef_instr ins={0};
    if(ef_token(&p,end,"coord ")) {
      if(!ef_number(&p,end,&a)||a>2)return 0;
      ins.op=EF_COORD;ins.left=(uint16_t)a;
    } else if(ef_token(&p,end,"const ")) {
      if(!ef_number(&p,end,&a))return 0;
      ins.op=EF_CONST;memcpy(&ins.constant,&a,8);
      if(!isfinite(ins.constant))return 0;
    } else {
      unsigned binary=0;
      if(ef_token(&p,end,"abs ")) ins.op=EF_ABS;
      else if(ef_token(&p,end,"neg ")) ins.op=EF_NEG;
      else if(ef_token(&p,end,"square ")) ins.op=EF_SQUARE;
      else if(ef_token(&p,end,"add ")) {ins.op=EF_ADD;binary=1;}
      else if(ef_token(&p,end,"sub ")) {ins.op=EF_SUB;binary=1;}
      else if(ef_token(&p,end,"mul ")) {ins.op=EF_MUL;binary=1;}
      else if(ef_token(&p,end,"div ")) {ins.op=EF_DIV;binary=1;}
      else if(ef_token(&p,end,"min ")) {ins.op=EF_MIN;binary=1;}
      else if(ef_token(&p,end,"max ")) {ins.op=EF_MAX;binary=1;}
      else return 0; // including cosine; the original closure evaluates it
      if(!ef_number(&p,end,&a)||a>=t->count)return 0;
      ins.left=(uint16_t)a;
      if(binary) {
        if(!ef_sep(&p,end,' ')||!ef_number(&p,end,&b)||b>=t->count)return 0;
        ins.right=(uint16_t)b;
      }
    }
    if(!ef_sep(&p,end,'\n'))return 0;
    t->code[t->count++]=ins;
  }
  return 0;
}
#endif

LEAN_EXPORT lean_obj_res progred_exact_field_compile(b_lean_obj_arg graph) {
#if defined(__EMSCRIPTEN__)
  (void)graph;return failure("Exact native evaluator unavailable");
#else
  size_t size=lean_string_size(graph)-1;
  const char *source=lean_string_cstr(graph);
  if(!size||size>65536||memchr(source,0,size))
    return failure("FIELD1 evaluator budget or encoding");
  ef_tape *t=(ef_tape*)malloc(sizeof *t);
  if(!t)return failure("Exact field allocation failed");
  if(!ef_parse(source,size,t)) {
    free(t);return failure("Unsupported FIELD1 exact evaluator input");
  }
  pthread_once(&ef_once,ef_init);
  return lean_io_result_mk_ok(lean_alloc_external(ef_class,t));
#endif
}

// World-erased Float ABI. No scratch state escapes this call. Any
// nonfinite coordinate/intermediate signals the caller to evaluate the
// original closure (rather than classifying it or changing NaN semantics).
LEAN_EXPORT double progred_exact_field_sample(b_lean_obj_arg tape,double x,double y,double z) {
#if defined(__EMSCRIPTEN__)
  (void)tape;(void)x;(void)y;(void)z;return NAN;
#else
  const ef_tape *t=(const ef_tape*)lean_get_external_data(tape);
  if(!isfinite(x)||!isfinite(y)||!isfinite(z))return NAN;
  const double coords[3]={x,y,z};
  double values[EF_LIMIT];
  for(unsigned i=0;i<t->count;++i) {
    const ef_instr *op=&t->code[i];
    double v;
    switch(op->op) {
      case EF_COORD:v=coords[op->left];break;
      case EF_CONST:v=op->constant;break;
      case EF_ABS:v=fabs(values[op->left]);break;
      case EF_NEG:v=-values[op->left];break;
      case EF_SQUARE:v=values[op->left]*values[op->left];break;
      case EF_ADD:v=values[op->left]+values[op->right];break;
      case EF_SUB:v=values[op->left]-values[op->right];break;
      case EF_MUL:v=values[op->left]*values[op->right];break;
      case EF_DIV:v=values[op->left]/values[op->right];break;
      // Lean Float min/max use left <= right; equal signed zeros retain
      // the selected operand. Do not use fmin/fmax or normalize -0.
      case EF_MIN:v=values[op->left]<=values[op->right]?values[op->left]:values[op->right];break;
      case EF_MAX:v=values[op->left]<=values[op->right]?values[op->right]:values[op->left];break;
      default:return NAN;
    }
    if(!isfinite(v))return NAN;
    values[i]=v;
  }
  return values[t->root];
#endif
}

