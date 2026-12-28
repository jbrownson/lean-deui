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


// Exact row tiles of the sampled stock display. Native-only optional fast path;
// target-independent Lean fallback retains the same operation order.
#if !defined(__EMSCRIPTEN__)
typedef struct {double x,y,z;} st_P;
typedef struct {const double *grid;unsigned n;double size;st_P color;} st_view;
static inline double st_min_(double a,double b){return a<=b?a:b;}
static inline double st_max_(double a,double b){return a<=b?b:a;}
typedef struct {int valid,i,next;double weight;} st_Axis;
static inline st_Axis st_axis(const st_view *d,double x){
    if(fabs(x)>=d->size/2)return(st_Axis){0,0,0,0};
    double u=st_max_(0,st_min_(d->n-1,(x/d->size+0.5)*d->n-0.5));
    int i=(int)u;return(st_Axis){1,i,(int)st_min_(d->n-1,i+1),u-i};
}
static inline double st_get(const st_view *v,int i,int j){
    unsigned k=j*v->n+i;
    double z=v->grid[k];
    return z;
}
static inline double st_height(const st_view *v,st_Axis a,st_Axis b){
    if(!a.valid||!b.valid)return-v->size;
    double low=st_get(v,a.i,b.i)*(1-a.weight)+st_get(v,a.next,b.i)*a.weight;
    double high=st_get(v,a.i,b.next)*(1-a.weight)+st_get(v,a.next,b.next)*a.weight;
    return low*(1-b.weight)+high*b.weight;
}
static inline double st_field(const st_view *v,st_P p){
    st_Axis x=st_axis(v,p.x),y=st_axis(v,p.y),z=st_axis(v,p.z);
    return st_max_(fabs(p.x)-st_height(v,y,z),st_max_(fabs(p.y)-st_height(v,z,x),fabs(p.z)-st_height(v,x,y)));
}
static inline st_P st_add(st_P a,st_P b){return(st_P){a.x+b.x,a.y+b.y,a.z+b.z};}
static inline st_P st_scale(st_P a,double s){return(st_P){a.x*s,a.y*s,a.z*s};}
static inline double st_dot(st_P a,st_P b){return a.x*b.x+a.y*b.y+a.z*b.z;}
static inline st_P st_norm(st_P a){double len=sqrt(st_dot(a,a));return len>0?st_scale(a,1/len):(st_P){0,0,1};}
static const st_P st_direction={0.577350269,0.577350269,0.577350269},
    st_right={0.707106781,-0.707106781,0},
    st_up={-0.40824829,-0.40824829,0.81649658};
static st_P st_origin(const st_view *d,int i,int j,int res){
    double side=d->size*1.52,pixel=side/res;
    double u=-side/2+(i+0.5)*pixel,v=side/2-(j+0.5)*pixel;
    return st_add(st_scale(st_right,u),st_scale(st_up,v));
}
static inline st_P st_pos(st_P o,double t){return st_add(o,st_scale(st_direction,t));}
static inline int st_inside(const st_view *v,st_P o,double t){double f=st_field(v,st_pos(o,t));return f<=0;}
static double st_trace(const st_view *v,st_P o){
    double ext=v->size*0.95,upper=ext;
    if(st_inside(v,o,upper))return upper;
    for(int i=1;i<=32;i++){
        double lower=ext-(2*ext)*i/32.;
        if(st_inside(v,o,lower)){
            double lo=lower,hi=upper;
            for(int j=0;j<10;j++){double middle=(lo+hi)/2;if(st_inside(v,o,middle))lo=middle;else hi=middle;}
            return lo;
        }upper=lower;
    }return NAN;
}
static uint32_t st_shade(const st_view *v,st_P o,double t){
    if(isnan(t))return 0xff2c1d15;
    st_P p=st_pos(o,t);double e=v->size/2000;
    st_P n=st_norm((st_P){
        st_field(v,(st_P){p.x+e,p.y,p.z})-st_field(v,(st_P){p.x-e,p.y,p.z}),
        st_field(v,(st_P){p.x,p.y+e,p.z})-st_field(v,(st_P){p.x,p.y-e,p.z}),
        st_field(v,(st_P){p.x,p.y,p.z+e})-st_field(v,(st_P){p.x,p.y,p.z-e})
    });
    st_P light=st_norm((st_P){0.25,0.55,0.85}),half=st_norm(st_add(light,st_direction));
    double diffuse=st_max_(0,st_dot(n,light)),spec=st_max_(0,st_dot(n,half));
    double glossy=spec*spec*spec*spec*spec*spec*spec*spec;
    double intensity=0.22+0.70*diffuse;
    st_P c=st_add(st_scale(v->color,intensity),st_scale((st_P){0.24,0.24,0.24},glossy));
    uint32_t r=(uint32_t)st_max_(0,st_min_(255,c.x*255)),g=(uint32_t)st_max_(0,st_min_(255,c.y*255)),b=(uint32_t)st_max_(0,st_min_(255,c.z*255));
    return r|(g<<8)|(b<<16)|0xff000000;
}

#endif
LEAN_EXPORT lean_obj_res progred_stock_tile(b_lean_obj_arg heights,double size,
    uint32_t n,uint32_t res,uint32_t first,uint32_t last,double r,double g,double b,
    lean_obj_arg world) {
  (void)world;
#if defined(__EMSCRIPTEN__)
  (void)heights;(void)size;(void)n;(void)res;(void)first;(void)last;(void)r;(void)g;(void)b;
  return failure("Stock tiles unavailable on this target");
#else
  // A deliberately conservative finite domain. Entirely outside it, call
  // the exact Lean fallback; no Float overflow or NaN arithmetic is guessed.
  if(n!=64||res==0||res>512||first>=last||last>res||
     !(size>=1e-100&&size<=1e100)||!isfinite(r)||!isfinite(g)||!isfinite(b)||
     lean_sarray_size(heights)!=(size_t)n*n)return failure("Unsupported stock tile");
  const double *grid=lean_float_array_cptr(heights);
  for(size_t k=0;k<(size_t)n*n;k++)
    if(!isfinite(grid[k])||fabs(grid[k])>1e100)return failure("Unsupported stock height");
  st_view v={grid,n,size,{r,g,b}};
  size_t bytes=(size_t)(last-first)*res*4;
  lean_object *result=lean_alloc_sarray(1,bytes,bytes);
  uint8_t *dst=lean_sarray_cptr(result);
  for(uint32_t j=first;j<last;j++)for(uint32_t i=0;i<res;i++){
    st_P o=st_origin(&v,(int)i,(int)j,(int)res);
    uint32_t p=st_shade(&v,o,st_trace(&v,o));
    *dst++=(uint8_t)p;*dst++=(uint8_t)(p>>8);
    *dst++=(uint8_t)(p>>16);*dst++=(uint8_t)(p>>24);
  }
  return lean_io_result_mk_ok(result);
#endif
}

// Compact batch of new final-lattice rays. Prior lattice coordinates are
// omitted, not reshaded. The caller owns all previously visited samples.
LEAN_EXPORT lean_obj_res progred_stock_lattice_tile(b_lean_obj_arg heights,double size,
    uint32_t n,uint32_t res,uint32_t stride,uint32_t first,uint32_t last,
    double r,double g,double b,lean_obj_arg world) {
  (void)world;
#if defined(__EMSCRIPTEN__)
  (void)heights;(void)size;(void)n;(void)res;(void)stride;(void)first;(void)last;(void)r;(void)g;(void)b;
  return failure("Stock lattice tiles unavailable on this target");
#else
  if(n!=64 || res==0 || res>512 || !stride || stride>16 || (stride&(stride-1)) ||
     !(size>=1e-100&&size<=1e100) || !isfinite(r)||!isfinite(g)||!isfinite(b) ||
     lean_sarray_size(heights)!=(size_t)n*n)return failure("Unsupported stock lattice tile");
  unsigned offset=2%stride,width=(res+stride-1-offset)/stride;
  if(first>=last || last>width)return failure("Unsupported stock lattice rows");
  const double *grid=lean_float_array_cptr(heights);
  for(size_t k=0;k<(size_t)n*n;k++)
    if(!isfinite(grid[k])||fabs(grid[k])>1e100)return failure("Unsupported stock height");
  st_view v={grid,n,size,{r,g,b}};
  size_t bytes=(size_t)(last-first)*width*4;
  lean_object *result=lean_alloc_sarray(1,bytes,bytes);
  uint8_t *dst=lean_sarray_cptr(result);
  for(unsigned row=first;row<last;row++)for(unsigned col=0;col<width;col++){
    unsigned i=offset+col*stride,j=offset+row*stride;
    // Stride 16 is first at high resolution; stride 8 otherwise.
    unsigned initial=res>=256?16:8,prior=2*stride;
    uint32_t p=0;
    if(stride==initial || i%prior!=2%prior || j%prior!=2%prior){
      st_P o=st_origin(&v,(int)i,(int)j,(int)res);
      p=st_shade(&v,o,st_trace(&v,o));
    }
    *dst++=(uint8_t)p;*dst++=(uint8_t)(p>>8);
    *dst++=(uint8_t)(p>>16);*dst++=(uint8_t)(p>>24);
  }
  return lean_io_result_mk_ok(result);
#endif
}
