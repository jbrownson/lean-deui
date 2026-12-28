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
enum { EF_COORD, EF_CONST, EF_ABS, EF_NEG, EF_SQUARE, EF_COS, EF_ADD, EF_SUB,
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
      // Lean v4.34 Float.cos is directly @[extern "cos"]; use the same
      // local libm double function (not a float approximation/intrinsic).
      else if(ef_token(&p,end,"cos ")) ins.op=EF_COS;
      else if(ef_token(&p,end,"add ")) {ins.op=EF_ADD;binary=1;}
      else if(ef_token(&p,end,"sub ")) {ins.op=EF_SUB;binary=1;}
      else if(ef_token(&p,end,"mul ")) {ins.op=EF_MUL;binary=1;}
      else if(ef_token(&p,end,"div ")) {ins.op=EF_DIV;binary=1;}
      else if(ef_token(&p,end,"min ")) {ins.op=EF_MIN;binary=1;}
      else if(ef_token(&p,end,"max ")) {ins.op=EF_MAX;binary=1;}
      else return 0; // unknown expression operators use the reference closure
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
      case EF_COS:v=cos(values[op->left]);break;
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
typedef struct {const double *grid;unsigned n;double size;st_P color,direction,right,up;} st_view;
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
    return st_add(st_scale(d->right,u),st_scale(d->up,v));
}
static inline st_P st_pos(const st_view *v,st_P o,double t){return st_add(o,st_scale(v->direction,t));}
static inline int st_inside(const st_view *v,st_P o,double t){double f=st_field(v,st_pos(v,o,t));return f<=0;}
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
    st_P p=st_pos(v,o,t);double e=v->size/2000;
    st_P n=st_norm((st_P){
        st_field(v,(st_P){p.x+e,p.y,p.z})-st_field(v,(st_P){p.x-e,p.y,p.z}),
        st_field(v,(st_P){p.x,p.y+e,p.z})-st_field(v,(st_P){p.x,p.y-e,p.z}),
        st_field(v,(st_P){p.x,p.y,p.z+e})-st_field(v,(st_P){p.x,p.y,p.z-e})
    });
    st_P light=st_norm((st_P){0.25,0.55,0.85}),half=st_norm(st_add(light,v->direction));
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
  st_view v={grid,n,size,{r,g,b},st_direction,st_right,st_up};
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
LEAN_EXPORT lean_obj_res progred_stock_camera_lattice_tile(b_lean_obj_arg heights,double size,
    uint32_t n,uint32_t res,uint32_t stride,uint32_t first,uint32_t last,
    double r,double g,double b,double dx,double dy,double dz,double rx,double ry,double rz,double ux,double uy,double uz,lean_obj_arg world) {
  (void)world;
#if defined(__EMSCRIPTEN__)
  (void)heights;(void)size;(void)n;(void)res;(void)stride;(void)first;(void)last;(void)r;(void)g;(void)b;(void)dx;(void)dy;(void)dz;(void)rx;(void)ry;(void)rz;(void)ux;(void)uy;(void)uz;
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
  st_P d={dx,dy,dz},right={rx,ry,rz},up={ux,uy,uz};
  if(!isfinite(st_dot(d,d))||!isfinite(st_dot(right,right))||!isfinite(st_dot(up,up))||
     st_dot(d,d)>2||st_dot(right,right)>2||st_dot(up,up)>2)
    return failure("Unsupported stock camera");
  st_view v={grid,n,size,{r,g,b},d,right,up};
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

LEAN_EXPORT lean_obj_res progred_stock_lattice_tile(b_lean_obj_arg heights,double size,
    uint32_t n,uint32_t res,uint32_t stride,uint32_t first,uint32_t last,
    double r,double g,double b,lean_obj_arg world) {
  return progred_stock_camera_lattice_tile(heights,size,n,res,stride,first,last,r,g,b,
    0.577350269,0.577350269,0.577350269,0.707106781,-0.707106781,0,
    -0.40824829,-0.40824829,0.81649658,world);
}

// Native-only interactive surface proxy. Input is a Lean-owned, bounded
// model-space sample lattice, not an implicit distance certificate. The
// returned packed triangle mesh is owned by Lean; this C boundary retains
// nothing between calls. It is never used for an exact final ray or CAM.
#if !defined(__EMSCRIPTEN__)
#define ORBIT_MAX_TRIANGLES 120000u
#define ORBIT_VERTEX_BYTES 24u
#define ORBIT_INDEX_BYTES 12u
#define ORBIT_HEADER_BYTES 20u
#define ORBIT_MAX_VERTICES 180000u
typedef struct { double x,y,z; } om_vec;
typedef struct { om_vec p,n; double value; uint32_t index; } om_sample;
typedef struct { om_vec p,n; } om_vertex;
static om_vec om_add(om_vec a,om_vec b){return (om_vec){a.x+b.x,a.y+b.y,a.z+b.z};}
static om_vec om_mul(om_vec a,double s){return (om_vec){a.x*s,a.y*s,a.z*s};}
static double om_dot(om_vec a,om_vec b){return a.x*b.x+a.y*b.y+a.z*b.z;}
static om_vec om_normal(om_vec v){
  double m=fmax(fabs(v.x),fmax(fabs(v.y),fabs(v.z)));
  if(!(m>0.0)||!isfinite(m))return (om_vec){0,0,0};
  v=om_mul(v,1/m);double len=sqrt(om_dot(v,v));
  return len>0?om_mul(v,1/len):(om_vec){0,0,0};
}
static size_t om_index(unsigned n,unsigned x,unsigned y,unsigned z){
  return (size_t)x+(size_t)n*((size_t)y+(size_t)n*z);
}
static double om_derivative(double a,double b){
  // A common positive scaling at both ends avoids binary64 overflow.
  return a*0.5-b*0.5;
}
static om_sample om_at(const double *grid,unsigned n,unsigned x,unsigned y,unsigned z){
  double step=1.8/(double)(n-1);
  double vx=om_derivative(grid[om_index(n,x+1<n?x+1:x,y,z)],grid[om_index(n,x?x-1:x,y,z)]);
  double vy=om_derivative(grid[om_index(n,x,y+1<n?y+1:y,z)],grid[om_index(n,x,y?y-1:y,z)]);
  double vz=om_derivative(grid[om_index(n,x,y,z+1<n?z+1:z)],grid[om_index(n,x,y,z?z-1:z)]);
  return (om_sample){{-.9+x*step,-.9+y*step,-.9+z*step},om_normal((om_vec){vx,vy,vz}),grid[om_index(n,x,y,z)],(uint32_t)om_index(n,x,y,z)};
}
static om_vertex om_edge(om_sample a,om_sample b){
  double av=fabs(a.value),bv=fabs(b.value),m=fmax(av,bv);
  double t=m>0?(av/m)/(av/m+bv/m):.5;
  return (om_vertex){om_add(om_mul(a.p,1-t),om_mul(b.p,t)),
    om_normal(om_add(om_mul(a.n,1-t),om_mul(b.n,t)))};
}
static void om_put_u32(uint8_t *p,uint32_t u){
  p[0]=(uint8_t)u;p[1]=(uint8_t)(u>>8);p[2]=(uint8_t)(u>>16);p[3]=(uint8_t)(u>>24);
}
static uint32_t om_get_u32(const uint8_t *p){
  return (uint32_t)p[0]|((uint32_t)p[1]<<8)|((uint32_t)p[2]<<16)|((uint32_t)p[3]<<24);
}
static void om_put_float(uint8_t *p,float f){
  uint32_t u;memcpy(&u,&f,4);om_put_u32(p,u);
}
static float om_get_float(const uint8_t *p){
  uint32_t u=om_get_u32(p);float f;memcpy(&f,&u,4);return f;
}
typedef struct {
  uint8_t *verts,*indices;
  uint32_t *edges;
  unsigned n,vertex_count,vertex_cap,tri_count,tri_cap;
} om_mesh;
static void om_free_mesh(om_mesh *m){free(m->verts);free(m->indices);free(m->edges);}
static uint32_t om_edge_index(om_mesh *m,om_sample a,om_sample b){
  // The six tetrahedra share one monotone cube diagonal. Every edge is
  // an ordered lattice endpoint plus one of seven positive directions,
  // so all adjacent cells share exactly the same vertex without hashing.
  if(a.index>b.index){om_sample tmp=a;a=b;b=tmp;}
  uint32_t delta=b.index-a.index,dx=delta%m->n,dy=(delta/m->n)%m->n,dz=delta/(m->n*m->n);
  unsigned dir=dx+2*dy+4*dz;
  if(dx>1||dy>1||dz>1||!dir)return UINT32_MAX;
  size_t slot=(size_t)a.index*7+(dir-1);
  if(m->edges[slot])return m->edges[slot]-1;
  if(m->vertex_count==ORBIT_MAX_VERTICES)return UINT32_MAX;
  if(m->vertex_count==m->vertex_cap){
    unsigned cap=m->vertex_cap?2*m->vertex_cap:1024;
    if(cap>ORBIT_MAX_VERTICES)cap=ORBIT_MAX_VERTICES;
    uint8_t *next=(uint8_t*)realloc(m->verts,(size_t)cap*ORBIT_VERTEX_BYTES);
    if(!next)return UINT32_MAX;
    m->verts=next;m->vertex_cap=cap;
  }
  om_vertex v=om_edge(a,b);
  double vals[6]={v.p.x,v.p.y,v.p.z,v.n.x,v.n.y,v.n.z};
  uint8_t *dst=m->verts+(size_t)m->vertex_count*ORBIT_VERTEX_BYTES;
  for(unsigned j=0;j<6;j++)om_put_float(dst+4*j,(float)vals[j]);
  m->edges[slot]=m->vertex_count+1;
  return m->vertex_count++;
}
static int om_emit(om_mesh *m,uint32_t a,uint32_t b,uint32_t c){
  if(a==UINT32_MAX||b==UINT32_MAX||c==UINT32_MAX||m->tri_count==ORBIT_MAX_TRIANGLES)return 0;
  if(m->tri_count==m->tri_cap) {
    unsigned cap=m->tri_cap?2*m->tri_cap:1024;
    if(cap>ORBIT_MAX_TRIANGLES)cap=ORBIT_MAX_TRIANGLES;
    uint8_t *next=(uint8_t*)realloc(m->indices,(size_t)cap*ORBIT_INDEX_BYTES);
    if(!next)return 0;
    m->indices=next;m->tri_cap=cap;
  }
  uint8_t *dst=m->indices+(size_t)m->tri_count*ORBIT_INDEX_BYTES;
  om_put_u32(dst,a);om_put_u32(dst+4,b);om_put_u32(dst+8,c);
  m->tri_count++;return 1;
}
static int om_tet(om_mesh *m,const om_sample corners[8],const unsigned tet[4]){
  unsigned inside[4],outside[4],ni=0,no=0;
  for(unsigned k=0;k<4;k++){
    unsigned i=tet[k];
    if(corners[i].value<=0)inside[ni++]=i;else outside[no++]=i;
  }
  if(ni==0||no==0)return 1;
  if(ni==1||no==1){
    unsigned p=ni==1?inside[0]:outside[0],*q=ni==1?outside:inside;
    uint32_t a=om_edge_index(m,corners[p],corners[q[0]]);
    uint32_t b=om_edge_index(m,corners[p],corners[q[1]]);
    uint32_t c=om_edge_index(m,corners[p],corners[q[2]]);
    return om_emit(m,a,b,c);
  }
  uint32_t a=om_edge_index(m,corners[inside[0]],corners[outside[0]]);
  uint32_t b=om_edge_index(m,corners[inside[0]],corners[outside[1]]);
  uint32_t c=om_edge_index(m,corners[inside[1]],corners[outside[1]]);
  uint32_t d=om_edge_index(m,corners[inside[1]],corners[outside[0]]);
  return om_emit(m,a,b,c)&&om_emit(m,a,c,d);
}
#endif
LEAN_EXPORT lean_obj_res progred_orbit_mesh(b_lean_obj_arg lattice,uint32_t n,lean_obj_arg world){
  (void)world;
#if defined(__EMSCRIPTEN__)
  (void)lattice;(void)n;
  return failure("Orbit mesh unavailable");
#else
  if(n<2||n>65||lean_sarray_size(lattice)!=(size_t)n*n*n)return failure("Invalid orbit lattice");
  const double *grid=lean_float_array_cptr(lattice);
  unsigned inside=0,mixed=0;
  for(size_t i=0;i<(size_t)n*n*n;i++){
    if(!isfinite(grid[i]))return failure("Nonfinite orbit lattice");
    if(grid[i]<=0)inside++;
  }
  static const unsigned tets[6][4]={{0,1,3,7},{0,3,2,7},{0,2,6,7},{0,6,4,7},{0,4,5,7},{0,5,1,7}};
  om_mesh mesh={0};mesh.n=n;
  mesh.edges=(uint32_t*)calloc((size_t)n*n*n*7,sizeof(uint32_t));
  if(!mesh.edges)return failure("Orbit edge allocation failed");
  for(unsigned z=0;z+1<n;z++)for(unsigned y=0;y+1<n;y++)for(unsigned x=0;x+1<n;x++){
    unsigned mask=0;
    for(unsigned k=0;k<8;k++)if(grid[om_index(n,x+(k&1),y+((k>>1)&1),z+(k>>2))]<=0)mask|=1u<<k;
    if(mask==0||mask==255)continue;
    mixed++;
    om_sample corners[8];
    for(unsigned k=0;k<8;k++)corners[k]=om_at(grid,n,x+(k&1),y+((k>>1)&1),z+(k>>2));
    for(unsigned i=0;i<6;i++)if(!om_tet(&mesh,corners,tets[i])){
      om_free_mesh(&mesh);return failure("Orbit mesh vertex/triangle budget exceeded");
    }
  }
  if(!mesh.tri_count){om_free_mesh(&mesh);return failure("No sampled orbit surface");}
  size_t vs=(size_t)mesh.vertex_count*ORBIT_VERTEX_BYTES,ts=(size_t)mesh.tri_count*ORBIT_INDEX_BYTES;
  size_t len=ORBIT_HEADER_BYTES+vs+ts;
  lean_object *result=lean_alloc_sarray(1,len,len);
  uint8_t *dst=lean_sarray_cptr(result);
  memcpy(dst,"OMI1",4);
  om_put_u32(dst+4,mesh.vertex_count);om_put_u32(dst+8,mesh.tri_count);
  om_put_u32(dst+12,mixed);om_put_u32(dst+16,inside);
  memcpy(dst+ORBIT_HEADER_BYTES,mesh.verts,vs);memcpy(dst+ORBIT_HEADER_BYTES+vs,mesh.indices,ts);
  om_free_mesh(&mesh);
  return lean_io_result_mk_ok(result);
#endif
}
#if !defined(__EMSCRIPTEN__)
typedef struct {double x,y,z;om_vec normal;} om_screen;
static double om_area(om_screen a,om_screen b,double x,double y){
  return (b.x-a.x)*(y-a.y)-(b.y-a.y)*(x-a.x);
}
static uint8_t om_channel(double x){return (uint8_t)(fmax(0,fmin(255,x*255)));}
#endif
LEAN_EXPORT lean_obj_res progred_orbit_raster(b_lean_obj_arg mesh,uint32_t n,uint32_t rgb,
    double dx,double dy,double dz,double rx,double ry,double rz,double ux,double uy,double uz,
    lean_obj_arg world){
  (void)world;
#if defined(__EMSCRIPTEN__)
  (void)mesh;(void)n;(void)rgb;(void)dx;(void)dy;(void)dz;(void)rx;(void)ry;(void)rz;(void)ux;(void)uy;(void)uz;
  return failure("Orbit raster unavailable");
#else
  size_t len=lean_sarray_size(mesh);
  const uint8_t *src=lean_sarray_cptr(mesh);
  if(n==0||n>512||len<ORBIT_HEADER_BYTES||memcmp(src,"OMI1",4))return failure("Invalid orbit mesh header");
  uint32_t nv=om_get_u32(src+4),nt=om_get_u32(src+8);
  if(!nv||nv>ORBIT_MAX_VERTICES||!nt||nt>ORBIT_MAX_TRIANGLES||
      len!=ORBIT_HEADER_BYTES+(size_t)nv*ORBIT_VERTEX_BYTES+(size_t)nt*ORBIT_INDEX_BYTES)
    return failure("Invalid orbit mesh dimensions");
  om_vec d={dx,dy,dz}, r={rx,ry,rz}, u={ux,uy,uz};
  if(!isfinite(om_dot(d,d))||!isfinite(om_dot(r,r))||!isfinite(om_dot(u,u))||
    om_dot(d,d)>2||om_dot(r,r)>2||om_dot(u,u)>2)return failure("Invalid orbit camera");
  size_t pixels=(size_t)n*n;
  double *depth=(double*)malloc(pixels*sizeof(double));
  if(!depth)return failure("Orbit depth allocation failed");
  om_screen *projected=(om_screen*)malloc((size_t)nv*sizeof(om_screen));
  if(!projected){free(depth);return failure("Orbit vertex projection allocation failed");}
  lean_object *result=lean_alloc_sarray(1,4*pixels,4*pixels);
  uint8_t *dst=lean_sarray_cptr(result);
  for(size_t k=0;k<pixels;k++){
    depth[k]=-DBL_MAX;dst[4*k]=0x15;dst[4*k+1]=0x1d;dst[4*k+2]=0x2c;dst[4*k+3]=255;
  }
  om_vec light=om_normal((om_vec){.25,.55,.85}),half=om_normal(om_add(light,d));
  double br=((rgb>>16)&255)/255.,bg=((rgb>>8)&255)/255.,bb=(rgb&255)/255.;
  for(unsigned k=0;k<nv;k++){
    const uint8_t *p=src+ORBIT_HEADER_BYTES+(size_t)k*ORBIT_VERTEX_BYTES;
    om_vec point={om_get_float(p),om_get_float(p+4),om_get_float(p+8)};
    om_vec normal={om_get_float(p+12),om_get_float(p+16),om_get_float(p+20)};
    if(!isfinite(om_dot(point,point))||om_dot(point,point)>3||!isfinite(om_dot(normal,normal))||om_dot(normal,normal)>2){
      free(projected);free(depth);lean_dec(result);return failure("Invalid packed orbit vertex");
    }
    projected[k]=(om_screen){(0.5+om_dot(r,point)/1.52)*n,(0.5-om_dot(u,point)/1.52)*n,om_dot(d,point),normal};
  }
  const uint8_t *indices=src+ORBIT_HEADER_BYTES+(size_t)nv*ORBIT_VERTEX_BYTES;
  for(unsigned at=0;at<nt;at++){
    om_screen v[3];
    for(unsigned k=0;k<3;k++){
      uint32_t index=om_get_u32(indices+(size_t)at*ORBIT_INDEX_BYTES+4*k);
      if(index>=nv){free(projected);free(depth);lean_dec(result);return failure("Orbit index outside vertex buffer");}
      v[k]=projected[index];
    }
    double area=om_area(v[0],v[1],v[2].x,v[2].y);
    if(fabs(area)<1e-10)continue;
    int x0=(int)fmax(0,floor(fmin(v[0].x,fmin(v[1].x,v[2].x))));
    int x1=(int)fmin((double)n-1,ceil(fmax(v[0].x,fmax(v[1].x,v[2].x))));
    int y0=(int)fmax(0,floor(fmin(v[0].y,fmin(v[1].y,v[2].y))));
    int y1=(int)fmin((double)n-1,ceil(fmax(v[0].y,fmax(v[1].y,v[2].y))));
    for(int y=y0;y<=y1;y++)for(int x=x0;x<=x1;x++){
      double a=om_area(v[1],v[2],x+.5,y+.5)/area,b=om_area(v[2],v[0],x+.5,y+.5)/area,c=1-a-b;
      if(a<0||b<0||c<0)continue;
      double z=a*v[0].z+b*v[1].z+c*v[2].z;
      if(z>0.95||z<-.95)continue;
      size_t index=(size_t)y*n+x;
      if(z<=depth[index])continue;
      depth[index]=z;
      // Interpolated unit normals are already bounded: avoid the general
      // overflow-safe normalization used during field/edge preparation.
      om_vec normal=om_add(om_add(om_mul(v[0].normal,a),om_mul(v[1].normal,b)),om_mul(v[2].normal,c));
      double length2=om_dot(normal,normal);
      normal=length2>1e-20?om_mul(normal,1/sqrt(length2)):(om_vec){0,0,0};
      double diff=fmax(0,om_dot(normal,light)),spec=fmax(0,om_dot(normal,half));
      double glossy=spec*spec*spec*spec*spec*spec*spec*spec, intensity=.22+.70*diff;
      dst[4*index]=om_channel(br*intensity+.24*glossy);
      dst[4*index+1]=om_channel(bg*intensity+.24*glossy);
      dst[4*index+2]=om_channel(bb*intensity+.24*glossy);
    }
  }
  free(projected);free(depth);
  return lean_io_result_mk_ok(result);
#endif
}
