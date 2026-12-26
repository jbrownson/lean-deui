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
