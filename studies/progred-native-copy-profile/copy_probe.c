/* Test-only native numeric copy instrumentation; no external data access. */
#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif
#include <lean/lean.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdatomic.h>
#include <stdio.h>
#include <string.h>
#include <pthread.h>
#include <dlfcn.h>

enum { PP_OBJECT=1, PP_BYTE=2, PP_FLOAT=3 };
enum { PP_SET=1, PP_USET=2, PP_FSET=3, PP_PUSH=4 };
enum { PP_MAX_SITES=4096 };
typedef struct {
  uintptr_t pc;
  unsigned kind, op, used;
  uint64_t calls, shared, exclusive, copies, copy_bytes, alloc_payload_bytes;
  uint64_t min_size, max_size, invalid, mismatches;
} pp_site;
static pp_site table[PP_MAX_SITES];
static _Atomic unsigned active, foreign_calls;
#if defined(__has_builtin)
#if __has_builtin(__builtin_extract_return_addr)
#define PP_CALLER() ((uintptr_t)__builtin_extract_return_addr(__builtin_return_address(0)))
#else
#define PP_CALLER() ((uintptr_t)__builtin_return_address(0))
#endif
#else
#define PP_CALLER() ((uintptr_t)__builtin_return_address(0))
#endif
static pthread_t owner;
static unsigned dropped, mode;
static uint32_t case_id;

static void pp_note(unsigned kind, unsigned op, size_t size, size_t cap,
                    size_t new_cap, size_t elem, unsigned shared, unsigned valid,
                    unsigned copied, uintptr_t pc) {
  if (!pthread_equal(owner,pthread_self())) {
    atomic_fetch_add_explicit(&foreign_calls,1,memory_order_relaxed);
    return;
  }
  /* No malloc or Lean object reference is acquired by this recorder. */
  unsigned slot=(unsigned)((pc>>2) ^ (kind*131u) ^ (op*1009u)) & (PP_MAX_SITES-1);
  for(unsigned n=0;n<PP_MAX_SITES;n++,slot=(slot+1)&(PP_MAX_SITES-1)){
    pp_site *s=&table[slot];
    if(!s->used){s->used=1;s->pc=pc;s->kind=kind;s->op=op;s->min_size=size;s->max_size=size;}
    if(s->pc!=pc||s->kind!=kind||s->op!=op)continue;
    s->calls++; s->shared+=shared; s->exclusive+=!shared; s->copies+=copied;
    if(copied){s->copy_bytes+=(uint64_t)size*elem;s->alloc_payload_bytes+=(uint64_t)new_cap*elem;}
    if(size<s->min_size)s->min_size=size;
    if(size>s->max_size)s->max_size=size;
    s->invalid+=!valid;
    s->mismatches+=copied!=(valid&&(shared||(op==PP_PUSH&&size==cap)));
    return;
  }
  dropped++;
}
LEAN_EXPORT lean_obj_res progred_copy_probe_begin(uint8_t enable,uint32_t label) {
  atomic_store_explicit(&active,0,memory_order_release);
  memset(table,0,sizeof table); atomic_store_explicit(&foreign_calls,0,memory_order_relaxed);
  dropped=0; owner=pthread_self(); case_id=label; mode=enable?1:0;
  fprintf(stderr,"PP_BEGIN %u %u\n",case_id,mode); fflush(stderr);
  atomic_store_explicit(&active,mode,memory_order_release);
  return lean_io_result_mk_ok(lean_box(0));
}
LEAN_EXPORT lean_obj_res progred_copy_probe_end(void) {
  atomic_store_explicit(&active,0,memory_order_release);
  unsigned sites=0;
  for(unsigned i=0;i<PP_MAX_SITES;i++)if(table[i].used){
    pp_site *s=&table[i]; Dl_info sym;
    memset(&sym,0,sizeof sym);
    int found=dladdr((void*)s->pc,&sym);
    uintptr_t rel=found&&sym.dli_fbase?s->pc-(uintptr_t)sym.dli_fbase:0;
    /* Private local diagnostic only. Raw offsets/symbols are never uploaded. */
    fprintf(stderr,"PP_SITE %u %u %u %" PRIuPTR " %s %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
      case_id,s->kind,s->op,rel,found&&sym.dli_sname?sym.dli_sname:"unresolved",
      s->calls,s->shared,s->exclusive,s->copies,s->copy_bytes,s->alloc_payload_bytes,
      s->min_size,s->max_size,s->invalid,s->mismatches);
    sites++;
  }
  fprintf(stderr,"PP_END %u %u %u %u %u\n",case_id,mode,sites,dropped,atomic_load_explicit(&foreign_calls,memory_order_relaxed));
  return lean_io_result_mk_ok(lean_box(0));
}

__attribute__((noinline)) LEAN_EXPORT lean_obj_res pp_array_set(lean_obj_arg a, b_lean_obj_arg i, lean_obj_arg v) {
  if (!atomic_load_explicit(&active,memory_order_relaxed)) return lean_array_set(a,i,v);
  size_t size=lean_array_size(a), cap=lean_array_capacity(a);
  unsigned shared=!lean_is_exclusive(a), valid=(lean_is_scalar(i) && lean_unbox(i) < size);
  uintptr_t before=(uintptr_t)a;
  uintptr_t pc=PP_CALLER();
  lean_obj_res r=lean_array_set(a,i,v);
  pp_note(PP_OBJECT,PP_SET,size,cap,lean_array_capacity(r),sizeof(lean_object *),shared,valid,(uintptr_t)r!=before,pc);
  return r;
}
__attribute__((noinline)) LEAN_EXPORT lean_obj_res pp_array_uset(lean_obj_arg a, size_t i, lean_obj_arg v) {
  if (!atomic_load_explicit(&active,memory_order_relaxed)) return lean_array_uset(a,i,v);
  size_t size=lean_array_size(a), cap=lean_array_capacity(a);
  unsigned shared=!lean_is_exclusive(a), valid=(i < size);
  uintptr_t before=(uintptr_t)a;
  uintptr_t pc=PP_CALLER();
  lean_obj_res r=lean_array_uset(a,i,v);
  pp_note(PP_OBJECT,PP_USET,size,cap,lean_array_capacity(r),sizeof(lean_object *),shared,valid,(uintptr_t)r!=before,pc);
  return r;
}
__attribute__((noinline)) LEAN_EXPORT lean_obj_res pp_array_fset(lean_obj_arg a, b_lean_obj_arg i, lean_obj_arg v) {
  if (!atomic_load_explicit(&active,memory_order_relaxed)) return lean_array_fset(a,i,v);
  size_t size=lean_array_size(a), cap=lean_array_capacity(a);
  unsigned shared=!lean_is_exclusive(a), valid=(lean_is_scalar(i) && lean_unbox(i) < size);
  uintptr_t before=(uintptr_t)a;
  uintptr_t pc=PP_CALLER();
  lean_obj_res r=lean_array_fset(a,i,v);
  pp_note(PP_OBJECT,PP_FSET,size,cap,lean_array_capacity(r),sizeof(lean_object *),shared,valid,(uintptr_t)r!=before,pc);
  return r;
}
__attribute__((noinline)) LEAN_EXPORT lean_obj_res pp_array_push(lean_obj_arg a, lean_obj_arg v) {
  if (!atomic_load_explicit(&active,memory_order_relaxed)) return lean_array_push(a,v);
  size_t size=lean_array_size(a), cap=lean_array_capacity(a);
  unsigned shared=!lean_is_exclusive(a), valid=(1);
  uintptr_t before=(uintptr_t)a;
  uintptr_t pc=PP_CALLER();
  lean_obj_res r=lean_array_push(a,v);
  pp_note(PP_OBJECT,PP_PUSH,size,cap,lean_array_capacity(r),sizeof(lean_object *),shared,valid,(uintptr_t)r!=before,pc);
  return r;
}
__attribute__((noinline)) LEAN_EXPORT lean_obj_res pp_byte_array_set(lean_obj_arg a, b_lean_obj_arg i, uint8_t v) {
  if (!atomic_load_explicit(&active,memory_order_relaxed)) return lean_byte_array_set(a,i,v);
  size_t size=lean_sarray_size(a), cap=lean_sarray_capacity(a);
  unsigned shared=!lean_is_exclusive(a), valid=(lean_is_scalar(i) && lean_unbox(i) < size);
  uintptr_t before=(uintptr_t)a;
  uintptr_t pc=PP_CALLER();
  lean_obj_res r=lean_byte_array_set(a,i,v);
  pp_note(PP_BYTE,PP_SET,size,cap,lean_sarray_capacity(r),1,shared,valid,(uintptr_t)r!=before,pc);
  return r;
}
__attribute__((noinline)) LEAN_EXPORT lean_obj_res pp_byte_array_uset(lean_obj_arg a, size_t i, uint8_t v) {
  if (!atomic_load_explicit(&active,memory_order_relaxed)) return lean_byte_array_uset(a,i,v);
  size_t size=lean_sarray_size(a), cap=lean_sarray_capacity(a);
  unsigned shared=!lean_is_exclusive(a), valid=(i < size);
  uintptr_t before=(uintptr_t)a;
  uintptr_t pc=PP_CALLER();
  lean_obj_res r=lean_byte_array_uset(a,i,v);
  pp_note(PP_BYTE,PP_USET,size,cap,lean_sarray_capacity(r),1,shared,valid,(uintptr_t)r!=before,pc);
  return r;
}
__attribute__((noinline)) LEAN_EXPORT lean_obj_res pp_byte_array_fset(lean_obj_arg a, b_lean_obj_arg i, uint8_t v) {
  if (!atomic_load_explicit(&active,memory_order_relaxed)) return lean_byte_array_fset(a,i,v);
  size_t size=lean_sarray_size(a), cap=lean_sarray_capacity(a);
  unsigned shared=!lean_is_exclusive(a), valid=(lean_is_scalar(i) && lean_unbox(i) < size);
  uintptr_t before=(uintptr_t)a;
  uintptr_t pc=PP_CALLER();
  lean_obj_res r=lean_byte_array_fset(a,i,v);
  pp_note(PP_BYTE,PP_FSET,size,cap,lean_sarray_capacity(r),1,shared,valid,(uintptr_t)r!=before,pc);
  return r;
}
__attribute__((noinline)) LEAN_EXPORT lean_obj_res pp_byte_array_push(lean_obj_arg a, uint8_t v) {
  if (!atomic_load_explicit(&active,memory_order_relaxed)) return lean_byte_array_push(a,v);
  size_t size=lean_sarray_size(a), cap=lean_sarray_capacity(a);
  unsigned shared=!lean_is_exclusive(a), valid=(1);
  uintptr_t before=(uintptr_t)a;
  uintptr_t pc=PP_CALLER();
  lean_obj_res r=lean_byte_array_push(a,v);
  pp_note(PP_BYTE,PP_PUSH,size,cap,lean_sarray_capacity(r),1,shared,valid,(uintptr_t)r!=before,pc);
  return r;
}
__attribute__((noinline)) LEAN_EXPORT lean_obj_res pp_float_array_set(lean_obj_arg a, b_lean_obj_arg i, double v) {
  if (!atomic_load_explicit(&active,memory_order_relaxed)) return lean_float_array_set(a,i,v);
  size_t size=lean_sarray_size(a), cap=lean_sarray_capacity(a);
  unsigned shared=!lean_is_exclusive(a), valid=(lean_is_scalar(i) && lean_unbox(i) < size);
  uintptr_t before=(uintptr_t)a;
  uintptr_t pc=PP_CALLER();
  lean_obj_res r=lean_float_array_set(a,i,v);
  pp_note(PP_FLOAT,PP_SET,size,cap,lean_sarray_capacity(r),sizeof(double),shared,valid,(uintptr_t)r!=before,pc);
  return r;
}
__attribute__((noinline)) LEAN_EXPORT lean_obj_res pp_float_array_uset(lean_obj_arg a, size_t i, double v) {
  if (!atomic_load_explicit(&active,memory_order_relaxed)) return lean_float_array_uset(a,i,v);
  size_t size=lean_sarray_size(a), cap=lean_sarray_capacity(a);
  unsigned shared=!lean_is_exclusive(a), valid=(i < size);
  uintptr_t before=(uintptr_t)a;
  uintptr_t pc=PP_CALLER();
  lean_obj_res r=lean_float_array_uset(a,i,v);
  pp_note(PP_FLOAT,PP_USET,size,cap,lean_sarray_capacity(r),sizeof(double),shared,valid,(uintptr_t)r!=before,pc);
  return r;
}
__attribute__((noinline)) LEAN_EXPORT lean_obj_res pp_float_array_fset(lean_obj_arg a, b_lean_obj_arg i, double v) {
  if (!atomic_load_explicit(&active,memory_order_relaxed)) return lean_float_array_fset(a,i,v);
  size_t size=lean_sarray_size(a), cap=lean_sarray_capacity(a);
  unsigned shared=!lean_is_exclusive(a), valid=(lean_is_scalar(i) && lean_unbox(i) < size);
  uintptr_t before=(uintptr_t)a;
  uintptr_t pc=PP_CALLER();
  lean_obj_res r=lean_float_array_fset(a,i,v);
  pp_note(PP_FLOAT,PP_FSET,size,cap,lean_sarray_capacity(r),sizeof(double),shared,valid,(uintptr_t)r!=before,pc);
  return r;
}
__attribute__((noinline)) LEAN_EXPORT lean_obj_res pp_float_array_push(lean_obj_arg a, double v) {
  if (!atomic_load_explicit(&active,memory_order_relaxed)) return lean_float_array_push(a,v);
  size_t size=lean_sarray_size(a), cap=lean_sarray_capacity(a);
  unsigned shared=!lean_is_exclusive(a), valid=(1);
  uintptr_t before=(uintptr_t)a;
  uintptr_t pc=PP_CALLER();
  lean_obj_res r=lean_float_array_push(a,v);
  pp_note(PP_FLOAT,PP_PUSH,size,cap,lean_sarray_capacity(r),sizeof(double),shared,valid,(uintptr_t)r!=before,pc);
  return r;
}
