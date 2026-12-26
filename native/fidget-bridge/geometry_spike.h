#ifndef GEOMETRY_SPIKE_H
#define GEOMETRY_SPIKE_H
#include <stdint.h>
#include <stddef.h>
typedef struct Compiled Compiled;
Compiled* gs_compile(const uint8_t* utf8, size_t bytes);
void gs_free(Compiled*);
int32_t gs_eval(const Compiled*, const float* x,const float* y,const float* z,float* out,size_t n);
int32_t gs_interval(const Compiled*, const float bounds[6],float out[2]);
int32_t gs_render(const Compiled*,uint32_t size,float scale,float azimuth,float elevation,uint32_t rgb,uint8_t* rgba,size_t nbytes);
#endif
