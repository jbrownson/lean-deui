import ctypes as C, pathlib, time
import numpy as np
from PIL import Image
P=pathlib.Path(__file__).resolve().parent
L=C.CDLL(str(P/"cargo-target/release/libgeometry_spike.so"))
L.gs_compile.argtypes=[C.c_void_p,C.c_size_t];L.gs_compile.restype=C.c_void_p
L.gs_free.argtypes=[C.c_void_p]
L.gs_eval.argtypes=[C.c_void_p]*5+[C.c_size_t];L.gs_eval.restype=C.c_int
L.gs_interval.argtypes=[C.c_void_p]*3;L.gs_interval.restype=C.c_int
L.gs_render.argtypes=[C.c_void_p,C.c_uint32]+[C.c_float]*3+[C.c_uint32,C.c_void_p,C.c_size_t];L.gs_render.restype=C.c_int
rng=np.random.default_rng(9713)
for d in (0,5,8,16):
    raw=(P/f"target-{d}.field").read_bytes()
    start=time.perf_counter();h=L.gs_compile(C.c_char_p(raw),len(raw));compile_ms=(time.perf_counter()-start)*1e3
    assert h
    xyz=rng.uniform(-17,17,(3,10000)).astype(np.float32);out=np.empty(10000,np.float32)
    assert L.gs_eval(h,*[i.ctypes.data for i in xyz],out.ctypes.data,len(out))==0
    b=np.array([-17,17]*3,np.float32);v=np.empty(2,np.float32)
    assert L.gs_interval(h,b.ctypes.data,v.ctypes.data)==0
    assert np.all((out>=v[0]-1e-5)&(out<=v[1]+1e-5))
    pts=np.array([[0,13.5],[0,13.5],[11.65 if d else 12,13.5]],np.float32);vs=np.empty(2,np.float32)
    assert L.gs_eval(h,*[i.ctypes.data for i in pts],vs.ctypes.data,2)==0 and np.max(np.abs(vs))<1e-5
    a=np.empty((512,512,4),np.uint8);start=time.perf_counter()
    assert L.gs_render(h,512,24,.83,.65,0xbed2e2,a.ctypes.data,a.nbytes)==0
    render_ms=(time.perf_counter()-start)*1e3
    benchmark=np.asarray(Image.open(P/f"fidget-{d}.ppm"))
    assert np.array_equal(a[:,:,:3],benchmark), "FFI raster differs from direct raster"
    Image.fromarray(a).save(P/f"ffi-{d}.png")
    L.gs_free(h)
    print(f"density={d}, C ABI compile {compile_ms:.3f} ms, render {render_ms:.3f} ms, interval {v}, 10k samples bounded, center+corner roots, exact direct raster pixels")
