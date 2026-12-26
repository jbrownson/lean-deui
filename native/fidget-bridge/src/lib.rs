//! Example C ABI for an immutable Fidget program. Only IO consumers should
//! invoke this native boundary; the pure Lean term/graph stays independent.
//! Caller must supply valid non-overlapping buffers and keep the handle alive.
#[allow(dead_code)]
mod tape;
use fidget_core::{shape::EzShape, types::Interval, vm::VmShape};
use fidget_raster::voxel::{self,EvalConfig,RenderConfig,RenderSize};
use nalgebra::{Matrix4,Rotation3};
use std::{panic::{catch_unwind,AssertUnwindSafe},slice};
use tape::Tape;

pub struct Compiled{shape:VmShape}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn gs_compile(src:*const u8,n:usize)->*mut Compiled {
    if src.is_null()||n==0||n>16_000_000{return std::ptr::null_mut()}
    catch_unwind(||{
        let raw=unsafe{slice::from_raw_parts(src,n)};
        let s=std::str::from_utf8(raw).ok()?;
        let tape=Tape::parse(s);
        let (ctx,root)=tape.lower();
        let shape=VmShape::new(&ctx,root).ok()?;
        Some(Box::into_raw(Box::new(Compiled{shape})))
    }).ok().flatten().unwrap_or(std::ptr::null_mut())
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn gs_free(handle:*mut Compiled) {
    if !handle.is_null() {drop(unsafe{Box::from_raw(handle)})}
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn gs_eval(handle:*const Compiled,x:*const f32,y:*const f32,z:*const f32,
                                 out:*mut f32,n:usize)->i32 {
    if handle.is_null()||x.is_null()||y.is_null()||z.is_null()||out.is_null()||n>100_000_000{return -1}
    catch_unwind(AssertUnwindSafe(||{
        let h=unsafe{&*handle};let x=unsafe{slice::from_raw_parts(x,n)};let y=unsafe{slice::from_raw_parts(y,n)};let z=unsafe{slice::from_raw_parts(z,n)};let out=unsafe{slice::from_raw_parts_mut(out,n)};
        let tape=h.shape.ez_float_slice_tape();let mut eval=VmShape::new_float_slice_eval();
        for (((x,y),z),out) in x.chunks(4096).zip(y.chunks(4096)).zip(z.chunks(4096)).zip(out.chunks_mut(4096)){
            match eval.eval(&tape,x,y,z){Ok(vals)=>out.copy_from_slice(vals),Err(_)=>return -2}
        }
        0
    })).unwrap_or(-3)
}
// bounds array: [xmin,xmax,ymin,ymax,zmin,zmax]. result [lower,upper].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn gs_interval(handle:*const Compiled,bounds:*const f32,out:*mut f32)->i32{
    if handle.is_null()||bounds.is_null()||out.is_null(){return -1}
    catch_unwind(AssertUnwindSafe(||{
        let h=unsafe{&*handle};let b=unsafe{slice::from_raw_parts(bounds,6)};
        if !b.iter().all(|f|f.is_finite())||![0,2,4].iter().all(|i|b[*i]<=b[*i+1]){return -4}
        let t=h.shape.ez_interval_tape();let mut eval=VmShape::new_interval_eval();
        let (v,_)=match eval.eval(&t,Interval::new(b[0],b[1]),Interval::new(b[2],b[3]),Interval::new(b[4],b[5])){Ok(x)=>x,Err(_)=>return -2};
        let o=unsafe{slice::from_raw_parts_mut(out,2)};o[0]=v.lower();o[1]=v.upper();
        0
    })).unwrap_or(-3)
}
// RGBA8 renderer; world scale sets normalized [-1,1] cube's extent.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn gs_render(handle:*const Compiled,size:u32,scale:f32,az:f32,el:f32,
                                   rgb:u32,out:*mut u8,n:usize)->i32 {
    if handle.is_null()||out.is_null()||size<8||size>2048||!scale.is_finite()||scale<=0.||!az.is_finite()||!el.is_finite()||n != size as usize * size as usize * 4 {return -1}
    catch_unwind(AssertUnwindSafe(||{
        let h=unsafe{&*handle};let o=unsafe{slice::from_raw_parts_mut(out,n)};
        let rot=Rotation3::from_euler_angles(el,0.1,az);
        let config=RenderConfig{image_size:RenderSize::from(size),world_to_model:rot.to_homogeneous()*Matrix4::new_scaling(scale)};
        let bound=match h.shape.clone().try_into(){Ok(b)=>b,Err(_)=>return -2};
        let img=match voxel::render(bound,&config,&EvalConfig::default()){Some(i)=>i,None=>return -2};
        let base=[((rgb>>16)&255) as f32,((rgb>>8)&255) as f32,(rgb&255)as f32];
        for (p,out) in img.iter().zip(o.chunks_exact_mut(4)){
            if p.depth==0{out.copy_from_slice(&[18,27,35,255]);continue}
            let [x,y,z]=p.normal;let d=(x*x+y*y+z*z).sqrt().max(1e-8);
            let s=(0.22+0.78*((x*0.35-y*0.45+z*0.83)/d).max(0.)).min(1.);
            out.copy_from_slice(&[(s*base[0]) as u8,(s*base[1]) as u8,(s*base[2]) as u8,255]);
        }
        0
    })).unwrap_or(-3)
}
