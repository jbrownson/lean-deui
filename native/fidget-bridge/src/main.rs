//! Fidget vs a minimal scalar / bulk tape and interval octree.
//! The input is emitted from the pure Lean generic field in FieldExpr.lean.
use fidget_core::{
    shape::{EzShape, ShapeBulkEval, ShapeTracingEval, ShapeTape},
    types::Interval,
    vm::{GenericVmTape, VmShape, VmIntervalEval, VmFloatSliceEval},
};
use fidget_raster::voxel::{self, RenderConfig, EvalConfig, RenderSize};
use nalgebra::{Matrix4, Rotation3};
use std::{env, fs, io::Write, time::{Duration, Instant}};

mod tape;
use tape::Tape;
fn grid(i:usize,n:usize)->f32{-17.0+(i as f32+0.5)*(34.0/n as f32)}
fn coords(n:usize)->(Vec<f32>,Vec<f32>,Vec<f32>) {
    let mut x=Vec::with_capacity(n*n*n);let mut y=x.clone();let mut z=x.clone();
    for k in 0..n {for j in 0..n {for i in 0..n{x.push(grid(i,n));y.push(grid(j,n));z.push(grid(k,n));}}}
    (x,y,z)
}
fn measure(mut f:impl FnMut()->Vec<f32>)->(Vec<f32>,Duration) {
    let mut best=Duration::MAX;let mut ret=vec![];
    for _ in 0..3 {let t=Instant::now();let a=f();let elapsed=t.elapsed();
        if elapsed<best {best=elapsed;ret=a}
    }
    (ret,best)
}
fn report(name:&str, result:&[f32], baseline:&[f32], time:Duration) {
    let errors=result.iter().zip(baseline).map(|(a,b)|(a-b).abs());
    let max_err=errors.fold(0.0,f32::max);
    let sign_errors=result.iter().zip(baseline).filter(|(a,b)| (**a<0.) != (**b<0.)).count();
    let far_sign=result.iter().zip(baseline).filter(|(a,b)| ((**a<0.)!=(**b<0.))&&a.abs().max(b.abs())>0.00005).count();
    println!("  {name:20} {:8.3} ms {:8.2} M samples/s | inside={} | max abs error {:.8}, sign mismatches {} (away from 5e-5: {})",
        time.as_secs_f64()*1e3,result.len() as f64/time.as_secs_f64()/1e6,result.iter().filter(|a|**a<0.).count(),max_err,sign_errors,far_sign);
    assert_eq!(far_sign,0); assert!(max_err<0.0001);
}
// A handwritten static reference with symmetry; this is a ceiling for one
// particular known shape, not an implementation strategy for arbitrary terms.
#[inline(always)]
fn specialized(x:f32,y:f32,z:f32,density:u32)->f32 {
    let tape=|u:f32| (1.0-(u/12.)*(u/12.)).max(0.);
    let (qx,qy,qz)=(tape(x),tape(y),tape(z));
    let pitch=24./(density.max(1) as f32);
    let wave=|t:f32|{let a=(1.0+(std::f32::consts::TAU*t/pitch).cos())/2.; let b=a*a; b*b};
    let recess=|u:f32,v:f32|{if density==0{3.0}else{3.0+0.35*wave(u+v).max(wave(u-v))}};
    let fx=x.abs()-15.+qy*qz*recess(y,z);
    let fy=y.abs()-15.+qz*qx*recess(z,x);
    let fz=z.abs()-15.+qx*qy*recess(x,y);
    fx.max(fy).max(fz).max((x.abs()+y.abs()-27.).max((y.abs()+z.abs()-27.).max(z.abs()+x.abs()-27.)))
}
#[derive(Default,Debug)]
struct Stats { intervals:usize, inside:usize, outside:usize, points:usize, specialized:usize }
type IE = ShapeTracingEval<VmIntervalEval<{u8::MAX as usize}>>;
type BE = ShapeBulkEval<VmFloatSliceEval<{u8::MAX as usize}>>;
fn adaptive(n:usize, shape:&VmShape, specialize:bool)->(Vec<u8>,Stats,Duration) {
    let mut out=vec![0_u8;n*n*n];let mut stats=Stats::default();
    let mut ie=VmShape::new_interval_eval(); let mut be=VmShape::new_float_slice_eval();
    let t=Instant::now();
    walk(shape,&shape.ez_interval_tape(),&shape.ez_float_slice_tape(),[0,0,0],n,n,&mut out,&mut stats,&mut ie,&mut be,specialize);
    (out,stats,t.elapsed())
}
#[allow(clippy::too_many_arguments)]
fn walk(shape:&VmShape,it:&ShapeTape<GenericVmTape<{u8::MAX as usize}>>,bt:&ShapeTape<GenericVmTape<{u8::MAX as usize}>>,
        at:[usize;3],n:usize,full_n:usize,out:&mut[u8],st:&mut Stats,ie:&mut IE,be:&mut BE,specialize:bool) {
    let bound=|i| Interval::new(grid(at[i],full_n),grid(at[i]+n-1,full_n));
    st.intervals+=1;
    let (v,trace)=ie.eval(it,bound(0),bound(1),bound(2)).unwrap();
    if v.upper()< -1e-5 {
        st.inside+=n*n*n;
        for k in at[2]..at[2]+n {for j in at[1]..at[1]+n {
            let begin=(k*full_n+j)*full_n+at[0];out[begin..begin+n].fill(1);
        }}
        return
    } else if v.lower()>1e-5 {st.outside+=n*n*n;return}
    if n<=4 {
        let mut x=vec![];let mut y=vec![];let mut z=vec![];
        for k in at[2]..at[2]+n {for j in at[1]..at[1]+n {for i in at[0]..at[0]+n {
            x.push(grid(i,full_n));y.push(grid(j,full_n));z.push(grid(k,full_n));
        }}}
        let vals=be.eval(bt,&x,&y,&z).unwrap();st.points+=vals.len();
        let mut idx=0;for k in at[2]..at[2]+n {for j in at[1]..at[1]+n {for i in at[0]..at[0]+n {
            out[(k*full_n+j)*full_n+i]=(vals[idx]<0.) as u8;idx+=1;
        }}}
        return
    }
    // Specialization is local to the interval that established branch dominance.
    // Reuse the simplified shape and both tapes only within its descendants.
    let simplified=if specialize && n>=16 {trace.and_then(|tr|shape.ez_simplify(tr).ok()).filter(|s|s.size()+6<shape.size())} else {None};
    let children=n/2;
    let mut doit=|s:&VmShape,i:&ShapeTape<GenericVmTape<{u8::MAX as usize}>>,b:&ShapeTape<GenericVmTape<{u8::MAX as usize}>>| {
        for z in [0,children] {for y in [0,children] {for x in [0,children] {
            walk(s,i,b,[at[0]+x,at[1]+y,at[2]+z],children,full_n,out,st,ie,be,specialize);
        }}}
    };
    if let Some(s)=simplified {
        // Increment before closure borrows st in next version (separate helper).
        let i=s.ez_interval_tape(); let b=s.ez_float_slice_tape();doit(&s,&i,&b);
        st.specialized+=1;
    } else {doit(shape,it,bt)}
}
fn raster(shape:&VmShape,size:u32, threaded:bool)->(voxel::Image,Duration) {
    let rot=Rotation3::from_euler_angles(0.65,0.1,0.83);
    let config=RenderConfig {image_size:RenderSize::from(size),world_to_model:rot.to_homogeneous()*Matrix4::new_scaling(24.0)};
    let mut settings=EvalConfig::default();
    if !threaded {settings.threads=None;}
    let start=Instant::now();let img=voxel::render(shape.clone().try_into().unwrap(),&config,&settings).unwrap();
    (img,start.elapsed())
}
fn write_ppm(path:&str,img:&voxel::Image,size:u32) {
    let mut f=fs::File::create(path).unwrap();write!(f,"P6\n{size} {size}\n255\n").unwrap();
    for p in img.iter() {
        let rgb=if p.depth==0 {[18,27,35]} else {
            let [x,y,z]=p.normal;let d=(x*x+y*y+z*z).sqrt().max(1e-8);
            let s=(0.22+0.78*((x*0.35-y*0.45+z*0.83)/d).max(0.)) .min(1.);
            [(s*190.) as u8,(s*210.) as u8,(s*226.) as u8]
        };f.write_all(&rgb).unwrap();
    }
}
fn main(){
    let n:usize=env::args().nth(1).unwrap_or("128".into()).parse().unwrap();assert!(n.is_power_of_two()&&n>=8);
    let densities:Vec<u32>=env::args().skip(2).map(|s|s.parse().unwrap()).collect();
    let densities=if densities.is_empty(){vec![0,5,8,16]}else{densities};
    let (x,y,z)=coords(n);
    for d in densities {
        println!("density {d} grid {n}^3 ({})",x.len());
        let t=Tape::read(&format!("target-{d}.field"));let start=Instant::now();let (ctx,root)=t.lower();
        let shape=VmShape::new(&ctx,root).unwrap();
        println!("  lean DAG {}, Fidget context {}, VM ops {}, VM slots {}, lower+compile {:.3} ms",t.len(),ctx.len(),shape.size(),shape.inner().data().slot_count(),start.elapsed().as_secs_f64()*1e3);
        let (base,tm)=measure(||{let mut tmp=vec![0.;t.len()];x.iter().zip(&y).zip(&z).map(|((&x,&y),&z)|t.point([x,y,z],&mut tmp)).collect()});
        report("naive point tape",&base,&base,tm);
        let (direct,tm)=measure(||x.iter().zip(&y).zip(&z).map(|((&x,&y),&z)|specialized(x,y,z,d)).collect());
        report("static direct",&direct,&base,tm);
        let (bulk,tm)=measure(||{let mut out=Vec::with_capacity(x.len());let mut tmp=vec![];for ((x,y),z) in x.chunks(4096).zip(y.chunks(4096)).zip(z.chunks(4096)){t.bulk(x,y,z,&mut tmp,&mut out)}out});
        report("naive bulk tape",&bulk,&base,tm);
        let pt=shape.ez_point_tape();
        let (point,tm)=measure(||{let mut eval=VmShape::new_point_eval();x.iter().zip(&y).zip(&z).map(|((&x,&y),&z)|eval.eval(&pt,x,y,z).unwrap().0).collect()});
        report("Fidget VM point",&point,&base,tm);
        let bt=shape.ez_float_slice_tape();
        let (bulk,tm)=measure(||{let mut out=Vec::with_capacity(x.len());let mut eval=VmShape::new_float_slice_eval();for ((x,y),z) in x.chunks(4096).zip(y.chunks(4096)).zip(z.chunks(4096)){out.extend_from_slice(eval.eval(&bt,x,y,z).unwrap())}out});
        report("Fidget VM bulk",&bulk,&base,tm);
        for mode in [false,true] {
            let (out,stats,t)=adaptive(n,&shape,mode);
            let mismatches=out.iter().zip(&bulk).filter(|(a,b)|(**a!=0)!=(**b<0.)).count();
            println!("  adaptive {} {:8.3} ms {:?}; occupancy mismatches {}",if mode{"specialized"}else{"plain"},t.as_secs_f64()*1e3,stats,mismatches);
            assert_eq!(mismatches,0,"interval-pruned occupancy disagrees with dense Fidget");
            assert_eq!(stats.inside+stats.outside+stats.points,x.len());
        }
        for res in [256,512] {
            let (image,t)=raster(&shape,res,false);
            println!("  Fidget raster {res}^3 serial {:.3} ms, hits {}",t.as_secs_f64()*1e3,image.iter().filter(|p|p.depth>0).count());
            let (parallel,tm)=raster(&shape,res,true);
            assert!(image.iter().eq(parallel.iter()));
            println!("  Fidget raster {res}^3 parallel {:.3} ms, identical pixels",tm.as_secs_f64()*1e3);
            if res==512{write_ppm(&format!("fidget-{d}.ppm"),&image,res)}
        }
    }
}
