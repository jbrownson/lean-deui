use super::{tape::Tape,gs_compile,gs_render,gs_free};
use fidget_core::vm::VmShape;
use fidget_raster::voxel::{self,RenderConfig,EvalConfig,RenderSize};
use nalgebra::{Matrix4,Rotation3};
use wasm_bindgen::prelude::*;

fn err(s:&str)->JsValue{JsValue::from_str(s)}
fn validate(graph:&str,n:u32,scale:f64,rgb:u32)->Result<(),JsValue>{
    if graph.is_empty()||graph.len()>1_000_000||!(8..=1024).contains(&n)
        ||!scale.is_finite()||scale<=0.||scale>1_000_000.||rgb>0xffffff{
        return Err(err("invalid analytic preview bounds"))
    }
    let mut lines=graph.lines();
    if lines.next()!=Some("FIELD1"){return Err(err("FIELD1 header"))}
    let mut count=0usize;let mut root=false;
    for line in lines{
        if root{return Err(err("trailing FIELD1 instructions"))}
        let mut w=line.split_whitespace();
        let op=w.next().ok_or_else(||err("empty instruction"))?;
        let a=w.next().and_then(|v|v.parse::<u64>().ok()).ok_or_else(||err("invalid operand"))?;
        let index=|a:u64|usize::try_from(a).ok().is_some_and(|i|i<count);
        match op{
            "coord"=>{if a>=3{return Err(err("invalid axis"))}},
            "const"=>{if !(f64::from_bits(a) as f32).is_finite(){return Err(err("nonrepresentable f32 literal"))}},
            "abs"|"cos"|"neg"|"square"=>{if !index(a){return Err(err("invalid unary argument"))}},
            "add"|"sub"|"mul"|"div"|"min"|"max"=>{
                let b=w.next().and_then(|v|v.parse::<u64>().ok()).ok_or_else(||err("invalid second operand"))?;
                if !index(a)||!index(b){return Err(err("invalid binary argument"))}
            },
            "root"=>{if !index(a){return Err(err("invalid root"))}root=true;},
            _=>return Err(err("invalid FIELD1 opcode")),
        };
        if w.next().is_some(){return Err(err("extra argument"))}
        if !root{count+=1;if count>65536{return Err(err("graph op limit"))}}
    }
    if !root{return Err(err("missing root"))}Ok(())
}
struct Cached{graph:String,n:u32,scale_bits:u64,img:voxel::Image}
#[wasm_bindgen]
pub struct BrowserPreview{cached:Option<Cached>,hit:bool}
#[wasm_bindgen]
impl BrowserPreview{
    #[wasm_bindgen(constructor)]
    pub fn new()->Self{Self{cached:None,hit:false}}
    pub fn cache_hit(&self)->bool{self.hit}
    pub fn render(&mut self,graph:&str,n:u32,scale:f64,rgb:u32)->Result<Box<[u8]>,JsValue>{
        validate(graph,n,scale,rgb)?;
        self.hit=self.cached.as_ref().is_some_and(|c|c.graph==graph&&c.n==n&&c.scale_bits==scale.to_bits());
        if !self.hit{
            self.cached=None;
            let tape=Tape::parse(graph);let (ctx,root)=tape.lower();
            let shape=VmShape::new(&ctx,root).map_err(|_|err("Fidget compile failed"))?;
            let bound=shape.try_into().map_err(|_|err("invalid Fidget bindings"))?;
            let config=RenderConfig{image_size:RenderSize::from(n),
                world_to_model:Rotation3::from_euler_angles(0.65,0.1,0.83).to_homogeneous()*Matrix4::new_scaling(scale as f32)};
            let e=EvalConfig{threads:None,..EvalConfig::default()};
            let img=voxel::render(bound,&config,&e).ok_or_else(||err("Fidget raster failed"))?;
            self.cached=Some(Cached{graph:graph.to_owned(),n,scale_bits:scale.to_bits(),img});
        }
        let base=[((rgb>>16)&255) as f32,((rgb>>8)&255) as f32,(rgb&255) as f32];
        let mut out=Vec::with_capacity(n as usize*n as usize*4);
        for p in self.cached.as_ref().unwrap().img.iter(){
            if p.depth==0{out.extend_from_slice(&[18,27,35,255]);continue}
            let [x,y,z]=p.normal;let d=(x*x+y*y+z*z).sqrt().max(1e-8);
            let s=(0.22+0.78*((x*0.35-y*0.45+z*0.83)/d).max(0.)).min(1.);
            out.extend_from_slice(&[(s*base[0]) as u8,(s*base[1]) as u8,(s*base[2]) as u8,255]);
        }
        if out.len()!=n as usize*n as usize*4{return Err(err("unexpected Fidget result size"))}
        Ok(out.into_boxed_slice())
    }
    pub fn reference(&self,graph:&str,n:u32,scale:f64,rgb:u32)->Result<Box<[u8]>,JsValue>{
        validate(graph,n,scale,rgb)?;
        let h=unsafe{gs_compile(graph.as_ptr(),graph.len())};
        if h.is_null(){return Err(err("reference Fidget compile failed"))}
        let mut out=vec![0;n as usize*n as usize*4];
        let code=unsafe{gs_render(h,n,scale as f32,0.83,0.65,rgb,out.as_mut_ptr(),out.len())};
        unsafe{gs_free(h)};
        if code!=0{return Err(err("reference Fidget render failed"))}
        Ok(out.into_boxed_slice())
    }
}
