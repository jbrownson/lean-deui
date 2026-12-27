use fidget_core::{
    Context, context::Node,
    shape::{EzShape,ShapeTape,ShapeBulkEval,ShapeTracingEval,ShapeVars},
    vm::{GenericVmTape,VmShape,VmFloatSliceEval,VmPointEval},
    var::{Var,VarIndex},
};
use fidget_raster::voxel::{self,RenderConfig,RenderSize,EvalConfig};
use nalgebra::{Matrix4,Rotation3};
use std::{collections::HashSet,fmt::Write as _,mem::size_of};

type Res<T> = Result<T,String>;
type Tape = ShapeTape<GenericVmTape<{u8::MAX as usize}>>;
type Bulk = ShapeBulkEval<VmFloatSliceEval<{u8::MAX as usize}>>;
type Point = ShapeTracingEval<VmPointEval<{u8::MAX as usize}>>;

#[derive(Clone,Copy,Debug,PartialEq,Eq)]
enum Op {
    Axis(usize), Const(u64),
    Abs(usize), Cos(usize), Neg(usize), Square(usize),
    Add(usize,usize), Sub(usize,usize), Mul(usize,usize), Div(usize,usize),
    Max(usize,usize), Min(usize,usize),
}
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
enum KeyOp { Static(Op), Dynamic }
#[derive(Clone,Debug,PartialEq,Eq)]
struct Key { ops:Vec<KeyOp>, root:usize }
#[derive(Clone,Debug,PartialEq,Eq)]
struct Graph { ops:Vec<Op>, root:usize }

fn narrow(bits:u64)->Res<f32> {
    let x=f64::from_bits(bits) as f32;
    if x.is_finite(){Ok(x)}else{Err("nonfinite or unrepresentable constant".into())}
}
impl Graph {
    fn parse(text:&str)->Res<Self>{
        if text.len()>1_000_000{return Err("FIELD1 byte limit".into())}
        let mut lines=text.lines();
        if lines.next()!=Some("FIELD1"){return Err("FIELD1 header".into())}
        let mut ops=Vec::new(); let mut root=None;
        for line in lines {
            if root.is_some(){return Err("trailing FIELD1 instruction".into())}
            let mut w=line.split_whitespace();
            let name=w.next().ok_or("empty FIELD1 instruction")?;
            let a=w.next().ok_or("missing argument")?.parse::<u64>().map_err(|_|"invalid argument")?;
            let i=|| ->Res<usize> {usize::try_from(a).ok().filter(|i|*i<ops.len()).ok_or("invalid backward index".into())};
            let j=|w:&mut std::str::SplitWhitespace<'_>| ->Res<usize> {
                w.next().and_then(|s|s.parse::<usize>().ok()).filter(|j|*j<ops.len()).ok_or("invalid second index".into())
            };
            let op=match name{
                "root"=>{root=Some(i()?);if w.next().is_some(){return Err("extra root argument".into())}continue},
                "coord" if a<3=>Op::Axis(a as usize),
                "const"=>{narrow(a)?;Op::Const(a)},
                "abs"=>Op::Abs(i()?), "cos"=>Op::Cos(i()?), "neg"=>Op::Neg(i()?), "square"=>Op::Square(i()?),
                "add"=>Op::Add(i()?,j(&mut w)?), "sub"=>Op::Sub(i()?,j(&mut w)?),
                "mul"=>Op::Mul(i()?,j(&mut w)?), "div"=>Op::Div(i()?,j(&mut w)?),
                "max"=>Op::Max(i()?,j(&mut w)?), "min"=>Op::Min(i()?,j(&mut w)?),
                _=>return Err(format!("unknown or invalid op {name}")),
            };
            if w.next().is_some(){return Err("extra FIELD1 argument".into())}
            ops.push(op);
            if ops.len()>65_536{return Err("FIELD1 op limit".into())}
        }
        Ok(Self{ops,root:root.ok_or("missing root")?})
    }
    fn all(&self)->Vec<bool>{self.ops.iter().map(|o|matches!(o,Op::Const(_))).collect()}
    fn key(&self,mask:&[bool])->Key {
        assert_eq!(self.ops.len(),mask.len());
        Key{root:self.root,ops:self.ops.iter().zip(mask).map(|(&o,&d)|{
            if d{assert!(matches!(o,Op::Const(_)));KeyOp::Dynamic}else{KeyOp::Static(o)}
        }).collect()}
    }
    fn same_topology(&self,b:&Self)->bool{self.key(&self.all())==b.key(&b.all())}
    // Exact f64 bit-pattern changes at matching literal slots, no inferred source provenance.
    fn promote(&self,b:&Self,mask:&mut[bool]) {
        assert!(self.same_topology(b));
        for (k,(a,b)) in self.ops.iter().zip(&b.ops).enumerate(){
            if let (Op::Const(a),Op::Const(b))=(a,b){if a!=b{mask[k]=true}}
        }
    }
    fn lower(&self,mask:&[bool])->Res<(Context,Node,Vec<(usize,VarIndex)>)>{
        let mut c=Context::new();let mut ns:Vec<Node>=Vec::with_capacity(self.ops.len());
        let mut ids=HashSet::new();let mut slots=Vec::new();
        for (k,&op) in self.ops.iter().enumerate(){
            let n=match op{
                Op::Axis(0)=>c.x(),Op::Axis(1)=>c.y(),Op::Axis(2)=>c.z(),Op::Axis(_)=>unreachable!(),
                Op::Const(_) if mask[k]=>{
                    let v=Var::new();let id=v.index().ok_or("missing random var identity")?;
                    if !ids.insert(id){return Err("duplicate random var identity".into())}
                    slots.push((k,id));c.var(v)
                },
                Op::Const(bits)=>c.constant(narrow(bits)?),
                Op::Abs(i)=>c.abs(ns[i]).map_err(|e|format!("{e:?}"))?,
                Op::Cos(i)=>c.cos(ns[i]).map_err(|e|format!("{e:?}"))?,
                Op::Neg(i)=>c.neg(ns[i]).map_err(|e|format!("{e:?}"))?,
                Op::Square(i)=>c.square(ns[i]).map_err(|e|format!("{e:?}"))?,
                Op::Add(i,j)=>c.add(ns[i],ns[j]).map_err(|e|format!("{e:?}"))?,
                Op::Sub(i,j)=>c.sub(ns[i],ns[j]).map_err(|e|format!("{e:?}"))?,
                Op::Mul(i,j)=>c.mul(ns[i],ns[j]).map_err(|e|format!("{e:?}"))?,
                Op::Div(i,j)=>c.div(ns[i],ns[j]).map_err(|e|format!("{e:?}"))?,
                Op::Min(i,j)=>c.min(ns[i],ns[j]).map_err(|e|format!("{e:?}"))?,
                Op::Max(i,j)=>c.max(ns[i],ns[j]).map_err(|e|format!("{e:?}"))?,
            };ns.push(n)
        }
        let root=ns[self.root];Ok((c,root,slots))
    }
}
struct Program {
    key:Key, shape:VmShape, slots:Vec<(usize,VarIndex)>, bindings:ShapeVars<f32>,
    bt:Tape,pt:Tape,bulk:Bulk,point:Point,
}
impl Program {
    fn new(g:&Graph,mask:&[bool])->Res<Self>{
        let (c,r,slots)=g.lower(mask)?;
        let shape=VmShape::new(&c,r).map_err(|e|format!("{e:?}"))?;
        let bt=shape.ez_float_slice_tape();let pt=shape.ez_point_tape();
        Ok(Self{key:g.key(mask),shape,slots,bindings:ShapeVars::new(),bt,pt,
            bulk:VmShape::new_float_slice_eval(),point:VmShape::new_point_eval()})
    }
    fn bind(&mut self,g:&Graph)->Res<()>{
        for &(k,id) in &self.slots{
            let Op::Const(bits)=g.ops[k] else{return Err("bad dynamic literal slot".into())};
            self.bindings.insert(id,narrow(bits)?);
        }Ok(())
    }
    fn point(&mut self,c:&Coords,out:&mut Vec<f32>)->Res<()>{
        out.clear();out.reserve(c.x.len());
        for i in 0..c.x.len(){
            let (v,_)=self.point.eval_with_vars(&self.pt,c.x[i],c.y[i],c.z[i],&self.bindings)
                .map_err(|e|format!("{e:?}"))?;out.push(v);
        }Ok(())
    }
    fn bulk(&mut self,c:&Coords,out:&mut Vec<f32>)->Res<()>{
        out.clear();out.reserve(c.x.len());
        for ((x,y),z) in c.x.chunks(4096).zip(c.y.chunks(4096)).zip(c.z.chunks(4096)){
            let v=self.bulk.eval_with_vars(&self.bt,x,y,z,&self.bindings)
                .map_err(|e|format!("{e:?}"))?;out.extend_from_slice(v);
        }Ok(())
    }
    fn geometry(&self,scale:f32,res:u32)->Res<Vec<voxel::GeometryPixel>>{
        let rot=Rotation3::from_euler_angles(0.65,0.1,0.83);
        let cfg=RenderConfig{image_size:RenderSize::from(res),world_to_model:rot.to_homogeneous()*Matrix4::new_scaling(scale)};
        let bound=self.shape.bind(&self.bindings).map_err(|e|format!("{e:?}"))?;
        let ec=EvalConfig{threads:None,..EvalConfig::default()};
        let image=voxel::render(bound,&cfg,&ec).ok_or("render cancelled")?;
        Ok(image.iter().copied().collect())
    }
}
fn shade(img:&[voxel::GeometryPixel],rgb:u32)->Vec<u8>{
    let base=[((rgb>>16)&255)as f32,((rgb>>8)&255)as f32,(rgb&255)as f32];
    let mut out=Vec::with_capacity(img.len()*4);
    for p in img{
        if p.depth==0{out.extend_from_slice(&[18,27,35,255]);continue}
        let [x,y,z]=p.normal;let d=(x*x+y*y+z*z).sqrt().max(1e-8);
        let s=(0.22+0.78*((x*0.35-y*0.45+z*0.83)/d).max(0.)).min(1.);
        out.extend_from_slice(&[(s*base[0]) as u8,(s*base[1]) as u8,(s*base[2]) as u8,255]);
    }out
}

#[derive(Default)]
struct Coords { x:Vec<f32>,y:Vec<f32>,z:Vec<f32> }
impl Coords{
    fn push(&mut self,x:f32,y:f32,z:f32){self.x.push(x);self.y.push(y);self.z.push(z)}
}
fn dense_grid()->Coords{
    let mut c=Coords::default();
    for k in 0..32{for j in 0..32{for i in 0..32{
        c.push(-20.+(i as f32+0.5)*1.25,-20.+(j as f32+0.5)*1.25,-20.+(k as f32+0.5)*1.25)
    }}}c
}
struct Case {
    family:String,name:String,scale_bits:u64,rgb:u32,paths:usize,lean_ms:u64,
    field:String,coords:Coords,reference:Vec<f64>,
}
impl Case{fn scale(&self)->f32{f64::from_bits(self.scale_bits) as f32}}
fn read_cases(s:&str)->Res<Vec<Case>>{
    if s.len()>20_000_000{return Err("fixture byte limit".into())}
    let mut lines=s.lines();if lines.next()!=Some("STUDY1"){return Err("fixture header".into())}
    let mut cases=Vec::new();
    while let Some(line)=lines.next(){
        let w:Vec<_>=line.split_whitespace().collect();
        if w.len()!=7||w[0]!="CASE"{return Err(format!("invalid CASE header: {line}"))}
        let bits=w[3].parse::<u64>().map_err(|_|"invalid scale bits")?;
        let scale=narrow(bits)?;if scale<=0.{return Err("nonpositive scale".into())}
        let rgb=w[4].parse::<u32>().map_err(|_|"invalid rgb")?;
        if rgb>0xffffff{return Err("invalid rgb".into())}
        let paths=w[5].parse::<usize>().map_err(|_|"invalid path count")?;
        let lean_ms=w[6].parse::<u64>().map_err(|_|"invalid lean timing")?;
        let mut field=String::new();
        loop{
            let l=lines.next().ok_or("missing SAMPLES")?;
            if l=="SAMPLES"{break}
            field.push_str(l);field.push('\n');
        }
        let mut c=Coords::default();let mut reference=Vec::new();
        loop{
            let l=lines.next().ok_or("missing END")?;
            if l=="END"{break}
            let w:Vec<_>=l.split_whitespace().collect();if w.len()!=4{return Err("bad sample".into())}
            let v=|s:&str| ->Res<f32> {
                let f=s.parse::<f32>().map_err(|_|"bad coordinate")?;
                if f.is_finite(){Ok(f)}else{Err("bad coordinate".into())}
            };
            c.push(v(w[0])?,v(w[1])?,v(w[2])?);
            let f=f64::from_bits(w[3].parse::<u64>().map_err(|_|"bad reference bits")?);
            if !f.is_finite(){return Err("nonfinite f64 reference".into())}
            reference.push(f);
        }
        if reference.len()!=4913{return Err("unexpected reference grid count".into())}
        cases.push(Case{family:w[1].into(),name:w[2].into(),scale_bits:bits,rgb,paths,lean_ms,field,coords:c,reference});
    }
    if cases.len()!=17{return Err(format!("expected 17 authored cases, got {}",cases.len()))}
    // Real fixture relationships, not merely textual labels. Assert exact field and camera identity
    // for intended cache hits and distinct actual path counts when density changes.
    let find=|f:&str,n:&str|cases.iter().find(|c|c.family==f&&c.name==n).ok_or(format!("missing {f}/{n}"));
    let a=find("cube","base")?;let d=find("cube","density8")?;let m=find("cube","brass")?;let sz=find("cube","size36")?;
    let o=find("orb","base")?;let om=find("orb","brass")?;let of=find("orb","frequency072")?;
    let same=|a:&Case,b:&Case|a.field==b.field&&a.scale_bits==b.scale_bits;
    if !(same(a,d)&&a.rgb==d.rgb&&a.paths==18&&d.paths==30&&same(d,m)&&d.rgb!=m.rgb&&d.paths==m.paths
        &&sz.field!=a.field&&sz.scale_bits!=a.scale_bits&&same(o,om)&&o.rgb!=om.rgb&&of.field!=o.field&&of.scale_bits==o.scale_bits){
        return Err("authored fixture semantic identity regression".into())
    }
    Ok(cases)
}
#[derive(Clone,Copy,PartialEq,Eq,Debug)]
enum Mode{Fresh,All,Selective}
impl Mode{fn name(self)->&'static str{match self{Self::Fresh=>"fresh",Self::All=>"all",Self::Selective=>"selective"}}}
struct State {
    family:String, prior:Option<Graph>, mask:Vec<bool>, p:Option<Program>,
}
impl State{
    fn new()->Self{Self{family:String::new(),prior:None,mask:Vec::new(),p:None}}
    fn run(&mut self,mode:Mode,c:&Case,grid:&Coords,res:u32,now:&impl Fn()->f64)->Res<Trial>{
        let t=now();let graph=Graph::parse(&c.field)?;let parse_ms=now()-t;
        let t=now();
        if self.family!=c.family{
            self.family=c.family.clone();self.prior=None;self.mask.clear();self.p=None;
        }
        let same=self.prior.as_ref().is_some_and(|old|old.same_topology(&graph));
        match mode{
            Mode::Fresh=>self.mask=vec![false;graph.ops.len()],
            Mode::All=>self.mask=graph.all(),
            Mode::Selective=>{
                if !same{self.mask=vec![false;graph.ops.len()]}
                else{self.prior.as_ref().unwrap().promote(&graph,&mut self.mask)}
            }
        }
        let k=graph.key(&self.mask);
        let hit=mode!=Mode::Fresh&&self.p.as_ref().is_some_and(|p|p.key==k);
        let key_ms=now()-t;
        let t=now();
        if !hit{
            self.p=None; // drop old allocations before compiling replacement
            self.p=Some(Program::new(&graph,&self.mask)?);
        }
        let compile_ms=now()-t;
        let p=self.p.as_mut().unwrap();
        let t=now();p.bind(&graph)?;let bind_ms=now()-t;
        let mut point=Vec::new();let mut samples=Vec::new();let mut dense=Vec::new();
        let t=now();p.point(&c.coords,&mut point)?;let point_ms=now()-t;
        let t=now();p.bulk(&c.coords,&mut samples)?;let small_bulk_ms=now()-t;
        let t=now();p.bulk(grid,&mut dense)?;let bulk_ms=now()-t;
        let t=now();let geom=p.geometry(c.scale(),res)?;let raster_ms=now()-t;
        let t=now();let rgba=shade(&geom,c.rgb);let shade_ms=now()-t;
        let n=graph.ops.len();self.prior=Some(graph);
        let output_bytes=(point.capacity()+samples.capacity()+dense.capacity())*size_of::<f32>()
            +geom.capacity()*size_of::<voxel::GeometryPixel>()+rgba.capacity();
        Ok(Trial{mode,hit,same,n,vm_ops:p.shape.size(),vm_slots:p.shape.inner().data().slot_count(),vars:p.slots.len(),
            parse_ms,key_ms,compile_ms,bind_ms,point_ms,small_bulk_ms,bulk_ms,raster_ms,shade_ms,
            output_bytes,point,samples,dense,geom,rgba})
    }
}

struct Trial{
    mode:Mode,hit:bool,same:bool,n:usize,vm_ops:usize,vm_slots:usize,vars:usize,
    parse_ms:f64,key_ms:f64,compile_ms:f64,bind_ms:f64,point_ms:f64,small_bulk_ms:f64,bulk_ms:f64,raster_ms:f64,shade_ms:f64,
    output_bytes:usize,point:Vec<f32>,samples:Vec<f32>,dense:Vec<f32>,geom:Vec<voxel::GeometryPixel>,rgba:Vec<u8>,
}
#[derive(Default)]
struct Errors{max:f64,sum:f64,sign:usize,far:usize,bad:usize,n:usize}
impl Errors{
    fn check(&mut self,a:f64,b:f64){
        self.n+=1;
        if !a.is_finite()||!b.is_finite(){self.bad+=1;return}
        let d=(a-b).abs();self.max=self.max.max(d);self.sum+=d*d;
        // Predeclared scoped visual f32 tolerance, not Float64 proof.
        let tol=0.0002_f64.max(0.00001*a.abs().max(b.abs()));
        if d>tol{self.bad+=1}
        if (a<0.)!=(b<0.){self.sign+=1;if a.abs().max(b.abs())>tol{self.far+=1}}
    }
    fn good(&self)->bool{self.bad==0&&self.far==0}
    fn rms(&self)->f64{(self.sum/self.n.max(1) as f64).sqrt()}
}
fn error32(a:&[f32],b:&[f32])->Errors{
    assert_eq!(a.len(),b.len());let mut e=Errors::default();
    for (&a,&b) in a.iter().zip(b){e.check(a as f64,b as f64)}e
}
fn error64(a:&[f32],b:&[f64])->Errors{
    assert_eq!(a.len(),b.len());let mut e=Errors::default();
    for (&a,&b) in a.iter().zip(b){e.check(a as f64,b)}e
}
struct ImageDiff{depth:usize,normal:f32,normal_bad:usize,rgba:usize,hit:usize}
fn image_diff(a:&Trial,b:&Trial)->ImageDiff{
    assert_eq!(a.geom.len(),b.geom.len());assert_eq!(a.rgba.len(),b.rgba.len());
    let mut out=ImageDiff{depth:0,normal:0.,normal_bad:0,rgba:0,hit:0};
    for (a,b) in a.geom.iter().zip(&b.geom){
        if a.depth!=b.depth{out.depth+=1}
        if a.depth!=0{out.hit+=1}
        if a.depth!=0&&b.depth!=0{
            for (&x,&y) in a.normal.iter().zip(&b.normal){
                if !x.is_finite()||!y.is_finite(){out.normal_bad+=1;continue}
                let d=(x-y).abs();out.normal=out.normal.max(d);if d>0.0001{out.normal_bad+=1}
            }
        }
    }
    out.rgba=a.rgba.chunks_exact(4).zip(b.rgba.chunks_exact(4)).filter(|(a,b)|a!=b).count();
    out
}
fn fnv<'a>(a:impl IntoIterator<Item=&'a u8>)->u64{
    let mut h=0xcbf29ce484222325_u64;for &b in a{h^=b as u64;h=h.wrapping_mul(0x100000001b3)}h
}
fn write_samples(out:&mut String,c:&Case,t:&Trial){
    write!(out,"S\t{}\t{}",c.family,c.name).unwrap();
    for v in &t.samples{write!(out,"\t{:08x}",v.to_bits()).unwrap()}out.push('\n');
    write!(out,"I\t{}\t{}\t",c.family,c.name).unwrap();
    for p in &t.geom{write!(out,"{:04x}",p.depth).unwrap()}
    out.push('\t');for b in &t.rgba{write!(out,"{:02x}",b).unwrap()}out.push('\n');
}
struct PriorImage{family:String,field:String,scale_bits:u64,geom:Vec<voxel::GeometryPixel>}
impl PriorImage{
    fn same(&self,c:&Case)->bool{self.family==c.family&&self.field==c.field&&self.scale_bits==c.scale_bits}
}
pub fn run_study(s:&str,res:u32,repeats:u32,now:impl Fn()->f64)->Res<String>{
    if !(16..=256).contains(&res)||!(1..=7).contains(&repeats){return Err("bounded study res/repeats".into())}
    let cases=read_cases(s)?;let grid=dense_grid();
    let mut out=format!("REPORT1\t{res}\t{repeats}\n");
    out.push_str("HEADER\tfamily\tcase\trep\tmode\thit\tsame_topology\tgraph_ops\tvm_ops\tvm_slots\tvars\tlean_ms\tparse_ms\tkey_ms\tcompile_ms\tbind_ms\tpoint_ms\tsmall_bulk_ms\tbulk_ms\traster_ms\tshade_ms\toutput_bytes\tref_max\tref_rms\tref_sign\tref_far\tref_bad\tpoint_bad\tpoint_far\tdense_bad\tdense_far\tdense_max\tdepth_diff\tnormal_max\tnormal_bad\trgba_diff\thit_pixels\timage_hash\n");
    let mut failures=0usize;
    for rep in 0..repeats{
        let mut states=[State::new(),State::new(),State::new()];
        let modes=[Mode::Fresh,Mode::All,Mode::Selective];
        let order=if rep%2==0{[0,1,2]}else{[2,1,0]};
        let mut prev:Option<PriorImage>=None;
        for c in &cases{
            let mut trials:[Option<Trial>;3]=[None,None,None];
            for i in order{trials[i]=Some(states[i].run(modes[i],c,&grid,res,&now)?)}
            let base=trials[0].as_ref().unwrap();
            if base.geom.len()!=res as usize*res as usize{return Err("raster dimensions".into())}
            for t in trials.iter().map(|t|t.as_ref().unwrap()){
                let r=error64(&t.samples,&c.reference);
                let p=error32(&t.point,&t.samples);let d=error32(&t.dense,&base.dense);
                let f=error32(&t.samples,&base.samples);let im=image_diff(t,base);
                // Fidget variable bindings may inhibit folding and produce visual discrepancies.
                // Record all failures, output remains inspectable, verification exits nonzero.
                if !r.good()||!p.good()||!d.good()||!f.good()||im.depth!=0||im.normal_bad!=0{failures+=1;}
                let nums=[t.parse_ms,t.key_ms,t.compile_ms,t.bind_ms,t.point_ms,t.small_bulk_ms,
                    t.bulk_ms,t.raster_ms,t.shade_ms];
                write!(out,"R\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
                    c.family,c.name,rep,t.mode.name(),u8::from(t.hit),u8::from(t.same),t.n,t.vm_ops,t.vm_slots,t.vars,c.lean_ms).unwrap();
                for n in nums{write!(out,"\t{n:.5}").unwrap()}
                write!(out,"\t{}\t{:.9}\t{:.9}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{:.9}\t{}\t{:.9}\t{}\t{}\t{}\t{:016x}\n",
                    t.output_bytes,r.max,r.rms(),r.sign,r.far,r.bad,p.bad+f.bad,p.far+f.far,d.bad,d.far,d.max,im.depth,im.normal,
                    im.normal_bad,im.rgba,im.hit,fnv(&t.rgba)).unwrap();
            }
            let expected=(c.family=="cube"&&(c.name=="density8"||c.name=="brass"))||(c.family=="orb"&&c.name=="brass");
            if expected{
                let t=now();let hit=prev.as_ref().is_some_and(|p|p.same(c));
                let equal=if let Some(p)=prev.as_ref().filter(|_|hit){shade(&p.geom,c.rgb)==base.rgba}else{false};
                let ms=now()-t;
                writeln!(out,"C\t{}\t{}\t{}\t{}\t{}\t{ms:.5}",c.family,c.name,rep,u8::from(hit),u8::from(equal)).unwrap();
                if !hit||!equal{failures+=1}
            }
            if rep==0{write_samples(&mut out,c,base)}
            prev=Some(PriorImage{family:c.family.clone(),field:c.field.clone(),scale_bits:c.scale_bits,geom:base.geom.clone()});
        }
    }
    writeln!(out,"END\t{failures}").unwrap();Ok(out)
}

// Unit tests use tiny synthetic tapes ONLY for key safety; performance input
// above is actual authored GID exports. A mutation of root/op/static bits cannot
// be treated as a parametric hit. Nonfinite/trailing inputs rejected.
#[cfg(test)]
mod tests{
    use super::*;
    fn graph(bits:u64,op:&str)->Graph{
        Graph::parse(&format!("FIELD1\ncoord 0\nconst {bits}\n{op} 0 1\nroot 2\n")).unwrap()
    }
    #[test]
    fn exact_keys_and_rebind(){
        let a=graph(1f64.to_bits(),"add");let b=graph(2f64.to_bits(),"add");
        assert!(a.same_topology(&b));
        assert_ne!(a.key(&[false;3]),b.key(&[false;3]));
        let mut m=vec![false;3];a.promote(&b,&mut m);assert_eq!(m,vec![false,true,false]);
        assert_eq!(a.key(&m),b.key(&m));
        assert_ne!(a.key(&m),graph(1f64.to_bits(),"sub").key(&m));
        let mut root=a.clone();root.root=0;assert_ne!(a.key(&m),root.key(&m));
        let mut operand=a.clone();operand.ops[2]=Op::Add(1,0);assert_ne!(a.key(&m),operand.key(&m));
        let plus=graph(0f64.to_bits(),"add");let minus=graph((-0f64).to_bits(),"add");
        assert_ne!(plus.key(&[false;3]),minus.key(&[false;3]));
        assert!(!a.same_topology(&Graph::parse("FIELD1\ncoord 0\nroot 0\n").unwrap()));
        assert!(Graph::parse("FIELD1\ncoord 3\nroot 0\n").is_err());
        assert!(Graph::parse("FIELD1\ncoord 0\nroot 0\ncoord 0\n").is_err());
        assert!(Graph::parse(&format!("FIELD1\nconst {}\nroot 0\n",f64::NAN.to_bits())).is_err());
        let mut p=Program::new(&a,&m).unwrap();let mut c=Coords::default();c.push(4.,0.,0.);
        let mut got=Vec::new();p.bind(&a).unwrap();p.bulk(&c,&mut got).unwrap();assert_eq!(got,[5.]);
        p.bind(&b).unwrap();p.bulk(&c,&mut got).unwrap();assert_eq!(got,[6.]);
    }
}

#[cfg(target_arch="wasm32")]
mod browser{
    use super::*;
    use wasm_bindgen::prelude::*;
    #[wasm_bindgen]
    extern "C" {
        #[wasm_bindgen(js_namespace=performance,js_name=now)]
        fn browser_now()->f64;
    }
    #[wasm_bindgen]
    pub fn retained_study(fixture:&str,res:u32,repeats:u32)->Result<String,JsValue>{
        run_study(fixture,res,repeats,browser_now).map_err(|e|JsValue::from_str(&e))
    }
}
