//! Native spatial accelerator for the idealized union of continuous ball sweeps.
//! This is a geometry experiment, not the complete swept milling tool or machine setup.
use std::time::Instant;
type P=[f64;3];
const R:f64=1.5;
const ENGAGE:f64=0.35;
#[inline(always)] fn add(a:P,b:P)->P{[a[0]+b[0],a[1]+b[1],a[2]+b[2]]}
#[inline(always)] fn sub(a:P,b:P)->P{[a[0]-b[0],a[1]-b[1],a[2]-b[2]]}
#[inline(always)] fn scale(a:P,k:f64)->P{[a[0]*k,a[1]*k,a[2]*k]}
#[inline(always)] fn dot(a:P,b:P)->f64{a[0]*b[0]+a[1]*b[1]+a[2]*b[2]}
#[derive(Clone,Copy,Debug)]
struct Segment{a:P,d:P,inv:f64,min:P,max:P,center:P}
impl Segment{
    fn new(a:P,b:P)->Self{let d=sub(b,a);let d2=dot(d,d);
        Self{a,d,inv:if d2==0.{0.}else{1./d2},min:std::array::from_fn(|i|a[i].min(b[i])),max:std::array::from_fn(|i|a[i].max(b[i])),center:scale(add(a,b),0.5)}}
    #[inline(always)] fn d2(&self,p:P)->f64{let q=sub(p,self.a);let t=(dot(q,self.d)*self.inv).clamp(0.,1.);let v=sub(q,scale(self.d,t));dot(v,v)}
}
fn center(u:f64,v:f64)->P{
    let width=24.; let slope=4.*12./width;
    let q=[width*(u-0.5),width*(v-0.5),15.-4.*12.*u*(1.-u)*v*(1.-v)];
    let n=[slope*(1.-2.*u)*v*(1.-v),slope*(1.-2.*v)*u*(1.-u),1.];
    add(q,scale(n,(R-ENGAGE)/dot(n,n).sqrt()))
}
fn face(p:P,i:usize)->P{let [x,y,z]=p;match i{0=>[x,y,z],1=>[x,-y,-z],2=>[z,x,y],3=>[-z,x,-y],4=>[y,z,x],_=>[y,-z,-x]}}
fn generate(density:usize,samples:usize)->Vec<Segment>{
    let mut segments=vec![];
    for f in 0..6 {
        for reflected in [false,true] {
            for k in 1..2*density {
                let sum=k as f64/density as f64;
                let lo=(sum-1.).max(0.);let hi=sum.min(1.);
                let p=|j:usize|{let u=lo+(hi-lo)*(j as f64/samples as f64);
                    let v=if reflected {1.-(sum-u)}else{sum-u};face(center(u,v),f)};
                let mut a=p(0);
                for j in 1..=samples{let b=p(j);segments.push(Segment::new(a,b));a=b}
            }
        }
    }
    segments
}
#[derive(Clone,Copy,Debug)]
struct BBox{min:P,max:P}
impl BBox{
    fn from(s:&[Segment])->Self{
        let mut b=Self{min:[f64::INFINITY;3],max:[f64::NEG_INFINITY;3]};
        for x in s{for i in 0..3{b.min[i]=b.min[i].min(x.min[i]);b.max[i]=b.max[i].max(x.max[i]);}}b
    }
    #[inline(always)] fn lower2(&self,p:P)->f64{
        let dx=(self.min[0]-p[0]).max(p[0]-self.max[0]).max(0.);
        let dy=(self.min[1]-p[1]).max(p[1]-self.max[1]).max(0.);
        let dz=(self.min[2]-p[2]).max(p[2]-self.max[2]).max(0.);
        dx*dx+dy*dy+dz*dz
    }
}
#[derive(Debug)]
enum Kind{Leaf{start:usize,count:usize},Branch{left:usize,right:usize}}
#[derive(Debug)]
struct Node{bounds:BBox,kind:Kind}
struct BVH{segments:Vec<Segment>,nodes:Vec<Node>,root:usize}
#[derive(Default,Debug)]
struct Stats{visits:u64,segments:u64}
impl BVH{
    fn new(mut segments:Vec<Segment>)->Self{
        let mut nodes=vec![];
        let root=Self::build(&mut segments,0,&mut nodes);
        Self{segments,nodes,root}
    }
    fn build(s:&mut[Segment],start:usize,nodes:&mut Vec<Node>)->usize{
        let bounds=BBox::from(s);let n=nodes.len();
        nodes.push(Node{bounds,kind:Kind::Leaf{start,count:s.len()}});
        if s.len()>8 {
            let extent=sub(bounds.max,bounds.min);
            let axis=(0..3).max_by(|a,b|extent[*a].total_cmp(&extent[*b])).unwrap();
            let mid=s.len()/2;
            s.select_nth_unstable_by(mid,|a,b|a.center[axis].total_cmp(&b.center[axis]));
            let (l,r)=s.split_at_mut(mid);
            let left=Self::build(l,start,nodes);let right=Self::build(r,start+mid,nodes);
            nodes[n].kind=Kind::Branch{left,right};
        }
        n
    }
    #[inline] fn nearest2(&self,p:P,stat:&mut Stats)->f64{
        let mut best=f64::INFINITY;self.visit(self.root,p,&mut best,stat);best
    }
    fn visit(&self,id:usize,p:P,best:&mut f64,stat:&mut Stats){
        stat.visits+=1;
        let n=&self.nodes[id];
        // AABB contains each line segment; squared point-to-box distance is
        // a lower bound. Widen by a small floating error margin for this scale.
        if n.bounds.lower2(p)>*best+1e-10*best.abs().max(1.){return}
        match n.kind {
            Kind::Leaf{start,count}=>{
                stat.segments+=count as u64;
                for s in &self.segments[start..start+count]{*best=best.min(s.d2(p))}
            }
            Kind::Branch{left,right}=>{
                let dl=self.nodes[left].bounds.lower2(p);
                let dr=self.nodes[right].bounds.lower2(p);
                if dl<dr{self.visit(left,p,best,stat);self.visit(right,p,best,stat)}
                else{self.visit(right,p,best,stat);self.visit(left,p,best,stat)}
            }
        }
    }
}
#[inline(always)]
fn base([x,y,z]:P)->f64{
    let q=|t:f64|(1.-(t/12.).powi(2)).max(0.);
    (x.abs()-15.+3.*q(y)*q(z)).max(y.abs()-15.+3.*q(z)*q(x)).max(z.abs()-15.+3.*q(x)*q(y))
     .max(x.abs()+y.abs()-27.).max(y.abs()+z.abs()-27.).max(z.abs()+x.abs()-27.)
}
#[inline] fn stock(bvh:&BVH,p:P,s:&mut Stats)->f64{base(p).max(R-bvh.nearest2(p,s).sqrt())}
// For comparison with any opaque closure, sample only the zero set.
// Base face Lipschitz ≤ sqrt(1+(.5)^2+(.5)^2), bevel ≤ sqrt(2), the distance
// to the union of segments is 1-Lipschitz; max retains maximum Lipschitz.
// Use conservative 2 rather than assume a signed-distance field.
fn adaptive(bvh:&BVH,n:usize)->(Vec<u8>,usize,usize,Stats){
    let mut mask=vec![0;n*n*n];let mut calls=0;let mut classified=0;let mut s=Stats::default();
    fn recur(b:&BVH,at:[usize;3],n:usize,full_n:usize,mask:&mut[u8],calls:&mut usize,classified:&mut usize,s:&mut Stats){
        *calls+=1;let pitch=34./full_n as f64;
        let center=std::array::from_fn(|i|-17.+(at[i] as f64+n as f64/2.)*pitch);
        let v=stock(b,center,s);
        let rad=2.*(3.0_f64).sqrt()*((n-1) as f64*pitch/2.);
        if n==1 || v>rad+1e-9 || v< -rad-1e-9 {
            if v<0. {
                for k in at[2]..at[2]+n {for j in at[1]..at[1]+n{
                    let q=(k*full_n+j)*full_n+at[0];mask[q..q+n].fill(1);
                }}
            }
            *classified+=n*n*n;return;
        }
        let h=n/2;
        for z in [0,h]{for y in [0,h]{for x in [0,h]{recur(b,[at[0]+x,at[1]+y,at[2]+z],h,full_n,mask,calls,classified,s)}}}
    }
    recur(bvh,[0,0,0],n,n,&mut mask,&mut calls,&mut classified,&mut s);(mask,calls,classified,s)
}
fn rng(state:&mut u64)->f64{
    *state=state.wrapping_mul(6364136223846793005).wrapping_add(1);
    ((*state>>11)as f64)/(1_u64<<53)as f64
}
fn main(){
    let mut a=std::env::args().skip(1);
    let d=a.next().and_then(|s|s.parse::<usize>().ok()).unwrap_or(5);
    let ns=a.next().and_then(|s|s.parse::<usize>().ok()).unwrap_or(60);
    let n=a.next().and_then(|s|s.parse::<usize>().ok()).unwrap_or(64);assert!(n.is_power_of_two());
    let seg=generate(d,ns);
    let t=Instant::now();let bvh=BVH::new(seg.clone());
    println!("continuous ball-only capsule union: density {d}, {ns} segments per pass, six faces, segments {}, BVH nodes {} build {:.3} ms",seg.len(),bvh.nodes.len(),t.elapsed().as_secs_f64()*1e3);
    let mut seed=1717;
    let pts:Vec<P>=(0..40_000).map(|_|std::array::from_fn(|_|-18.+36.*rng(&mut seed))).collect();
    let t=Instant::now();
    let ref_values:Vec<f64>=pts.iter().map(|p|seg.iter().map(|s|s.d2(*p)).fold(f64::INFINITY,f64::min)).collect();
    let naive=t.elapsed();
    let t=Instant::now();let mut st=Stats::default();
    let accel:Vec<f64>=pts.iter().map(|p|bvh.nearest2(*p,&mut st)).collect();
    let elapsed=t.elapsed();
    let max_error=ref_values.iter().zip(&accel).map(|(a,b)|(a-b).abs()).fold(0.,f64::max);
    assert!(max_error<1e-10);
    println!("{} random point distances: brute {:.3} ms, BVH {:.3} ms, {:.1}x faster; tested segment count {} vs {}, max squared distance error {:e}",pts.len(),naive.as_secs_f64()*1e3,elapsed.as_secs_f64()*1e3,naive.as_secs_f64()/elapsed.as_secs_f64(),seg.len()*pts.len(),st.segments,max_error);
    let t=Instant::now();let mut dense=vec![];let mut s=Stats::default();
    for z in 0..n{for y in 0..n{for x in 0..n{
        let p=[x,y,z].map(|i|-17.+(i as f64+0.5)*(34./n as f64));
        dense.push((stock(&bvh,p,&mut s)<0.) as u8);
    }}}
    let td=t.elapsed();
    let t=Instant::now();let (mask,calls,classified,stats)=adaptive(&bvh,n);let ta=t.elapsed();
    assert!(mask==dense,"adaptive occupancy differs");
    assert_eq!(classified,n*n*n);
    println!("{n}^3 occupancy: dense BVH {:.3} ms {} visits; adaptive {:.3} ms {} field tests {} segment distances; dense {} segment distances; speedup {:.2}x; interior={} exact sample mask match",
      td.as_secs_f64()*1e3,s.visits,ta.as_secs_f64()*1e3,calls,stats.segments,s.segments,td.as_secs_f64()/ta.as_secs_f64(),dense.iter().map(|x|*x as usize).sum::<usize>());
}
