use fidget_core::{Context,context::Node};
#[derive(Clone,Copy,Debug)]
enum Op { Axis(usize), Const(f32), Abs(usize), Cos(usize), Neg(usize), Square(usize),
    Add(usize,usize), Sub(usize,usize), Mul(usize,usize), Div(usize,usize),
    Max(usize,usize), Min(usize,usize) }
#[derive(Clone,Debug)]
pub struct Tape { ops: Vec<Op>, root: usize }
impl Tape {
    pub fn read(path: &str) -> Self { Self::parse(&std::fs::read_to_string(path).unwrap()) }
    pub fn len(&self) -> usize { self.ops.len() }
    pub fn parse(text:&str) -> Self {
        let mut lines=text.lines();
        assert_eq!(lines.next(),Some("FIELD1"));
        let mut ops=vec![];
        for line in lines {
            let mut w=line.split_whitespace();
            let op=w.next().unwrap();
            let a=w.next().unwrap().parse::<u64>().unwrap();
            let i=a as usize;
            let j=w.next().map(|v| v.parse::<usize>().unwrap()).unwrap_or(0);
            if op=="root" { assert!(i<ops.len()); return Self {ops,root:i}; }
            let v=match op {
                "coord"=>{assert!(i<3);Op::Axis(i)}, "const"=>{ let v=f64::from_bits(a) as f32; assert!(v.is_finite(),"nonfinite or out-of-range f32 constant"); Op::Const(v) },
                "abs"=>Op::Abs(i), "cos"=>Op::Cos(i), "neg"=>Op::Neg(i), "square"=>Op::Square(i),
                "add"=>Op::Add(i,j), "sub"=>Op::Sub(i,j), "mul"=>Op::Mul(i,j), "div"=>Op::Div(i,j),
                "min"=>Op::Min(i,j), "max"=>Op::Max(i,j),
                _=>panic!("unknown instruction {op}"),
            };
            if !matches!(v,Op::Axis(_) | Op::Const(_)) { assert!(i<ops.len()); if matches!(v,Op::Add(..)|Op::Sub(..)|Op::Mul(..)|Op::Div(..)|Op::Min(..)|Op::Max(..)){assert!(j<ops.len());}}
            ops.push(v);
        }
        panic!("missing root")
    }
    pub fn lower(&self) -> (Context,Node) {
        let mut c=Context::new();
        let mut nodes:Vec<Node>=Vec::with_capacity(self.ops.len());
        for &op in &self.ops {
            let n=match op {
                Op::Axis(0)=>c.x(), Op::Axis(1)=>c.y(), Op::Axis(2)=>c.z(),
                Op::Axis(_)=>unreachable!(), Op::Const(v)=>c.constant(v),
                Op::Abs(i)=>c.abs(nodes[i]).unwrap(), Op::Cos(i)=>c.cos(nodes[i]).unwrap(),
                Op::Neg(i)=>c.neg(nodes[i]).unwrap(), Op::Square(i)=>c.square(nodes[i]).unwrap(),
                Op::Add(i,j)=>c.add(nodes[i],nodes[j]).unwrap(), Op::Sub(i,j)=>c.sub(nodes[i],nodes[j]).unwrap(),
                Op::Mul(i,j)=>c.mul(nodes[i],nodes[j]).unwrap(), Op::Div(i,j)=>c.div(nodes[i],nodes[j]).unwrap(),
                Op::Min(i,j)=>c.min(nodes[i],nodes[j]).unwrap(), Op::Max(i,j)=>c.max(nodes[i],nodes[j]).unwrap(),
            };
            nodes.push(n);
        }
        (c,nodes[self.root])
    }
    pub fn point(&self, xyz: [f32;3], vals:&mut[f32]) -> f32 {
        for (k,&o) in self.ops.iter().enumerate() {
            vals[k]=match o {
                Op::Axis(i)=>xyz[i], Op::Const(x)=>x,
                Op::Abs(i)=>vals[i].abs(), Op::Cos(i)=>vals[i].cos(), Op::Neg(i)=>-vals[i],
                Op::Square(i)=>vals[i]*vals[i], Op::Add(i,j)=>vals[i]+vals[j], Op::Sub(i,j)=>vals[i]-vals[j],
                Op::Mul(i,j)=>vals[i]*vals[j], Op::Div(i,j)=>vals[i]/vals[j],
                Op::Min(i,j)=>vals[i].min(vals[j]), Op::Max(i,j)=>vals[i].max(vals[j])
            }
        }
        vals[self.root]
    }
    // Register-major, safe slice borrowing, no allocation on each instruction.
    // Intentionally simple: unlike Fidget this keeps every SSA slot.
    pub fn bulk(&self,x:&[f32],y:&[f32],z:&[f32], scratch:&mut Vec<f32>,out:&mut Vec<f32>) {
        let xyz=[x,y,z]; let m=x.len(); scratch.resize(m*self.ops.len(),0.);
        macro_rules! unary {($src:expr,$dst:expr,$f:expr)=>{ for (to,a) in $dst.iter_mut().zip($src) { *to=($f)(*a); } }}
        macro_rules! binary {($a:expr,$b:expr,$dst:expr,$f:expr)=>{ for ((to,a),b) in $dst.iter_mut().zip($a).zip($b) { *to=($f)(*a,*b); } }}
        for (k,&o) in self.ops.iter().enumerate() {
            let (before,rest)=scratch.split_at_mut(k*m); let dst=&mut rest[..m]; let s=|i:usize|&before[i*m..(i+1)*m];
            match o {
                Op::Axis(i)=>dst.copy_from_slice(xyz[i]), Op::Const(v)=>dst.fill(v),
                Op::Abs(i)=>unary!(s(i),dst, |a:f32|a.abs()),
                Op::Cos(i)=>unary!(s(i),dst, |a:f32|a.cos()),
                Op::Neg(i)=>unary!(s(i),dst, |a:f32|-a),
                Op::Square(i)=>unary!(s(i),dst, |a:f32|a*a),
                Op::Add(i,j)=>binary!(s(i),s(j),dst, |a,b|a+b),
                Op::Sub(i,j)=>binary!(s(i),s(j),dst, |a,b|a-b),
                Op::Mul(i,j)=>binary!(s(i),s(j),dst, |a,b|a*b),
                Op::Div(i,j)=>binary!(s(i),s(j),dst, |a,b|a/b),
                Op::Min(i,j)=>binary!(s(i),s(j),dst, |a:f32,b:f32|a.min(b)),
                Op::Max(i,j)=>binary!(s(i),s(j),dst, |a:f32,b:f32|a.max(b)),
            }
        }
        out.extend_from_slice(&scratch[self.root*m..(self.root+1)*m]);
    }
}
