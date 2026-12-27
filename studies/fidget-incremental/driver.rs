#[path = "../incremental_study.rs"]
mod incremental_study;
use std::{fs,time::Instant,env};
fn main(){
    let a:Vec<String>=env::args().collect();
    assert!(a.len()==5,"retained_study FIXTURE OUT RES REPEATS");
    let fixture=fs::read_to_string(&a[1]).unwrap();
    let res=a[3].parse().unwrap();let repeats=a[4].parse().unwrap();
    let t=Instant::now();
    let report=incremental_study::run_study(&fixture,res,repeats,||t.elapsed().as_secs_f64()*1000.).unwrap();
    fs::write(&a[2],report).unwrap();
    eprintln!("Study elapsed {:.3} seconds",t.elapsed().as_secs_f64());
}
