import init,{retained_study} from "./pkg/geometry_spike.js";
self.onmessage=async ({data:{res,repeats}})=>{
  try{
    const start=performance.now();
    const exports=await init();
    const initMs=performance.now()-start;
    const initialWasmBytes=exports.memory?.buffer.byteLength??null;
    const t=performance.now();
    const response=await fetch("./fixture.txt",{cache:"no-store"});
    if(!response.ok)throw Error("fixture HTTP "+response.status);
    const fixture=await response.text();
    const fixtureMs=performance.now()-t;
    const begin=performance.now();
    const report=retained_study(fixture,res,repeats);
    const studyMs=performance.now()-begin;
    const finalWasmBytes=exports.memory?.buffer.byteLength??null;
    self.postMessage({ok:true,report,initMs,fixtureMs,studyMs,initialWasmBytes,finalWasmBytes});
  }catch(e){self.postMessage({ok:false,error:String(e),stack:String(e?.stack||"")})}
};
