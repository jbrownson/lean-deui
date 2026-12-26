// Exact word stream consumed by Deui.Screen.readEvents; device-pixel coordinates.
const dv=new DataView(new ArrayBuffer(8));
export function float(x){dv.setFloat64(0,x,false);return[dv.getUint32(0,false),dv.getUint32(4,false)];}
export function event(...words){return[words.length,...words];}
export const text=s=>event(4,...Array.from(s,c=>c.codePointAt(0)));
export const preedit=(s,start=0,len=0)=>event(11,start,len,...Array.from(s,c=>c.codePointAt(0)));
export const press=(x,y,button,down,clicks=1,mods=0)=>event(1,...float(x),...float(y),button,+down,clicks,mods);
export const move=(x,y)=>event(2,...float(x),...float(y));
export const wheel=(x,y,dx,dy)=>event(5,...float(x),...float(y),...float(dx),...float(dy));
export const key=(code,down,mods)=>event(3,code,+down,mods);
export const resize=(w,h)=>event(9,w,h);
export const density=d=>event(10,Math.max(1,Math.round(d*480)));
export const mods=e=>(e.shiftKey?1:0)|(e.ctrlKey?2:0)|(e.altKey?4:0)|(e.metaKey?8:0);
const keys={Backspace:127,ArrowUp:63232,ArrowDown:63233,ArrowLeft:63234,ArrowRight:63235,Insert:63271,Delete:63272,Home:63273,End:63275,PageUp:63276,PageDown:63277,Enter:13,Tab:9,Escape:27,MetaLeft:65591,MetaRight:65590,ShiftLeft:65592,CapsLock:65593,AltLeft:65594,ControlLeft:65595,ShiftRight:65596,AltRight:65597,ControlRight:65598};
export function keyCode(e){if(keys[e.code])return keys[e.code];if(keys[e.key])return keys[e.key];if(/^F([1-9]|1[0-2])$/.test(e.key))return 63235+Number(e.key.slice(1));return Array.from(e.key.toLowerCase()).length===1?e.key.toLowerCase().codePointAt(0):0;}
