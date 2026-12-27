// The browser keeps only the scene emitted by Lean; no editor/model state here.
// Wire schema: see Deui.WebWire.lean. This is the same operation order as SceneEdit.apply.
const clone=x=>JSON.parse(JSON.stringify(x));
const moveSegment=(s,dx,dy)=>{
  if(s[0]==='Z')return s;
  for(let i=1;i<s.length;i+=2){s[i]+=dx;s[i+1]+=dy;}return s;
};
function moveShape(s,dx,dy){
  if(s[0]==='fill'||s[0]==='stroke')s[1].forEach(p=>moveSegment(p,dx,dy));
  else {s[1]+=dx;s[2]+=dy;}
}
export function translate(scene,dx,dy){
  if(scene[0]==='shape')moveShape(scene[1],dx,dy);
  else{scene[1]+=dx;scene[2]+=dy;}return scene;
}
export function apply(scene,e){
  if(e[0]==='translate')return translate(scene,e[1],e[2]);
  if(scene[0]!=='group'&&scene[0]!=='clip')return scene;
  const children=scene[3],i=e[1];
  switch(e[0]){
    case 'insert':children.splice(Math.min(i,children.length),0,clone(e[2]));break;
    case 'delete':if(i<children.length)children.splice(i,1);break;
    case 'update':if(i<children.length)apply(children[i],e[2]);break;
    case 'shift':for(let j=i;j<children.length;j++)translate(children[j],e[2],e[3]);break;
  }return scene;
}
export function applyPacket(held,packet){
  if(packet[0]==='reset')return {scene:clone(packet[1]),background:packet[2]};
  if(packet[0]!=='frame'||!held)throw Error('Scene protocol requires a reset before a frame');
  for(const e of packet[1])apply(held.scene,e);
  held.background=packet[2];return held;
}
export const rgba=c=>{
  c=c>>>0;
  return 'rgba('+((c>>>16)&255)+','+((c>>>8)&255)+','+(c&255)+','+(1-(c>>>24)/255)+')';
};
const path=(ctx,o)=>{ctx.beginPath();for(const s of o){switch(s[0]){case 'M':ctx.moveTo(s[1],s[2]);break;case 'L':ctx.lineTo(s[1],s[2]);break;case 'C':ctx.bezierCurveTo(...s.slice(1));break;case 'Z':ctx.closePath();break;}}};
const fontName=f=>f==='mono'?'"Deui Mono","Deui Sans",monospace':'"Deui Sans","Deui Mono",sans-serif';
// Delimiter outline uses matching Deui bearing/advance and minimum height.
// Approximate Canvas curves, not the exact native Metafont profiles.
function delimiter(ctx,s){
  const [,x,y,d,closing,size,a,de,c]=s,adv=size*(d==='brace'?.55:.4),bearing=size*.05,bow=Math.max(1,adv-bearing*2),top=-Math.max(a,size*.704),bot=Math.max(de,size*.171),mid=(top+bot)/2,thick=Math.max(1,size*.065);
  ctx.save();ctx.translate(x+bearing,y);if(closing){ctx.translate(bow,0);ctx.scale(-1,1);}ctx.strokeStyle=rgba(c);ctx.fillStyle=rgba(c);ctx.lineWidth=thick;ctx.lineCap='butt';ctx.lineJoin='miter';
  ctx.beginPath();
  if(d==='bracket'){ctx.moveTo(bow,top);ctx.lineTo(thick/2,top);ctx.lineTo(thick/2,bot);ctx.lineTo(bow,bot);}
  else if(d==='paren'){ctx.moveTo(bow,top);ctx.bezierCurveTo(0,top+(mid-top)*.5,thick/2,mid*.6+top*.4,thick/2,mid);ctx.bezierCurveTo(thick/2,mid*.6+bot*.4,0,bot-(bot-mid)*.5,bow,bot);}
  else {ctx.moveTo(bow,top);ctx.bezierCurveTo(bow*.25,top,bow*.6,mid,bow*.04,mid);ctx.bezierCurveTo(bow*.6,mid,bow*.25,bot,bow,bot);}
  ctx.stroke();ctx.restore();
}
// SceneEdit preserves unaffected shape objects, including through group
// translation. Keep the decoded pixels for that object's lifetime rather
// than allocating and decoding a megabyte on every pointer motion. Exact
// content and dimensions guard against mutation; weak keys let removed
// scene objects release their resource without a second identity registry.
const rasterCache=new WeakMap();
function raster(ctx,s){
  const [,x,y,w,h,columns,rows,hex]=s;
  if(!w||!h||!columns||!rows||hex.length!==columns*rows*8)return;
  let cached=rasterCache.get(s);
  if(!cached||cached.columns!==columns||cached.rows!==rows||cached.hex!==hex){
    const source=typeof OffscreenCanvas==='function'?new OffscreenCanvas(columns,rows):Object.assign(document.createElement('canvas'),{width:columns,height:rows});
    const buf=new Uint8ClampedArray(columns*rows*4);
    for(let i=0;i<buf.length;i++)buf[i]=parseInt(hex.slice(i*2,i*2+2),16);
    source.getContext('2d').putImageData(new ImageData(buf,columns,rows),0,0);
    cached={source,columns,rows,hex};rasterCache.set(s,cached);
  }
  ctx.imageSmoothingEnabled=true;
  ctx.drawImage(cached.source,x,y,w,h);
}
function shape(ctx,s,textBackend){
  switch(s[0]){
    case 'fill':path(ctx,s[1]);ctx.fillStyle=rgba(s[2]);ctx.fill('nonzero');break;
    case 'stroke':path(ctx,s[1]);ctx.lineWidth=s[2];ctx.strokeStyle=rgba(s[3]);ctx.lineJoin='round';ctx.lineCap='round';ctx.stroke();break;
    case 'text':
      if(textBackend==='browser')globalThis.ProgredBrowserText.style(ctx,s[3]==='mono'?1:s[3]==='strong'?2:0,s[4]);
      else{if(textBackend!=='fallback')throw Error('Unknown text backend');ctx.font=(s[3]==='strong'?'600 ':'')+s[4]+'px '+fontName(s[3]);ctx.textBaseline='alphabetic';ctx.textAlign='left';}
      ctx.fillStyle=rgba(s[5]);ctx.fillText(s[6],s[1],s[2]);break;
    case 'delimiter':delimiter(ctx,s);break;
    case 'raster':raster(ctx,s);break;
  }
}
function drawScene(ctx,s,textBackend){
  switch(s[0]){
    case 'target':break;
    case 'shape':ctx.save();shape(ctx,s[1],textBackend);ctx.restore();break;
    case 'group':case 'clip':
      ctx.save();ctx.translate(s[1],s[2]);if(s[0]==='clip'){ctx.beginPath();ctx.rect(0,0,s[4],s[5]);ctx.clip();}
      for(let c of s[3])drawScene(ctx,c,textBackend);ctx.restore();break;
  }
}
export function draw(canvas,held,textBackend='fallback'){
  if(!held)return;
  const ctx=canvas.getContext('2d',{alpha:false});
  ctx.setTransform(1,0,0,1,0,0);
  ctx.fillStyle=rgba(held.background);ctx.fillRect(0,0,canvas.width,canvas.height);
  drawScene(ctx,held.scene,textBackend);
}
