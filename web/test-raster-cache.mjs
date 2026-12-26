// Render through Canvas's image API seam, count actual decoded uploads.
import assert from 'node:assert/strict';
import {draw,applyPacket} from './scene.mjs';
let uploads=0,draws=[];
globalThis.ImageData=class {constructor(data,width,height){Object.assign(this,{data,width,height});}};
globalThis.OffscreenCanvas=class {
 constructor(width,height){Object.assign(this,{width,height});}
 getContext(){return {putImageData:(pixels)=>{this.pixels=pixels;uploads++;}};}
};
const context={setTransform(){},fillRect(){},save(){},restore(){},translate(){},drawImage(image,...rect){draws.push({image,rect});}};
const canvas={width:100,height:100,getContext(){return context;}};
let held=applyPacket(null,['reset',['group',0,0,[['shape',['raster',1,2,4,4,1,1,'ff0000ff']]]],0]);
draw(canvas,held);draw(canvas,held);
assert.equal(uploads,1);assert.equal(draws[0].image,draws[1].image);
held=applyPacket(held,['frame',[['update',0,['translate',3,4]]],0]);
draw(canvas,held);assert.equal(uploads,1);assert.deepEqual(draws.at(-1).rect,[4,6,4,4]);
held=applyPacket(held,['frame',[['delete',0],['insert',0,['shape',['raster',4,6,4,4,1,1,'00ff00ff']]]],0]);
draw(canvas,held);draw(canvas,held);
assert.equal(uploads,2);assert.deepEqual([...draws.at(-1).image.pixels.data],[0,255,0,255]);
// A content mutation is not part of SceneEdit, but invalidation remains exact.
held.scene[3][0][1][7]='0000ffff';draw(canvas,held);
assert.equal(uploads,3);assert.deepEqual([...draws.at(-1).image.pixels.data],[0,0,255,255]);
console.log('PASS raster cache retains unchanged/translated pixels and invalidates exact changed content');
