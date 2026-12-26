import fs from 'node:fs';import assert from 'node:assert/strict';import {applyPacket} from './scene.mjs';
const {states,operations}=JSON.parse(fs.readFileSync(new URL('scene-fixture.json',import.meta.url)));
let held=applyPacket(null,['reset',states[0],0]);
operations.forEach((e,i)=>{held=applyPacket(held,['frame',[e],0]);assert.deepEqual(held.scene,states[i+1]);});
console.log('Native Lean SceneEdit parity:',operations.length,'edits passed');
