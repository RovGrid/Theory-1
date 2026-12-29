import assert from 'node:assert/strict';
import fs from 'node:fs';
import {createEngine} from './engine.mjs';
// Independent translation of the handoff regression, NOT the native engine.
const comp=s=>s^3, swap=s=>((s&1)<<1)|(s>>1), rc=w=>[...w].reverse().map(comp);
const enc=([a,b,c,d])=>[a,b,swap(comp(c)),swap(comp(d))];
const flatten=w=>w.flatMap(s=>[s>>1,s&1]);
const pair=v=>Array.from({length:4},(_,i)=>2*v[2*i]+v[2*i+1]);
const send=w=>flatten(enc(w)),back=v=>enc(pair(v)),whole=v=>[...v].reverse();
const lift5=([a,b,c,d,e])=>[send([a,b,d,e]),c];
const lower5=([v,c])=>{const[a,b,d,e]=back(v);return[a,b,c,d,e]};
const action=(g,[v,c])=>[whole(v),g(c)];
const words=n=>Array.from({length:4**n},(_,i)=>Array.from({length:n},(_,j)=>(i>>>(2*(n-1-j)))&3));
const val=w=>w.reduce((a,s)=>4*a+s,0), bitVal=v=>v.reduce((a,s)=>2*a+s,0);
const stateVal=([v,c])=>4*bitVal(v)+c;
let checks=0;const eq=(a,b)=>{assert.deepEqual(a,b);checks++};
const w4=words(4),w5=words(5);
for(const w of w4){eq(rc(rc(w)),w);eq(back(send(w)),w);eq(send(back(send(w))),send(w));eq(send(rc(w)),whole(send(w)));}
for(const w of w5){eq(lower5(lift5(w)),w);eq(lift5(lower5(lift5(w))),lift5(w));eq(lift5(rc(w)),action(comp,lift5(w)));}
const fixed4=w4.filter(w=>val(w)===val(rc(w))).length,fixed5=w5.filter(w=>val(w)===val(rc(w))).length;
const reps=w4.filter(w=>val(w)<=val(rc(w))).length;
const fixedSwap=w5.filter(w=>{const[v,c]=lift5(w);return bitVal(v)===bitVal(whole(v))&&swap(c)===c}).length;
eq(fixed4,16);eq(fixed5,0);eq(reps,136);eq(fixedSwap,32);
const controlled=(c,s)=>c?swap(s):s;
for(const c of [0,1])for(const s of [0,1,2,3])eq(controlled(c,controlled(c,s)),s);
const regressionChecks=checks;eq(regressionChecks,4108);
const data=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
const native=createEngine(data);
eq(native.outer.states().length,w4.length);eq(native.extended.states().length,w5.length);
for(const w of w4){const id=val(w), v=bitVal(send(w));
  eq(native.outer.step(id),val(rc(w)));eq(native.outer.encode(id),v);
  eq(native.outer.translatedStep(v),bitVal(whole(send(w))));eq(native.outer.decode(v),id);
}
for(const w of w5){const id=val(w), s=stateVal(lift5(w));
  eq(native.extended.step(id),val(rc(w)));eq(native.extended.encode(id),s);
  eq(native.extended.translatedStep(s),stateVal(action(comp,lift5(w))));
  eq(native.externalSwapStep(s),stateVal(action(swap,lift5(w))));
  eq(native.extended.decode(s),id);eq(native.extended.observe(id),val([w[0],w[1],w[3],w[4]]));
}
assert.throws(()=>native.outer.step(-1));checks++;
assert.throws(()=>native.extended.step(-1));checks++;
console.log(JSON.stringify({regressionChecks,allChecks:checks,fixed4,fixed5,reps,fixedSwap,sourceTableComparison:'PASS'}));
