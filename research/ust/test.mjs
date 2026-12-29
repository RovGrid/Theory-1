import { UST } from './ust.mjs';
import { writeFileSync } from 'node:fs';
function runSuite(api) {
  let passed=0;
  const ok=(x,label)=>{if(!x)throw Error(label);passed++};
  const rejects=(f,label)=>{let bad=false;try{f()}catch{bad=true}ok(bad,label)};
  const certs=[];
  for(const base of [2n,3n,10n,16n,20n])for(let level=0n;level<=6n;level++){
    const c=api.integerCodec(base,level);
    for(let x=-12n;x<=12n;x++) {
      ok(c.decode(c.encode(x))===x,"round trip");
      ok(c.encode(c.decode(c.encode(x)))===c.encode(x),"image round trip");
      const p=api.productCodec(c,c);
      const a=p.decode(p.encode([x,x+1n]));
      ok(a[0]===x&&a[1]===x+1n,"product codec");
      ok(api.predicate([c],v=>v===0n)(c.encode(x))===(x===0n),"predicate");
      for(let y=-4n;y<=4n;y++)for(const op of Object.keys(api.operations)){
        const f=api.operations[op];
        const z=api.transport([c,c],c,f)(c.encode(x),c.encode(y));
        ok(z===c.encode(f(x,y)),"equivariance "+op);
        ok(api.checkCert(api.makeCert(base,level,op,x,y)),"certificate "+op);
      }
      ok(api.transport([c,c],c,api.operations.mul)(c.unit,c.encode(x))===c.encode(x),"unit");
    }
    for(const op of Object.keys(api.operations)) {
      const cert=api.makeCert(base,level,op,3n,6n);
      ok(!api.checkCert({...cert,Z:cert.Z+1n}),"reject altered result");
      ok(!api.checkCert({...cert,X:cert.X+1n}),"reject altered input");
      certs.push(cert);
    }
    if(level>0n) rejects(()=>c.decode(1n),"reject out of image");
  }
  const c=api.integerCodec(10n,1n);
  ok(api.transport([c,c],c,api.operations.mul)(240n,370n)===8880n,"888 translated");
  ok(api.transport([c,c],c,api.operations.mul)(370n,730n)===27010n,"2701 translated");
  for(let x=0n;x<24n;x++)for(let y=0n;y<37n;y++){
    const n=api.operations.crt(x,y);
    ok(n%24n===x&&n%37n===y,"CRT reconstruction");
  }
  for(let a=1;a<=8;a++){
    let overlap=0,shell=0;
    const inHex=(x,y)=>Math.max(Math.abs(x),Math.abs(y),Math.abs(x+y))<=a;
    for(let x=-a;x<=2*a;x++)for(let y=-a;y<=a;y++){
      if(inHex(x,y))shell++;
      if(inHex(x,y)&&inHex(x-a,y))overlap++;
    }
    ok(BigInt(shell)===api.operations.shell(BigInt(a),0n),"enumerated shell");
    ok(BigInt(overlap)===api.operations.overlap(BigInt(a),0n),"enumerated overlap");
  }
  rejects(()=>api.integerCodec(1n,0n),"base");
  rejects(()=>api.integerCodec(10n,-1n),"level");
  ok(!api.checkCert({...certs[0],op:"bad"}),"unknown operation");
  return {passed,certs};
}
const result=runSuite(UST);
console.log(JSON.stringify({passed:result.passed,certificates:result.certs.length}));
writeFileSync(new URL('./Certificates.lean',import.meta.url),UST.emitLean(result.certs));
