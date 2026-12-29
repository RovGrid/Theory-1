/* ROVGRID UST candidate; exact BigInt arithmetic. */
function ustModule() {
  "use strict";
  const requireThat=(ok,msg)=>{if(!ok)throw new Error(msg)};
  const bi=x=>{requireThat(typeof x==="bigint","expected bigint");return x};
  const scale=(base,level)=>{bi(base);bi(level);requireThat(base>=2n&&level>=0n,"invalid scale");return base**level};
  const integerCodec=(base,level)=>{
    const u=scale(base,level);
    return Object.freeze({
      encode:x=>bi(x)*u,
      decode:x=>{bi(x);requireThat(x%u===0n,"not in image");return x/u},
      unit:u
    });
  };
  const productCodec=(...codecs)=>Object.freeze({
    encode:xs=>{requireThat(Array.isArray(xs)&&xs.length===codecs.length,"arity");return Object.freeze(xs.map((x,i)=>codecs[i].encode(x)))},
    decode:ys=>{requireThat(Array.isArray(ys)&&ys.length===codecs.length,"arity");return ys.map((y,i)=>codecs[i].decode(y))}
  });
  const transport=(inputs,output,f)=>(...xs)=>{
    requireThat(xs.length===inputs.length,"arity");
    return output.encode(f(...xs.map((x,i)=>inputs[i].decode(x))));
  };
  const predicate=(inputs,p)=>(...xs)=>{
    requireThat(xs.length===inputs.length,"arity");
    return p(...xs.map((x,i)=>inputs[i].decode(x)));
  };
  const mod=(x,m)=>((x%m)+m)%m;
  const operations=Object.freeze({
    add:(x,y)=>x+y,
    mul:(x,y)=>x*y,
    growth:(x,_y)=>x*(x-1n),
    shell:(x,_y)=>3n*x*(x+1n)+1n,
    balance:(a,m)=>m*a*(a-3n),
    crt:(x,y)=>mod(481n*x+408n*y,888n),
    overlap:(x,_y)=>(x+1n)**2n
  });
  const operation=name=>{requireThat(Object.hasOwn(operations,name),"unknown operation");return operations[name]};
  const makeCert=(base,level,op,x,y)=>{
    const c=integerCodec(base,level),f=operation(op);
    return Object.freeze({base,level,op,x:bi(x),y:bi(y),X:c.encode(x),Y:c.encode(y),Z:transport([c,c],c,f)(c.encode(x),c.encode(y))});
  };
  // This is a JS precheck, not a replacement for the Lean checker.
  const checkCert=c=>{
    try{
      const u=scale(c.base,c.level),f=operation(c.op);
      return bi(c.X)===u*bi(c.x)&&bi(c.Y)===u*bi(c.y)&&bi(c.Z)===u*f(c.x,c.y);
    }catch{return false}
  };
  const lit=x=>{bi(x);return x<0n?"("+x.toString()+")":x.toString()};
  const leanExpr=c=>{
    requireThat(checkCert(c),"invalid certificate");
    return "check "+lit(c.base)+" "+lit(c.level)+" ."+c.op+" "+[c.x,c.y,c.X,c.Y,c.Z].map(lit).join(" ");
  };
  const emitLean=certs=> "import UST\nopen RovGrid.UST\n\n"+certs.map(c=>"example : "+leanExpr(c)+" = true := by decide").join("\n")+"\n";
  return {integerCodec,productCodec,transport,predicate,operations,makeCert,checkCert,emitLean};
}
export const UST = ustModule();
