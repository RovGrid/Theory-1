#!/usr/bin/env python3
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from closed_nat import Store,Compiler,Blocked,num,E,base_header
s=Store(); s.levels[1]=("succ",0)
def node(t):
    i=len(s.exprs);s.exprs[i]=t;return i
nat=node(("const",("Nat",),()))
eq=node(("const",("Eq",),(1,)))
refl=node(("const",("Eq","refl"),(1,)))
add=node(("const",("Nat","add"),()))
def ap(f,*a):
    for x in a:f=node(("app",f,x))
    return f
two=node(("natVal","2"));three=node(("natVal","3"));five=node(("natVal","5"));six=node(("natVal","6"))
sum23=ap(add,two,three)
good=ap(eq,nat,sum23,five);bad=ap(eq,nat,sum23,six);pr=ap(refl,nat,five)
s.decls[("test","good")]=("thm",good,pr,())
s.decls[("test","bad")]=("thm",bad,pr,())
s.decls[("test","axiom")]=("axiom",good,None,())
s.decls[("test","binder")]=("thm",node(("forallE",nat,good)),pr,())
c=Compiler(s,base_header())
f,p=c.theorem(("test","good"))
assert f==E(("add",num(2),num(3)),num(5)) and len(p)==1
for name in ("bad","axiom","binder"):
    try:c.theorem(("test",name))
    except Blocked:pass
    else:raise AssertionError("accepted unsupported/false proof "+name)
for t,n in [(("sub",num(2),num(3)),0),(("sub",num(9),num(3)),6),(("pow",num(3),num(4)),81)]:
    r,p=c.norm(t);assert r==num(n)
# Prop is itself a term of Sort 1: Eq Prop p q uses universe 1.
prop=node(("sort",0));mp=node(("const",("Eq","mpr"),(0,)))
p_eq=ap(eq,prop,good,good);p_refl=ap(refl,prop,good)
s.decls[("test","propEq")]=("thm",p_eq,p_refl,())
s.decls[("test","mpr")]=("thm",good,ap(mp,good,good,p_refl,pr),())
c.theorem(("test","propEq"));c.theorem(("test","mpr"))
# Genuine shape of the standard Nat equality decision macro.
booltype=node(("const",("Bool",),()))
trueval=node(("const",("Bool","true"),()))
dec=node(("const",("instDecidableEqNat",),()))
oft=node(("const",("of_decide_eq_true",),()))
w=ap(refl,booltype,trueval)
s.decls[("test","decide")]=("thm",good,ap(oft,good,ap(dec,sum23,five),w),())
s.decls[("test","falseDecide")]=("thm",bad,ap(oft,bad,ap(dec,sum23,six),w),())
c.theorem(("test","decide"))
try:c.theorem(("test","falseDecide"))
except Blocked:pass
else:raise AssertionError("false decide accepted")
d=node(("const",("test","defNat"),()))
s.decls[("test","defNat")]=("def",nat,sum23,())
s.decls[("test","defEq")]=("thm",ap(eq,nat,d,five),ap(oft,ap(eq,nat,d,five),ap(dec,d,five),w),())
c.theorem(("test","defEq"))
# Closed monomorphic two-argument definition, verifying parameter order.
# f(a,b)=a+(b+b), evaluated at (2,3) gives 8, reversed gives 7.
b0=node(("bvar",0));b1=node(("bvar",1))
twoNat=node(("forallE",nat,node(("forallE",nat,nat))))
fbody=node(("lam",nat,node(("lam",nat,ap(add,b1,ap(add,b0,b0))))))
fn=node(("const",("test","fn"),()))
s.decls[("test","fn")]=("def",twoNat,fbody,())
eight=node(("natVal","8"))
seven=node(("natVal","7"))
f23=ap(fn,two,three);f32=ap(fn,three,two)
assert c.norm(c.nat(f23))[0]==num(8) and c.norm(c.nat(f32))[0]==num(7)
eq8=ap(eq,nat,f23,eight)
s.decls[("test","fnEq")]=("thm",eq8,ap(oft,eq8,ap(dec,f23,eight),w),())
c.theorem(("test","fnEq"))
eq7=ap(eq,nat,f23,seven)
s.decls[("test","falseFnEq")]=("thm",eq7,ap(oft,eq7,ap(dec,f23,seven),w),())
try:c.theorem(("test","falseFnEq"))
except Blocked:pass
else:raise AssertionError("false function equality accepted")
# Nested let binding and a function application nested in an argument.
le=node(("letE",nat,three,ap(fn,two,b0)))
assert c.norm(c.nat(le))[0]==num(8)
assert c.norm(c.nat(ap(fn,f23,two)))[0]==num(12)
for expr in (ap(fn,two),ap(fn,two,three,five),b0):
    try:c.nat(expr)
    except Blocked:pass
    else:raise AssertionError("partial/overapplied/unbound term accepted")
# Exact monomorphic Nat power instance seen in the exported corpus.
def constname(n,ls=()):return node(("const",tuple(n.split(".")),ls))
hp=constname("HPow.hPow",(0,0,0));ih=constname("instHPow",(0,0))
np=constname("NPow.toPow",(0,));mn=constname("Monoid.toNPow",(0,));im=constname("Nat.instMonoid")
pi=ap(ih,nat,nat,ap(np,nat,ap(mn,nat,im)))
p23=ap(hp,nat,nat,nat,pi,two,three)
assert c.norm(c.nat(p23))[0]==num(8)
ep=ap(eq,nat,p23,eight)
s.decls[("test","powerInst")]=("thm",ep,ap(oft,ep,ap(dec,p23,eight),w),())
c.theorem(("test","powerInst"))
# A checked nested conjunction with the real id/Decidable.decide wrapper.
AND=constname("And");da=constname("instDecidableAnd");dc=constname("Decidable.decide");iden=constname("id",(0,))
def conjunction(p,q,pi,qi):
    t=ap(AND,p,q);ins=ap(da,p,q,pi,qi)
    wit=ap(iden,ap(eq,booltype,ap(dc,t,ins),trueval),w)
    return t,ins,ap(oft,t,ins,wit)
t,ins,pf=conjunction(good,ep,ap(dec,sum23,five),ap(dec,p23,eight))
s.decls[("test","compound")]=("thm",t,pf,())
c.theorem(("test","compound"))
t,ins,pf=conjunction(good,bad,ap(dec,sum23,five),ap(dec,sum23,six))
s.decls[("test","compoundFalse")]=("thm",t,pf,())
try:c.theorem(("test","compoundFalse"))
except Blocked:pass
else:raise AssertionError("false conjunction accepted")
out=Path("mm-preflight");out.mkdir(exist_ok=True)
(out/"translated.mm").write_text(c.database())
(out/"invalid.mm").write_text(c.database()+"mm-negative $p |- = z b1 z $= "+c.memo[("test","good")][1][0]+" $.\n")
print("SYNTHETIC_COMPILER_CONTROLS_PASS")
