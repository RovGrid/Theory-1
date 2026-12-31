#!/usr/bin/env python3
"""Exact exported Lean proof terms -> closed, typed natural arithmetic MM fragment.

No theorem is introduced as an axiom; no unsupported source hypothesis is
silently discharged. The mathematical interpretation is Nat and Prop only.
This is not a translation of dependent type theory.
"""
import finite_units
import argparse, collections, functools, json, pathlib, sys
sys.setrecursionlimit(4000)
ROOT=pathlib.Path(__file__).resolve().parents[2]
class Blocked(Exception): pass
def need(c,msg):
    if not c: raise Blocked(msg)
def read_json(p): return json.loads(p.read_text())
class Store:
    def __init__(self):
        self.names={0:()}; self.levels={0:("zero",)}; self.exprs={}; self.decls={}; self.meta=None
        self.generated={};self.core_reductions=collections.Counter();self.core_trace=[]
        self.lift_cache={};self.inst_cache={};self.whnf_cache={}
    def ingest(self,o):
        if "meta" in o:
            need(self.meta is None,"duplicate metadata"); self.meta=o["meta"]; return
        if "in" in o:
            i=o["in"]; d=o.get("str",o.get("num"))
            need(i not in self.names and d is not None,"invalid name")
            self.names[i]=self.names[d["pre"]]+(d["str"] if "str" in d else d["i"],); return
        if "il" in o:
            i=o["il"]; need(i not in self.levels,"duplicate level")
            k=next((k for k in ("succ","max","imax","param") if k in o),None)
            need(k is not None,"unknown level constructor")
            d=o[k]; self.levels[i]=(k,tuple(d) if isinstance(d,list) else d); return
        if "ie" in o:
            i=o["ie"]; need(i not in self.exprs,"duplicate expression")
            k=next((k for k in ("bvar","sort","const","app","lam","forallE","letE","proj","natVal","strVal","mdata") if k in o),None)
            need(k is not None,"unknown expression constructor")
            d=o[k]
            if k=="const": v=(k,self.names[d["name"]],tuple(d["us"]))
            elif k=="app": v=(k,d["fn"],d["arg"])
            elif k in ("lam","forallE"): v=(k,d["type"],d["body"])
            elif k=="mdata": v=(k,d["expr"])
            elif k=="proj": v=(k,self.names[d["typeName"]],d["idx"],d["struct"])
            elif k=="letE": v=(k,d["type"],d["value"],d["body"])
            else: v=(k,d)
            self.exprs[i]=v; return
        def decl(d,k):
            name=self.names[d["name"]]
            need(name not in self.decls,"duplicate declaration")
            self.decls[name]=(k,d["type"],d.get("value"),tuple(d["levelParams"]))
        for k in ("axiom","def","opaque","thm","quot"):
            if k in o: decl(o[k],k); return
        if "inductive" in o:
            for k in ("types","ctors","recs"):
                for d in o["inductive"][k]: decl(d,k)
            return
        raise Blocked("unknown export record "+str(list(o)))
    def node(self,i):
        e=self.exprs[i]
        while e[0]=="mdata": e=self.exprs[e[1]]
        return e
    def head(self,i):
        args=[]; e=self.node(i)
        while e[0]=="app":
            args.append(e[2]); e=self.node(e[1])
        return e,list(reversed(args))
    # Rule-first source conversion. Port the structural equations of
    # Lean4Lean VExpr.liftN and VExpr.inst (blob d21979a0df0e6a51274d36671ddba629f882fc4a).
    # See VEnv.IsDefEq.beta in Typing/Basic.lean
    # (blob c7ae89a909b77f0e53453ca129fb9238f8ec8ee9).
    # letE is an export constructor outside VExpr; its zeta conversion is
    # substitution in the body only. No delta, iota, eta, proof irrelevance,
    # or universe conversion is inferred here. This is a source-side
    # conversion candidate, not a proved Lean-to-Metamath semantic bridge.
    def fresh(self,e):
        if e in self.generated:return self.generated[e]
        need(len(self.generated)<250000,"core conversion expression budget")
        i=-len(self.generated)-1
        need(i not in self.exprs,"core expression id collision")
        self.generated[e]=i;self.exprs[i]=e
        return i
    def map_children(self,i,walk,depth):
        e=self.node(i);k=e[0]
        if k in ("sort","const","natVal","strVal"):return i
        if k=="app":
            t=(k,walk(e[1],depth),walk(e[2],depth))
        elif k in ("lam","forallE"):
            t=(k,walk(e[1],depth),walk(e[2],depth+1))
        elif k=="letE":
            t=(k,walk(e[1],depth),walk(e[2],depth),walk(e[3],depth+1))
        elif k=="proj":
            t=(k,e[1],e[2],walk(e[3],depth))
        else:raise Blocked("unsupported core constructor: "+k)
        return i if t==e else self.fresh(t)
    def lift(self,i,n,k=0):
        need(n>=0 and k>=0,"invalid lift")
        if n==0:return i
        key=(i,n,k)
        if key in self.lift_cache:return self.lift_cache[key]
        need(len(self.lift_cache)<1000000,"core lift budget")
        e=self.node(i)
        if e[0]=="bvar":
            j=int(e[1]);out=i if j<k else self.fresh(("bvar",j+n))
        else:out=self.map_children(i,lambda child,d:self.lift(child,n,d),k)
        self.lift_cache[key]=out
        return out
    def inst(self,i,arg,k=0):
        need(k>=0,"invalid substitution depth")
        key=(i,arg,k)
        if key in self.inst_cache:return self.inst_cache[key]
        need(len(self.inst_cache)<1000000,"core substitution budget")
        e=self.node(i)
        if e[0]=="bvar":
            j=int(e[1])
            out=i if j<k else self.lift(arg,k) if j==k else self.fresh(("bvar",j-1))
        else:out=self.map_children(i,lambda child,d:self.inst(child,arg,d),k)
        self.inst_cache[key]=out
        return out
    def core_head(self,i):
        # Only weak-head beta/zeta reduction. Maintain original export IDs
        # and the source type/body ledger; put constructed nodes at negative IDs.
        if i in self.whnf_cache:return self.whnf_cache[i]
        start=i
        for _ in range(64):
            h,a=self.head(i)
            if h[0]=="letE":
                r=self.inst(h[3],h[2]);rule="zeta"
            elif h[0]=="lam" and a:
                r=self.inst(h[2],a[0]);a=a[1:];rule="beta"
            else:
                if start!=i:self.whnf_cache[start]=i
                return i
            for arg in a:r=self.fresh(("app",r,arg))
            need(r!=i,"nonprogressing core conversion")
            self.core_reductions[rule]+=1
            if len(self.core_trace)<256:self.core_trace.append({"rule":rule,"source":i,"result":r})
            i=r
        raise Blocked("core weak-head reduction fuel")
    def const(self,i,name,levels=None):
        e=self.node(i)
        return e[0]=="const" and e[1]==tuple(name.split(".")) and (levels is None or tuple(self.level(l) for l in e[2])==levels)
    def level(self,i):
        if i==0:return 0
        k,v=self.levels[i]
        if k=="succ":
            a=self.level(v)
            if a is not None:return a+1
        return None
    def sort(self,i,n):
        e=self.node(i); return e[0]=="sort" and self.level(e[1])==n
    def name(self,h): return ".".join(map(str,h[1])) if h[0]=="const" else h[0]
    def levels_are(self,h,ls):return h[0]=="const" and tuple(self.level(x) for x in h[2])==ls

def num(n):
    need(0<=n and n.bit_length()<=256,"numeral resource bound")
    return ("z",) if n==0 else ("b1" if n%2 else "b0",num(n//2))
def value(t):
    if t==("z",):return 0
    if t[0] in ("b0","b1"):
        v=value(t[1])
        if v is not None:return 2*v+(t[0]=="b1")
    return None
def flat(t):
    if t[0] in ("var","pvar"):return t[1]
    return " ".join([t[0]]+[flat(a) for a in t[1:]])
def E(a,b):return ("=",a,b)
def PE(a,b):return ("peq",a,b)
def C(a,b):return ("and",a,b)
ARITH={"primeCount":"t-count","units":"t-units","z":"tz","b0":"tb0","b1":"tb1","s":"ts","add":"ta","mul":"tmul","sub":"t-sub","pow":"t-pow"}
PROP={"=":"w-eq","and":"w-and","peq":"w-peq","true":"w-true","ltN":"w-ltN"}
def syn(t):
    if t[0]=="pvar":
        need(t[1] in ("p","q","r","s1"),"unknown proposition variable")
        return [{"p":"fp","q":"fq","r":"fr","s1":"fs"}[t[1]]]
    if t[0]=="var":
        need(t[1] in ("x","y","u","v"),"unknown universal variable")
        return ["v"+t[1]]
    return sum((syn(x) for x in t[1:]),[])+[(ARITH|PROP)[t[0]]]
def app(label,ts,*ps):return sum((syn(t) for t in ts),[])+sum((list(p) for p in ps),[])+[label]

EXT=r"""$( Typed closed arithmetic extension. Nat terms and propositions have
different syntax classes. peq denotes logical equivalence, not equality
of arbitrary dependent Lean terms. Every rule is valid in standard Nat
and two-valued proposition semantics. No source theorem is an axiom. $)
$c wff sub pow and peq true $.
$v p q r s1 $.
fp $f wff p $.
fq $f wff q $.
fr $f wff r $.
fs $f wff s1 $.
t-sub $a tm sub x y $.
t-pow $a tm pow x y $.
w-eq $a wff = x y $.
w-and $a wff and p q $.
w-peq $a wff peq p q $.
w-true $a wff true $.
true-i $a |- true $.
peq-refl $a |- peq p p $.
SCOPE
 peq-sym-h $e |- peq p q $.
 peq-sym $a |- peq q p $.
$}
SCOPE
 peq-trans-h1 $e |- peq p q $.
 peq-trans-h2 $e |- peq q r $.
 peq-trans $a |- peq p r $.
$}
SCOPE
 peq-mpr-h1 $e |- peq p q $.
 peq-mpr-h2 $e |- q $.
 peq-mpr $a |- p $.
$}
SCOPE
 and-i-h1 $e |- p $.
 and-i-h2 $e |- q $.
 and-i $a |- and p q $.
$}
SCOPE
 and-lr-h $e |- and p q $.
 and-l $a |- p $.
 and-r $a |- q $.
$}
SCOPE
 nat-eq-cong-h1 $e |- = x y $.
 nat-eq-cong-h2 $e |- = u v $.
 nat-eq-cong $a |- peq = x u = y v $.
$}
SCOPE
 and-cong-h1 $e |- peq p q $.
 and-cong-h2 $e |- peq r s1 $.
 and-cong $a |- peq and p r and q s1 $.
$}
SCOPE
 peq-cong-h1 $e |- peq p q $.
 peq-cong-h2 $e |- peq r s1 $.
 peq-cong $a |- peq peq p r peq q s1 $.
$}
SCOPE
 sub-cong-h1 $e |- = x y $.
 sub-cong-h2 $e |- = u v $.
 cong-sub $a |- = sub x u sub y v $.
$}
SCOPE
 pow-cong-h1 $e |- = x y $.
 pow-cong-h2 $e |- = u v $.
 cong-pow $a |- = pow x u pow y v $.
$}
SCOPE
 sub-h $e |- = add y u x $.
 sub-exact $a |- = sub x y u $.
$}
SCOPE
 sub-less-h $e |- = add x s u y $.
 sub-less $a |- = sub x y z $.
$}
pow-zero $a |- = pow x z b1 z $.
pow-even $a |- = pow x b0 y mul pow x y pow x y $.
pow-odd $a |- = pow x b1 y mul x mul pow x y pow x y $.
""".replace("SCOPE",chr(36)+"{")
class Compiler:
    def __init__(self,store,header):
        self.s=store; self.header=header+EXT+"\n"+finite_units.header()+"\nw-ltN $a wff ltN x y $.\n"
        self.units=finite_units.Units(self,num,app,need)
        self.lines=[]; self.memo={}; self.active=set(); self.failures={}; self.proof_count=0
        self.used=collections.Counter()
        self.norm_cache={};self.expansions={};self.expanding=set();self.samples={}
        self.universal_memo={};self.universal_active=set();self.universal_failures={}
        self.universal_scope_serial=0;self.binder_blockers=collections.Counter();self.binder_examples={};self.lambda_examples={};self.current_root=None;self.finite_budget=0;self.finite_trace={};self.finite_samples={};self.decide_domains=collections.Counter()
    def emit(self,f,proof):
        need(len(proof)<=50000,"proof size resource bound")
        label="mm-proof-"+str(len(self.lines)+1)
        self.lines.append(label+" $p |- "+flat(f)+" $= "+" ".join(proof)+" $.")
        return [label]
    def describe(self,i,depth=4):
        s=self.s;h,a=s.head(i);k=s.name(h)
        if depth==0:return k
        if h[0]=="const": k+=str(tuple(s.level(x) for x in h[2]))
        elif h[0] in ("natVal","bvar","sort"):k+=":"+str(h[1])
        return [k]+[self.describe(x,depth-1) for x in a] if a else k
    def sample(self,k,i):
        if k not in self.samples:self.samples[k]=self.describe(i,5)
    def nat(self,i,hole=None):
        s=self.s;i=s.core_head(i); h,a=s.head(i); k=s.name(h)
        # Context binds translated Nat terms, nearest binder first. The
        # existing congrArg call supplies a single Nat hole as a tuple.
        context = [] if hole is None else hole if isinstance(hole, list) else [hole]
        if h[0]=="bvar":
            need(not a and 0<=h[1]<len(context),"unsupported bound variable")
            need(context[h[1]][0] not in ("hyp","pvar","fin"),"non-Nat bound variable")
            return context[h[1]]
        if k=="Fin.val" and len(a)==2 and s.levels_are(h,()):
            n=self.finite_size_value(a[0],context)
            return self.fin_value(a[1],n,context)
        if h[0]=="proj" and not a and h[1]==("Fin",) and h[2]==0:
            q=s.node(h[3])
            need(q[0]=="bvar" and 0<=q[1]<len(context) and context[q[1]][0]=="fin","untyped Fin projection")
            return context[q[1]][2]
        if h[0]=="letE" and not a:
            need(s.const(h[1],"Nat",()),"unsupported let type")
            val=self.nat(h[2],context)
            return self.nat(h[3],[val]+context)
        if h[0]=="natVal":
            need(not a,"applied numeral");return num(int(h[1]))
        if k=="Nat.zero" and not a and s.levels_are(h,()):return num(0)
        if k=="Nat.succ" and len(a)==1 and s.levels_are(h,()):return ("s",self.nat(a[0],hole))
        if k=="_private.PrimeLucasReconstruction.0.ROVGRID.PrimeLucasReconstruction.countRange":
            self.units.match_range(h,a)
            return ("primeCount",self.nat(a[0],hole),self.nat(a[1],hole))
        if k=="Nat.totient" and h[0]=="const" and len(a)==1 and s.levels_are(h,()):
            return ("units",self.nat(a[0],hole))
        direct={"Nat.add":"add","Nat.mul":"mul","Nat.sub":"sub","Nat.pow":"pow"}
        if k in direct and len(a)==2 and s.levels_are(h,()):
            return (direct[k],self.nat(a[0],hole),self.nat(a[1],hole))
        if k=="OfNat.ofNat" and len(a)==3 and s.levels_are(h,(0,)) and s.const(a[0],"Nat",()):
            ih,ia=s.head(a[2])
            need(s.name(ih)=="instOfNatNat" and s.levels_are(ih,()) and ia==[a[1]],"unrecognized Nat numeral instance")
            e=s.node(a[1]); need(e[0]=="natVal","nonliteral OfNat")
            return num(int(e[1]))
        ops={"HAdd.hAdd":("add","instHAdd","instAddNat"),"HMul.hMul":("mul","instHMul","instMulNat"),"HSub.hSub":("sub","instHSub","instSubNat")}
        if k in ops and len(a)==6 and s.levels_are(h,(0,0,0)) and all(s.const(x,"Nat",()) for x in a[:3]):
            op,inst,base=ops[k]; ih,ia=s.head(a[3])
            need(s.name(ih)==inst and s.levels_are(ih,(0,)) and len(ia)==2 and s.const(ia[0],"Nat",()) and s.const(ia[1],base,()),"unrecognized Nat arithmetic instance")
            return (op,self.nat(a[4],hole),self.nat(a[5],hole))
        if k=="HPow.hPow" and len(a)==6 and s.levels_are(h,(0,0,0)) and all(s.const(x,"Nat",()) for x in a[:3]):
            ih,ia=s.head(a[3])
            if s.name(ih)=="instHPow" and s.levels_are(ih,(0,0)) and len(ia)==3 and all(s.const(x,"Nat",()) for x in ia[:2]):
                ph,pa=s.head(ia[2])
                if s.name(ph)=="instPowNat" and s.levels_are(ph,(0,)) and len(pa)==2 and s.const(pa[0],"Nat",()) and s.const(pa[1],"instNatPowNat",()):
                    return ("pow",self.nat(a[4],hole),self.nat(a[5],hole))
                if s.name(ph)=="NPow.toPow" and s.levels_are(ph,(0,)) and len(pa)==2 and s.const(pa[0],"Nat",()):
                    mh,ma=s.head(pa[1])
                    if s.name(mh)=="Monoid.toNPow" and s.levels_are(mh,(0,)) and len(ma)==2 and s.const(ma[0],"Nat",()) and s.const(ma[1],"Nat.instMonoid",()):
                        return ("pow",self.nat(a[4],hole),self.nat(a[5],hole))
            self.sample("HPow-instance",i)
        # Fully applied, closed monomorphic Nat-valued definitions.
        # Match every declared Pi binder and body lambda to Nat; substitute
        # translated arguments in de Bruijn order. No arbitrary evaluator,
        # no theorem axioms, no partial application or dependent casts.
        if h[0]=="const" and s.levels_are(h,()) and h[1] in s.decls:
            kind,typ,body,ls=s.decls[h[1]]
            if kind=="def" and body is not None and not ls:
                bt,bb=typ,body
                for _ in a:
                    tn,bn=s.node(bt),s.node(bb)
                    need(tn[0]=="forallE" and s.const(tn[1],"Nat",()),"non-Nat definition parameter")
                    need(bn[0]=="lam" and s.const(bn[1],"Nat",()),"non-Nat definition lambda")
                    bt,bb=tn[2],bn[2]
                if s.const(bt,"Nat",()):
                    args=[self.nat(x,context) for x in a]
                    need(h[1] not in self.expanding,"cyclic Nat definition")
                    self.expanding.add(h[1])
                    try:
                        t=self.nat(bb,list(reversed(args)))
                        key=k if not args else k+"("+",".join(map(flat,args))+")"
                        self.expansions[key]={"type_expr":typ,"value_expr":body,"arguments":list(map(flat,args)),"target":flat(t)}
                        return t
                    finally:self.expanding.remove(h[1])
        raise Blocked("unsupported Nat term: "+k)
    def finite_size_value(self,i,context):
        t=self.nat(i,context)
        # Normalize the explicit bound using the existing arithmetic proof
        # generator. Never infer a finite domain from the theorem name.
        r,p=self.norm(t)
        n=value(r)
        need(n is not None and 0<=n<=256,"finite domain resource bound")
        return n
    def finite_domain(self,i,context):
        h,a=self.s.head(i)
        need(self.s.name(h)=="Fin" and self.s.levels_are(h,()) and len(a)==1,"unsupported finite domain")
        return self.finite_size_value(a[0],context)
    def fin_value(self,i,n,context):
        s=self.s;h,a=s.head(i)
        if h[0]=="bvar" and not a:
            need(0<=h[1]<len(context),"unbound Fin variable")
            q=context[h[1]]
            need(q[0]=="fin" and q[1]==n,"Fin variable domain mismatch")
            return q[2]
        if s.name(h)=="Fin.mk" and s.levels_are(h,()) and len(a)==3:
            need(self.finite_size_value(a[0],context)==n,"Fin constructor domain mismatch")
            t=self.nat(a[1],context);v,p=self.norm(t);k=value(v)
            need(k is not None and 0<=k<n,"Fin constructor outside domain")
            return v
        key=s.name(h)
        if key in ("Fin.xor","HXor.hXor"):
            need(n>0 and n&(n-1)==0,"Fin xor requires a power-of-two domain")
            if key=="Fin.xor":
                need(s.levels_are(h,()) and len(a)==3 and self.finite_size_value(a[0],context)==n,"Fin.xor domain")
                operands=a[1:]
            else:
                need(s.levels_are(h,(0,0,0)) and len(a)==6
                     and all(self.finite_domain(t,context)==n for t in a[:3]),"Fin HXor domain")
                ih,ia=s.head(a[3])
                need(s.name(ih)=="instHXorOfXorOp" and s.levels_are(ih,(0,)) and len(ia)==2
                     and self.finite_domain(ia[0],context)==n,"Fin HXor instance")
                fh,fa=s.head(ia[1])
                need(s.name(fh)=="Fin.instXorOp" and s.levels_are(fh,()) and len(fa)==1
                     and self.finite_size_value(fa[0],context)==n,"Fin xor instance")
                operands=a[4:]
            x,y=(self.fin_value(j,n,context) for j in operands)
            return self.finite_xor(n,x,y)
        if key not in self.finite_samples:self.finite_samples[key]=self.describe(i,5)
        raise Blocked("unsupported Fin value: "+key)
    def finite_xor(self,n,x,y):
        # Fin.xor is Nat.xor modulo n. For powers of two there is no
        # overflow. Expand each bit by a+b-2ab in the existing arithmetic
        # language, retaining independent input decomposition certificates.
        # This is a restricted semantic interpretation, NOT a general
        # dependent-type translation or an extra Metamath assertion.
        nx,px=self.norm(x);ny,py=self.norm(y)
        a,b=value(nx),value(ny)
        need(n>0 and n&(n-1)==0 and a is not None and b is not None
             and 0<=a<n and 0<=b<n,"invalid finite xor inputs")
        lhs=rhs=out=num(0)
        for i in range(n.bit_length()-1):
            w=num(1<<i);u=num((a>>i)&1);v=num((b>>i)&1)
            lhs=("add",lhs,("mul",w,u))
            rhs=("add",rhs,("mul",w,v))
            bit=("sub",("add",u,v),("mul",num(2),("mul",u,v)))
            out=("add",out,("mul",w,bit))
        pa=self.nat_equal(x,lhs);pb=self.nat_equal(y,rhs)
        key=str(n)+":"+str(a)+":"+str(b)
        if key not in self.finite_trace:
            self.finite_trace[key]={"domain":n,"left":a,"right":b,"target":flat(out),
                                    "left_decomposition":pa,"right_decomposition":pb}
        return out
    def finite_formula(self,i,context,depth=0):
        s=self.s;h=s.node(i)
        need(depth<=8,"finite quantifier nesting bound")
        if h[0]!="forallE":
            self.finite_budget+=1
            need(self.finite_budget<=512,"finite case resource bound")
            return self.formula(i,context)
        n=self.finite_domain(h[1],context)
        cases=[self.finite_formula(h[2],[("fin",n,num(k))]+context,depth+1) for k in range(n)]
        def combine(xs):
            if not xs:return ("true",)
            if len(xs)==1:return xs[0]
            m=len(xs)//2
            return C(combine(xs[:m]),combine(xs[m:]))
        return combine(cases)
    def formula(self,i,hole=None):
        s=self.s;i=s.core_head(i);h,a=s.head(i);k=s.name(h)
        context=[] if hole is None else hole if isinstance(hole,list) else [hole]
        if h[0]=="bvar":
            need(not a and 0<=h[1]<len(context) and context[h[1]][0]=="pvar","unsupported proposition variable")
            return context[h[1]]
        if h[0]=="letE" and not a and s.const(h[1],"Nat",()):
            return self.formula(h[3],[self.nat(h[2],context)]+context)
        if k=="Eq" and len(a)==3:
            th,ta=s.head(a[0])
            if s.name(th)=="Fin" and s.levels_are(h,(1,)):
                n=self.finite_domain(a[0],context)
                return E(self.fin_value(a[1],n,context),self.fin_value(a[2],n,context))
            if s.const(a[0],"Nat",()) and s.levels_are(h,(1,)):return E(self.nat(a[1],hole),self.nat(a[2],hole))
            if s.sort(a[0],0) and s.levels_are(h,(1,)):return PE(self.formula(a[1],hole),self.formula(a[2],hole))
            raise Blocked("equality outside Nat/Prop")
        if k in ("Nat.lt","Nat.le") and len(a)==2 and s.levels_are(h,()):
            x,y=map(lambda j:self.nat(j,context),a)
            return ("ltN",x,("s",y) if k=="Nat.le" else y)
        if k in ("LT.lt","LE.le","GT.gt","GE.ge") and len(a)==4 and s.levels_are(h,(0,)) and s.const(a[0],"Nat",()):
            # GT/GE reverse operands; only exact standard Nat instances.
            lt=k in ("LT.lt","GT.gt")
            need(s.const(a[1],"instLTNat" if lt else "instLENat",()),"nonstandard Nat order instance")
            x,y=map(lambda j:self.nat(j,context),a[2:])
            if k in ("GT.gt","GE.ge"):x,y=y,x
            return ("ltN",x,y if lt else ("s",y))
        if k=="Iff" and len(a)==2 and s.levels_are(h,()):return PE(self.formula(a[0],hole),self.formula(a[1],hole))
        if k=="And" and len(a)==2 and s.levels_are(h,()):return C(self.formula(a[0],hole),self.formula(a[1],hole))
        if k=="True" and not a and s.levels_are(h,()):return ("true",)
        raise Blocked("unsupported proposition: "+k)
    def eqr(self,t):return app("refl",[t])
    def eqs(self,a,b,p):return app("sym",[a,b],p)
    def eqt(self,a,b,c,p,q):return app("trans",[a,b,c],p,q)
    def per(self,t):return app("peq-refl",[t])
    def pes(self,a,b,p):return app("peq-sym",[a,b],p)
    def pet(self,a,b,c,p,q):return app("peq-trans",[a,b,c],p,q)
    def congr(self,a,b,ps):
        need(a[0]==b[0] and len(a)==len(b),"congruence shape")
        op=a[0]
        if op in ("b0","b1","s","units"):return app("cong-"+op,[a[1],b[1]],ps[0])
        if op in ("add","mul","sub","pow","primeCount"):
            return app("cong-"+op,[a[1],b[1],a[2],b[2]],*ps)
        if op=="=":return app("nat-eq-cong",[a[1],b[1],a[2],b[2]],*ps)
        if op in ("and","peq"):return app(op+"-cong",[a[1],b[1],a[2],b[2]],*ps)
        raise Blocked("unsupported congruence "+op)
    def norm(self,t):
        if t in self.norm_cache:return self.norm_cache[t]
        need(len(self.norm_cache)<250000,"arithmetic proof budget")
        out=self._norm(t);self.norm_cache[t]=out;return out
    def _norm(self,t):
        if t[0]=="primeCount":
            a,pa=self.norm(t[1]);b,pb=self.norm(t[2])
            reduced=("primeCount",a,b)
            if reduced==t:return self.units.tally(t,value)
            y,py=self.norm(reduced)
            return y,self.emit(E(t,y),self.eqt(t,reduced,y,self.congr(t,reduced,[pa,pb]),py))
        if t[0]=="units":return self.units.norm(t,value)
        v=value(t)
        if v is not None and t==num(v):return t,self.eqr(t)
        need(t[0] in ARITH and len(t)>1,"nonclosed Nat expression")
        children=[self.norm(x) for x in t[1:]]
        mid=(t[0],)+tuple(x[0] for x in children)
        p=self.congr(t,mid,[x[1] for x in children])
        op=mid[0];a=mid[1];b=mid[2] if len(mid)==3 else None
        va=value(a);vb=value(b) if b is not None else None
        need(va is not None and (b is None or vb is not None),"nonliteral normalization")
        if op=="b0":
            need(va==0 or mid==num(2*va),"even normalization")
            r=num(2*va); rw=app("zero-even",[]) if va==0 else self.eqr(mid)
        elif op=="b1":r=num(2*va+1);rw=self.eqr(mid)
        elif op=="s":
            if va==0:r=num(1);rw=app("succ-z",[])
            elif va%2==0:r=("b1",a[1]);rw=app("succ-0",[a[1]])
            else:r=("b0",("s",a[1]));rw=app("succ-1",[a[1]])
        elif op=="add":
            if vb==0:r=a;rw=app("add-rz",[a])
            elif va==0:r=b;rw=app("add-lz",[b])
            else:
                i,j=va%2,vb%2;c=("add",a[1],b[1])
                r=("b0",("s",c)) if i+j==2 else ("b1",c) if i+j==1 else ("b0",c)
                rw=app("add-"+str(i)+str(j),[a[1],b[1]])
        elif op=="mul":
            need((va*vb).bit_length()<=256,"multiplication resource bound")
            if vb==0:r=num(0);rw=app("mul-rz",[a])
            elif va==0:r=num(0);rw=app("mul-lz",[b])
            elif vb%2==0:r=("b0",("mul",a,b[1]));rw=app("mul-0",[a,b[1]])
            else:r=("add",a,("b0",("mul",a,b[1])));rw=app("mul-1",[a,b[1]])
        elif op=="sub":
            if va>=vb:
                r=num(va-vb);w,wp=self.norm(("add",b,r));need(w==a,"subtraction witness")
                rw=app("sub-exact",[a,b,r],wp)
            else:
                d=num(vb-va-1);w,wp=self.norm(("add",a,("s",d)));need(w==b,"truncation witness")
                rw=app("sub-less",[a,b,d],wp);r=num(0)
        elif op=="pow":
            need(vb<=256 and (va<=1 or va.bit_length()*vb<=256),"power resource bound")
            if vb==0:r=num(1);rw=app("pow-zero",[a])
            else:
                p0=("pow",a,b[1]);sq=("mul",p0,p0)
                r=("mul",a,sq) if vb%2 else sq
                rw=app("pow-odd" if vb%2 else "pow-even",[a,b[1]])
        else:raise Blocked("unsupported normalization "+op)
        tail,q=self.norm(r)
        return tail,self.emit(E(t,tail),self.eqt(t,r,tail,self.eqt(t,mid,r,p,rw),q))
    def nat_equal(self,a,b):
        if a==b:return self.eqr(a)
        x,p=self.norm(a);y,q=self.norm(b)
        need(x==y,"false Nat equality or unsupported conversion")
        return self.eqt(a,x,b,p,self.eqs(b,y,q))
    def equiv(self,a,b):
        if a==b:return self.per(a)
        need(a[0]==b[0] and len(a)==len(b),"nonconvertible proposition")
        if a[0]=="=": ps=[self.nat_equal(x,y) for x,y in zip(a[1:],b[1:])]
        elif a[0] in ("and","peq"):ps=[self.equiv(x,y) for x,y in zip(a[1:],b[1:])]
        else:raise Blocked("unsupported proposition conversion")
        return self.congr(a,b,ps)
    def align(self,expected,actual,p):
        return p if expected==actual else app("peq-mpr",[expected,actual],self.equiv(expected,actual),p)
    def contextual(self,a,b,x,y,p,prop):
        if a==b:return self.per(a) if prop else self.eqr(a)
        if not prop and a==x and b==y:return p
        need(a[0]==b[0] and len(a)==len(b) and len(a)>1,"nonstructural congrArg")
        childprop=prop and a[0] in ("and","peq")
        return self.congr(a,b,[self.contextual(i,j,x,y,p,childprop) for i,j in zip(a[1:],b[1:])])
    def checked_decision(self,prop,instance):
        """Check exactly the exported standard decision-instance tree."""
        s=self.s; p=self.formula(prop)
        eh,ea=s.head(prop); ih,ia=s.head(instance); ik=s.name(ih)
        if p[0]=="and":
            need(s.name(eh)=="And" and len(ea)==2 and ik=="instDecidableAnd" and s.levels_are(ih,()) and len(ia)==4 and ia[:2]==ea,"unrecognized conjunction decision")
            self.checked_decision(ea[0],ia[2]);self.checked_decision(ea[1],ia[3])
            return
        if p[0]=="ltN":
            need(ik in ("Nat.decLt","Nat.decLe") and s.levels_are(ih,()) and len(ia)==2,
                 "unrecognized Nat order decision instance: "+ik)
            x,y=map(self.nat,ia)
            need(p==("ltN",x,("s",y) if ik=="Nat.decLe" else y),"decision order operands disagree")
            return
        if p[0]!="=" or s.name(eh)!="Eq" or len(ea)!=3 or not s.const(ea[0],"Nat",()):
            self.sample("unsupported-decision-"+ik,instance)
            raise Blocked("decide outside Nat equality/conjunction")
        if ik in ("Nat.decEq","instDecidableEqNat") and s.levels_are(ih,()) and len(ia)==2:
            operands=ia
        elif ik=="decEq" and s.levels_are(ih,(1,)) and len(ia)==4 and s.const(ia[0],"Nat",()) and s.const(ia[1],"instDecidableEqNat",()):
            operands=ia[2:]
        else:
            self.sample("decide-instance",instance);raise Blocked("unrecognized Nat equality decision instance: "+ik)
        need(tuple(self.nat(x) for x in operands)==p[1:],"decision operands disagree with proposition")
    def prove_decided(self,p):
        if p[0]=="true":return ["true-i"]
        if p[0]=="ltN":
            a,pa=self.norm(p[1]);b,pb=self.norm(p[2])
            gap=value(b)-value(a)
            need(gap>0,"false finite order")
            # lt-witness takes arbitrary arithmetic terms and a verified
            # equation, so replay the ORIGINAL endpoints, not just literals.
            return self.units.lt(p[1],p[2],gap)
        if p[0]=="=": return self.nat_equal(p[1],p[2])
        if p[0]=="and":
            return app("and-i",list(p[1:]),self.prove_decided(p[1]),self.prove_decided(p[2]))
        raise Blocked("unsupported proved decision")
    def finite_decision(self,i,typ):
        s=self.s;h,a=s.head(i)
        need(s.name(h)=="of_decide_eq_true" and s.levels_are(h,()) and len(a)==3 and a[0]==typ,"not an exact finite decide proof")
        ty=s.node(typ);need(ty[0]=="forallE","missing finite binder")
        n=self.finite_domain(ty[1],[])
        ih,ia=s.head(a[1])
        need(s.name(ih)=="Nat.decidableForallFin" and s.levels_are(ih,()) and len(ia)==3,"unrecognized finite decision instance")
        need(self.finite_size_value(ia[0],[])==n,"decision domain mismatch")
        pred=s.node(ia[1])
        need(pred[0]=="lam" and pred[1]==ty[1] and pred[2]==ty[2],"finite decision predicate mismatch")
        self.check_true_witness(a)
        self.finite_budget=0
        f=self.finite_formula(typ,[])
        # Re-prove every member of the finite domain independently in MM.
        # A positive Lean decision alone never creates a target assertion.
        p=self.prove_decided(f)
        return f,p,self.finite_budget
    def check_true_witness(self,a):
        s=self.s
        def is_decide(x):
            dh,da=s.head(x)
            return s.name(dh) in ("decide","Decidable.decide") and s.levels_are(dh,()) and da==a[:2]
        witness=a[2];wh,wa=s.head(witness)
        if s.name(wh)=="id" and s.levels_are(wh,(0,)) and len(wa)==2:
            eh,ea=s.head(wa[0])
            need(s.name(eh)=="Eq" and s.levels_are(eh,(1,)) and len(ea)==3 and s.const(ea[0],"Bool",()) and is_decide(ea[1]) and s.const(ea[2],"Bool.true",()),"unrecognized decision wrapper type")
            witness=wa[1];wh,wa=s.head(witness)
        need(s.name(wh)=="Eq.refl" and s.levels_are(wh,(1,)) and len(wa)==2 and s.const(wa[0],"Bool",()),"unsupported decide witness")
        need(s.const(wa[1],"Bool.true",()) or is_decide(wa[1]),"unrecognized Bool reflexivity witness")
    def decide_eq_true(self,i,a,h,expected):
        s=self.s;self.sample("of_decide_eq_true",i)
        need(len(a)==3 and s.levels_are(h,()),"unsupported decide application")
        p=self.formula(a[0])
        self.checked_decision(a[0],a[1])
        def is_decide(x):
            dh,da=s.head(x)
            return s.name(dh) in ("decide","Decidable.decide") and s.levels_are(dh,()) and da==a[:2]
        witness=a[2];wh,wa=s.head(witness)
        if s.name(wh)=="id" and s.levels_are(wh,(0,)) and len(wa)==2:
            eh,ea=s.head(wa[0])
            need(s.name(eh)=="Eq" and s.levels_are(eh,(1,)) and len(ea)==3 and s.const(ea[0],"Bool",()) and is_decide(ea[1]) and s.const(ea[2],"Bool.true",()),"unrecognized decision wrapper type")
            witness=wa[1];wh,wa=s.head(witness)
        need(s.name(wh)=="Eq.refl" and s.levels_are(wh,(1,)) and len(wa)==2 and s.const(wa[0],"Bool",()),"unsupported decide witness")
        need(s.const(wa[1],"Bool.true",()) or is_decide(wa[1]),"unrecognized Bool reflexivity witness")
        # Reconstruct every Nat equality and conjunction in the target
        # calculus, rather than trusting a decision verdict as an axiom.
        return self.align(expected,p,self.prove_decided(p))
    def compile(self,i,expected):
        s=self.s;i=s.core_head(i);h,a=s.head(i);k=s.name(h)
        self.used[k]+=1
        mapped=self.mapped_proof(i,expected,[],self.compile)
        if mapped is not None:return mapped
        if h[0]=="letE" and not a and s.node(h[3])==("bvar",0):
            f=self.formula(h[1])
            return self.align(expected,f,self.compile(h[2],f))
        if k=="of_eq_true" and len(a)==2 and s.levels_are(h,()) and expected[0]=="=" and expected[1][0]=="primeCount":
            wh,wa=s.head(a[1])
            need(s.name(wh)=="Eq.trans" and s.levels_are(wh,(1,)) and len(wa)==6
                 and s.sort(wa[0],0) and wa[1]==a[0] and s.const(wa[3],"True",()),
                 "range proof wrapper")
            need(self.formula(a[0])==expected,"range statement mismatch")
            return self.nat_equal(*expected[1:])
        if k=="Trans.trans":
            need(len(a)==12 and s.levels_are(h,(0,0,0,1,1,1)) and
                 all(s.const(j,"Nat",()) for j in a[:3]),"not Nat transitivity")
            rel,ra=s.head(a[3]);inst,ia=s.head(a[6])
            need(a[3]==a[4]==a[5] and s.name(rel)=="Eq" and s.levels_are(rel,(1,)) and
                 ra==[a[0]] and s.name(inst)=="instTransEq" and s.levels_are(inst,(0,1,1))
                 and ia==[a[0],a[1],a[3]],"nonstandard equality transitivity")
            x,y,z=map(self.nat,a[7:10])
            if x[0]=="primeCount" and y[0]=="add" and all(t[0]=="primeCount" for t in y[1:]):
                wh,wa=s.head(a[10])
                need(s.name(wh)=="Eq.mp" and s.levels_are(wh,(0,)) and len(wa)==4,
                     "range split witness")
                statement=self.formula(wa[1])
                need(statement[0]=="=" and statement[1][0]=="primeCount" and statement[2]==y,
                     "range split statement")
                p=self.align(E(x,y),statement,self.nat_equal(*statement[1:]))
            else:p=self.compile(a[10],E(x,y))
            q=self.compile(a[11],E(y,z))
            return self.align(expected,E(x,z),self.eqt(x,y,z,p,q))
        if k in ("Nat.totient_zero","Nat.totient_one"):
            need(not a and s.levels_are(h,()),"unit count base arity")
            n=num(int(k=="Nat.totient_one"));u=("units",n)
            return self.align(expected,E(u,n),self.nat_equal(u,n))
        if k in ("Nat.totient_mul_of_dvd","Nat.totient_mul_of_prime_of_not_dvd"):
            fresh=k.endswith("not_dvd")
            need(len(a)==3+fresh and s.levels_are(h,()),"unit count step arity")
            x,y=self.nat(a[0]),self.nat(a[1])
            p,m=value(x),value(y)
            need(p is not None and m is not None and 2<=p<=1024 and 1<=m<=1024//p,
                 "nonliteral unit count step")
            need(bool(m%p)==fresh,"wrong divisibility branch")
            if fresh:
                ph,pa=s.head(a[2])
                need(s.name(ph)=="Mathlib.Meta.NormNum.isNat_prime_2" and s.levels_are(ph,())
                     and len(pa)>=2 and pa[0]==a[0] and self.nat(pa[1])==x,"wrong prime witness")
            dh,da=s.head(a[-1])
            need(s.name(dh)=="of_decide_eq_true" and s.levels_are(dh,()) and len(da)==3,"wrong divisibility proof")
            prop=da[0]
            if fresh:
                nh,na=s.head(prop)
                need(s.name(nh)=="Not" and not nh[2] and len(na)==1,"wrong negation")
                prop=na[0]
            vh,va=s.head(prop)
            need(s.name(vh)=="Dvd.dvd" and len(va)==4 and s.const(va[0],"Nat",())
                 and s.const(va[1],"Nat.instDvd",()) and va[2:]==a[:2],"wrong divisibility arguments")
            self.units.prime(p)
            self.units.hints[p*m]=p
            left=("units",("mul",x,y))
            right=("mul",("sub",x,num(1)) if fresh else x,("units",y))
            self.units.trace[i]=dict(factor=p,cofactor=m,lemma=k,witnesses=a[2:])
            return self.align(expected,E(left,right),self.nat_equal(left,right))
        if k=="of_decide_eq_true":return self.decide_eq_true(i,a,h,expected)
        if k in ("Eq.refl","Eq.symm","Eq.trans"):
            need(len(a)=={"Eq.refl":2,"Eq.symm":4,"Eq.trans":6}[k],"equality proof arity")
            if s.const(a[0],"Nat",()) and s.levels_are(h,(1,)):
                parse=self.nat; f=E; refl=self.eqr; sym=self.eqs; trans=self.eqt
            elif s.sort(a[0],0) and s.levels_are(h,(1,)):
                parse=self.formula; f=PE; refl=self.per; sym=self.pes; trans=self.pet
            else:raise Blocked("equality proof type outside Nat/Prop")
            x=parse(a[1])
            if k=="Eq.refl":return self.align(expected,f(x,x),refl(x))
            y=parse(a[2])
            if k=="Eq.symm":return self.align(expected,f(y,x),sym(x,y,self.compile(a[3],f(x,y))))
            z=parse(a[3]);return self.align(expected,f(x,z),trans(x,y,z,self.compile(a[4],f(x,y)),self.compile(a[5],f(y,z))))
        if k=="And.intro" and len(a)==4 and s.levels_are(h,()):
            p,q=self.formula(a[0]),self.formula(a[1])
            return self.align(expected,C(p,q),app("and-i",[p,q],self.compile(a[2],p),self.compile(a[3],q)))
        if k in ("And.left","And.right") and len(a)==3 and s.levels_are(h,()):
            p,q=self.formula(a[0]),self.formula(a[1]);left=k=="And.left"
            return self.align(expected,p if left else q,app("and-l" if left else "and-r",[p,q],self.compile(a[2],C(p,q))))
        if k=="True.intro" and not a and s.levels_are(h,()):return self.align(expected,("true",),["true-i"])
        if k in ("Eq.mpr","Eq.mp") and len(a)==4 and s.levels_are(h,(0,)):
            p,q=self.formula(a[0]),self.formula(a[1]);e=self.compile(a[2],PE(p,q))
            if k=="Eq.mp":p,q,e=q,p,self.pes(p,q,e)
            return self.align(expected,p,app("peq-mpr",[p,q],e,self.compile(a[3],q)))
        if k=="id" and len(a)==2 and s.levels_are(h,(0,)):
            p=self.formula(a[0]);return self.align(expected,p,self.compile(a[1],p))
        if k=="congrArg" and len(a)==6 and s.const(a[0],"Nat",()):
            isprop=s.sort(a[1],0)
            need((isprop and s.levels_are(h,(1,1))) or (s.const(a[1],"Nat",()) and s.levels_are(h,(1,1))),"congrArg codomain")
            lam=s.node(a[4]);need(lam[0]=="lam" and s.const(lam[1],"Nat",()),"unsupported congrArg binder")
            x,y=self.nat(a[2]),self.nat(a[3]);eq=self.compile(a[5],E(x,y))
            parse=self.formula if isprop else self.nat
            p,q=parse(lam[2],x),parse(lam[2],y)
            return self.align(expected,(PE if isprop else E)(p,q),self.contextual(p,q,x,y,eq,isprop))
        if h[0]=="const" and not a and s.levels_are(h,()) and h[1] in s.decls:
            f,p=self.theorem(h[1]);return self.align(expected,f,p)
        if h[0]=="const" and a and s.levels_are(h,()) and h[1] in s.decls and s.decls[h[1]][0]=="thm":
            return self.universal_proof(i,expected,[])
        raise Blocked("unsupported proof head: "+k)

    # Conservative first-order fragment: up to four universal Nat binders,
    # no dependent types or proof assumptions. Existing floating hypotheses
    # encode the implicit universal variables. No new target axioms.
    def universal_theorem(self,name):
        if name in self.universal_memo:return self.universal_memo[name]
        if name in self.universal_failures:raise Blocked(self.universal_failures[name])
        need(name not in self.universal_active,"recursive universal theorem")
        self.universal_active.add(name)
        try:
            s=self.s
            k,t,b,ls=s.decls[name]
            need(k=="thm" and b is not None and not ls,"unsupported universal declaration")
            # A direct reference to a theorem of the identical exported type
            # is a proof alias, not a missing lambda. Preserve the entire
            # binder and premise ledger from the referenced certificate.
            h,args=s.head(b)
            if h[0]=="const" and not args and s.levels_are(h,()) and h[1] in s.decls:
                dk,dt,dv,dl=s.decls[h[1]]
                if dk=="thm" and dv is not None and not dl and (dt==t or s.node(dt)==s.node(t)):
                    result=self.universal_theorem(h[1])
                    self.universal_memo[name]=result
                    return result
            binders=[];ncount=pcount=0
            self.universal_scope_serial+=1
            serial=self.universal_scope_serial
            while s.node(t)[0]=="forallE":
                _,ty,t=s.node(t)
                b=s.core_head(b)
                lam=s.node(b)
                need(len(binders)<32,"universal binder resource bound")
                context=list(reversed(binders))
                matching=lam[0]=="lam" and (lam[1]==ty or s.node(lam[1])==s.node(ty))
                if lam[0]=="lam" and not matching:
                    try:matching=self.formula(ty,context)==self.formula(lam[1],context)
                    except Blocked:pass
                if not matching:
                    key=s.name(s.head(b)[0])
                    if key not in self.lambda_examples:
                        self.lambda_examples[key]={"root":list(name),"binder":self.describe(ty,4),"proof":self.describe(b,4)}
                    raise Blocked("universal proof is not a matching lambda: "+key)
                if s.const(ty,"Nat",()):
                    need(ncount<4,"too many Nat binders")
                    entry=("var",("x","y","u","v")[ncount]);ncount+=1
                elif s.sort(ty,0):
                    need(pcount<4,"too many proposition binders")
                    entry=("pvar",("p","q","r","s1")[pcount]);pcount+=1
                else:
                    try:
                        premise=self.formula(ty,context)
                    except Blocked:
                        head,args=s.head(ty);key=s.name(head)
                        self.binder_blockers[key]+=1
                        if key not in self.binder_examples:
                            self.binder_examples[key]={"root":list(name),"type":self.describe(ty,4),"proof_head":s.name(s.head(lam[2])[0])}
                        raise Blocked("unsupported universal binder: "+key)
                    entry=("hyp","mm-hyp-"+str(serial)+"-"+str(len(binders)),premise)
                binders.append(entry)
                b=lam[2]
            need(bool(binders),"no universal binders")
            f=self.formula(t,list(reversed(binders)))
            proof=self.universal_proof(b,f,list(reversed(binders)))
            need(len(proof)<=50000,"universal proof size resource bound")
            label="mm-universal-"+str(len(self.lines)+1)
            premises=[v for v in binders if v[0]=="hyp"]
            if premises:
                self.lines.append("${")
                self.lines.extend(v[1]+" $e |- "+flat(v[2])+" $." for v in premises)
            self.lines.append(label+" $p |- "+flat(f)+" $= "+" ".join(proof)+" $.")
            if premises:self.lines.append("$}")
            result=(f,label,tuple(binders))
            self.universal_memo[name]=result
            return result
        except (Blocked,RecursionError) as e:
            self.universal_failures[name]=str(e);raise Blocked(str(e))
        finally:self.universal_active.remove(name)
    @staticmethod
    def universal_vars(t):
        if t[0] in ("var","pvar"):return {t[1]}
        out=set()
        for child in t[1:]:out.update(Compiler.universal_vars(child))
        return out
    @staticmethod
    def universal_subst(t,sub):
        if t[0] in ("var","pvar"):return sub[t[1]]
        return (t[0],)+tuple(Compiler.universal_subst(child,sub) for child in t[1:])
    def mapped_proof(self,i,expected,context,rec):
        # Exact structural interpretation of a small set of source lemmas
        # into pre-existing target rules, with no additional assertions.
        s=self.s;h,a=s.head(i);k=s.name(h)
        def nat(j):return self.nat(j,context)
        def form(j):return self.formula(j,context)
        def exact(f,p):
            need(f==expected,"mapped proof conclusion mismatch")
            return p
        if k in ("Nat.add_zero","Nat.zero_add","Nat.mul_zero","Nat.zero_mul","Nat.pow_zero","Nat.sub_zero") and len(a)==1 and s.levels_are(h,()):
            x=nat(a[0]);z=num(0)
            rules={
                "Nat.add_zero":(("add",x,z),x,"add-rz"),
                "Nat.zero_add":(("add",z,x),x,"add-lz"),
                "Nat.mul_zero":(("mul",x,z),z,"mul-rz"),
                "Nat.zero_mul":(("mul",z,x),z,"mul-lz"),
                "Nat.pow_zero":(("pow",x,z),num(1),"pow-zero"),
                "Nat.sub_zero":(("sub",x,z),x,None)}
            lhs,rhs,label=rules[k]
            p=app(label,[x]) if label else app("sub-exact",[x,z,x],app("add-lz",[x]))
            return exact(E(lhs,rhs),p)
        if k in ("Nat.zero_lt_succ","Nat.zero_le") and len(a)==1 and s.levels_are(h,()):
            x=nat(a[0]);z=num(0);succ=("s",x)
            return exact(("ltN",z,succ),app("lt-witness",[z,succ,x],app("add-lz",[succ])))
        if k in ("Iff.rfl","Iff.refl") and len(a)==1 and s.levels_are(h,()):
            p=form(a[0]);return exact(PE(p,p),self.per(p))
        if k in ("Iff.mp","Iff.mpr") and len(a)==4 and s.levels_are(h,()):
            p,q=form(a[0]),form(a[1]);e=rec(a[2],PE(p,q))
            if k=="Iff.mp":p,q,e=q,p,self.pes(p,q,e)
            return exact(p,app("peq-mpr",[p,q],e,rec(a[3],q)))
        if k=="Iff.symm" and len(a)==3 and s.levels_are(h,()):
            p,q=form(a[0]),form(a[1])
            return exact(PE(q,p),self.pes(p,q,rec(a[2],PE(p,q))))
        if k=="Iff.trans" and len(a)==5 and s.levels_are(h,()):
            p,q,r=map(form,a[:3])
            return exact(PE(p,r),self.pet(p,q,r,rec(a[3],PE(p,q)),rec(a[4],PE(q,r))))
        if k=="propext" and len(a)==3 and s.levels_are(h,()):
            p,q=form(a[0]),form(a[1])
            return exact(PE(p,q),rec(a[2],PE(p,q)))
        return None
    def universal_proof(self,i,expected,context):
        s=self.s;i=s.core_head(i);h,a=s.head(i);k=s.name(h)
        def nat(j):return self.nat(j,context)
        def form(j):return self.formula(j,context)
        def exact(actual,proof):
            need(expected==actual,"universal conclusion mismatch")
            return proof
        def rec(j,f):return self.universal_proof(j,f,context) if context else self.compile(j,f)
        mapped=self.mapped_proof(i,expected,context,rec)
        if mapped is not None:return mapped
        if h[0]=="bvar":
            need(not a and 0<=h[1]<len(context),"unbound universal proof")
            v=context[h[1]]
            need(v[0]=="hyp","not a proof hypothesis")
            return exact(v[2],[v[1]])
        if k=="congrArg" and len(a)==6 and s.const(a[0],"Nat",()) and s.levels_are(h,(1,1)):
            isprop=s.sort(a[1],0)
            need(isprop or s.const(a[1],"Nat",()),"universal congrArg codomain")
            lam=s.node(a[4]);need(lam[0]=="lam" and s.const(lam[1],"Nat",()),"universal congrArg binder")
            x,y=nat(a[2]),nat(a[3]);eq=rec(a[5],E(x,y))
            parse=self.formula if isprop else self.nat
            p,q=parse(lam[2],[x]+context),parse(lam[2],[y]+context)
            return exact((PE if isprop else E)(p,q),self.contextual(p,q,x,y,eq,isprop))
        if k in ("Eq.refl","Eq.symm","Eq.trans"):
            need(len(a)=={"Eq.refl":2,"Eq.symm":4,"Eq.trans":6}[k],"universal equality proof arity")
            if s.const(a[0],"Nat",()) and s.levels_are(h,(1,)):
                parse,f,refl,sym,trans=nat,E,self.eqr,self.eqs,self.eqt
            elif s.sort(a[0],0) and s.levels_are(h,(1,)):
                parse,f,refl,sym,trans=form,PE,self.per,self.pes,self.pet
            else:raise Blocked("universal equality type unsupported")
            x=parse(a[1])
            if k=="Eq.refl":return exact(f(x,x),refl(x))
            y=parse(a[2])
            if k=="Eq.symm":return exact(f(y,x),sym(x,y,rec(a[3],f(x,y))))
            z=parse(a[3])
            return exact(f(x,z),trans(x,y,z,rec(a[4],f(x,y)),rec(a[5],f(y,z))))
        if k=="And.intro" and len(a)==4 and s.levels_are(h,()):
            p,q=form(a[0]),form(a[1])
            return exact(C(p,q),app("and-i",[p,q],rec(a[2],p),rec(a[3],q)))
        if k in ("And.left","And.right") and len(a)==3 and s.levels_are(h,()):
            p,q=form(a[0]),form(a[1]);left=k=="And.left"
            return exact(p if left else q,app("and-l" if left else "and-r",[p,q],rec(a[2],C(p,q))))
        if k=="True.intro" and not a and s.levels_are(h,()):return exact(("true",),["true-i"])
        if k in ("Eq.mpr","Eq.mp") and len(a)==4 and s.levels_are(h,(0,)):
            p,q=form(a[0]),form(a[1]);e=rec(a[2],PE(p,q))
            if k=="Eq.mp":p,q,e=q,p,self.pes(p,q,e)
            return exact(p,app("peq-mpr",[p,q],e,rec(a[3],q)))
        if k=="id" and len(a)==2 and s.levels_are(h,(0,)):
            p=form(a[0]);return exact(p,rec(a[1],p))
        if h[0]=="const" and s.levels_are(h,()) and h[1] in s.decls:
            if not a:
                f,p=self.theorem(h[1])
                return exact(f,p)
            f,label,binders=self.universal_theorem(h[1])
            need(len(a)==len(binders),"universal application arity")
            sub={};premise_proofs=[];used=self.universal_vars(f)
            for v,j in zip(binders,a):
                if v[0]=="var":sub[v[1]]=nat(j)
                elif v[0]=="pvar":sub[v[1]]=form(j)
                else:
                    used.update(self.universal_vars(v[2]))
                    premise_proofs.extend(rec(j,self.universal_subst(v[2],sub)))
            actual=self.universal_subst(f,sub)
            syntax=sum((syn(sub[v]) for v in ("x","y","u","v","p","q","r","s1") if v in used),[])
            return exact(actual,syntax+premise_proofs+[label])
        raise Blocked("unsupported universal proof head: "+k)

    def theorem(self,name):
        if name in self.memo:return self.memo[name]
        if name in self.failures:raise Blocked(self.failures[name])
        need(name not in self.active,"recursive theorem reference")
        self.active.add(name)
        try:
            k,t,v,ls=self.s.decls[name]
            need(k=="thm" and v is not None and not ls,"not a closed monomorphic theorem with proof")
            f=self.formula(t)
            proof=self.compile(v,f)
            p=self.emit(f,proof)
            self.memo[name]=(f,p)
            return f,p
        except (Blocked,RecursionError) as e:
            self.failures[name]=str(e);raise Blocked(str(e))
        finally:self.active.remove(name)
    def database(self):return self.header+"\n"+"\n".join(self.lines)+"\n"

def base_header():
    full=(ROOT/"strict/metamath/rovgrid-arithmetic.mm").read_text()
    need("calc-1 $p" in full,"arithmetic base boundary")
    return full.split("calc-1 $p",1)[0]

def universal_selftest():
    s=Store();s.levels[1]=("succ",0)
    def node(e):
        j=len(s.exprs);s.exprs[j]=e;return j
    def ap(f,*args):
        for a in args:f=node(("app",f,a))
        return f
    nat=node(("const",("Nat",),()))
    eq=node(("const",("Eq",),(1,)))
    refl=node(("const",("Eq","refl"),(1,)))
    x=node(("bvar",0));y=node(("bvar",1))
    def pi(t):return node(("forallE",nat,t))
    def lam(t):return node(("lam",nat,t))
    good=("universal_test","good")
    bad=("universal_test","bad")
    wrong=("universal_test","wrong_binder")
    s.decls[good]=("thm",pi(ap(eq,nat,x,x)),lam(ap(refl,nat,x)),())
    s.decls[bad]=("thm",pi(pi(ap(eq,nat,x,y))),lam(lam(ap(refl,nat,x))),())
    s.decls[wrong]=("thm",pi(ap(eq,nat,x,x)),ap(refl,nat,x),())
    c=Compiler(s,base_header())
    f,label,binders=c.universal_theorem(good)
    need(f==E(("var","x"),("var","x")) and binders==(("var","x"),),"universal selftest target")
    need(c.lines[-1]==label+" $p |- = x x $= vx refl $.","universal selftest proof")
    for n in (bad,wrong):
        try:c.universal_theorem(n)
        except Blocked:pass
        else:raise AssertionError("accepted invalid universal proof")
    alias=("universal_test","alias")
    alias_ref=node(("const",good,()))
    s.decls[alias]=("thm",s.decls[good][1],alias_ref,())
    need(c.universal_theorem(alias)==c.universal_theorem(good),"universal alias certificate mismatch")
    badalias=("universal_test","badalias")
    s.decls[badalias]=("thm",s.decls[bad][1],alias_ref,())
    try:c.universal_theorem(badalias)
    except Blocked:pass
    else:raise AssertionError("accepted theorem alias of different type")
    prop=node(("sort",0))
    # forall p : Prop, p -> p: p is a wff variable, not a theorem.
    identity=("universal_test","identity")
    inner=node(("forallE",x,y));outer=node(("forallE",prop,inner))
    proof=node(("lam",prop,node(("lam",x,x))))
    s.decls[identity]=("thm",outer,proof,())
    f,label,binders=c.universal_theorem(identity)
    need(f==("pvar","p") and binders[1][0]=="hyp","premise identity target")
    # forall p q : Prop, p -> q is not proved by the p hypothesis.
    badprop=("universal_test","badprop")
    badty=node(("forallE",prop,node(("forallE",prop,node(("forallE",y,y))))))
    badpf=node(("lam",prop,node(("lam",prop,node(("lam",y,x))))))
    s.decls[badprop]=("thm",badty,badpf,())
    try:c.universal_theorem(badprop)
    except Blocked:pass
    else:raise AssertionError("accepted unsupported hypothesis weakening")
    # Check concrete instantiation and the exact arithmetic-rule mapping.
    zero=node(("natVal","0"));two=node(("natVal","2"))
    add=node(("const",("Nat","add"),()))
    az=node(("const",("Nat","add_zero"),()))
    name=("universal_test","add_zero")
    s.decls[name]=("thm",pi(ap(eq,nat,ap(add,x,zero),x)),lam(ap(az,x)),())
    c.universal_theorem(name)
    inst=node(("const",name,()))
    target=E(("add",num(2),num(0)),num(2))
    c.emit(target,c.compile(ap(inst,two),target))
    try:c.compile(ap(inst,two),E(("add",num(2),num(0)),num(0)))
    except Blocked:pass
    else:raise AssertionError("accepted wrong universal instantiation")
    # The Nat order interpretation uses existing strict-order witnesses.
    lt=node(("const",("Nat","lt"),()))
    le=node(("const",("Nat","le"),()))
    succ=node(("const",("Nat","succ"),()))
    zls=node(("const",("Nat","zero_lt_succ"),()))
    zl=node(("const",("Nat","zero_le"),()))
    for suffix,relation,upper,lemma in (("lt",lt,ap(succ,x),zls),("le",le,x,zl)):
        n=("universal_test","order_"+suffix)
        s.decls[n]=("thm",pi(ap(relation,zero,upper)),lam(ap(lemma,x)),())
        f,label,bs=c.universal_theorem(n)
        need(f==("ltN",num(0),("s",("var","x"))),"order interpretation mismatch")
    try:c.compile(ap(zl,two),("ltN",num(2),num(0)))
    except Blocked:pass
    else:raise AssertionError("accepted false order conclusion")
    # Three cases, each explicitly proved, plus an adversarial false case.
    fin=node(("const",("Fin",),()))
    fval=node(("const",("Fin","val"),()))
    three=node(("natVal","3"))
    domain=ap(fin,three)
    expr=ap(fval,three,x)
    formula=ap(eq,nat,expr,expr)
    quant=node(("forallE",domain,formula))
    c.finite_budget=0
    f=c.finite_formula(quant,[])
    need(c.finite_budget==3,"finite case count")
    c.emit(f,c.prove_decided(f))
    falsequant=node(("forallE",domain,ap(eq,nat,expr,zero)))
    c.finite_budget=0
    try:c.prove_decided(c.finite_formula(falsequant,[]))
    except Blocked:pass
    else:raise AssertionError("accepted false finite quantifier")
    # Replay bit arithmetic for 3 XOR 5 = 6, and reject 3 XOR 5 = 7.
    xor=c.finite_xor(8,num(3),num(5))
    c.emit(E(xor,num(6)),c.nat_equal(xor,num(6)))
    try:c.nat_equal(xor,num(7))
    except Blocked:pass
    else:raise AssertionError("accepted false Fin xor")
    order=("ltN",("add",num(2),num(3)),("s",num(5)))
    c.prove_decided(order)
    try:c.prove_decided(("ltN",num(5),num(5)))
    except Blocked:pass
    else:raise AssertionError("accepted false strict order")
    # Capture-avoidance regression: substituting a free bvar 0 under
    # a lambda yields bvar 1, never the inner bound variable bvar 0.
    under=lam(y)
    instantiated=s.inst(under,x)
    need(s.node(s.node(instantiated)[2])==("bvar",1),"capture in core instantiation")
    need(s.node(s.inst(y,two))==("bvar",0),"outer index was not decremented")
    need(s.node(s.inst(x,two))==s.node(two),"failed direct instantiation")
    beta=ap(lam(x),two)
    zeta=node(("letE",nat,two,x))
    need(c.nat(beta)==num(2) and c.nat(zeta)==num(2),"core beta/zeta mismatch")
    eq2=ap(eq,nat,two,two)
    refl2=ap(refl,nat,two)
    letproof=node(("letE",eq2,refl2,x))
    target=E(num(2),num(2))
    c.emit(target,c.compile(letproof,target))
    try:c.compile(letproof,E(num(2),num(0)))
    except Blocked:pass
    else:raise AssertionError("core conversion accepted wrong proof conclusion")
    # Add the positive open proof to both independent preflight databases.
    pre=pathlib.Path("mm-preflight")
    if (pre/"translated.mm").is_file() and (pre/"invalid.mm").is_file():
        for filename in ("translated.mm","invalid.mm"):
            p=pre/filename;data=p.read_text()
            # The synthetic databases are independent compiler instances.
            # Namespace every generated label, including references and
            # local essential hypotheses, before composing certificates.
            import re
            extra=re.sub(r"\bmm-(?:proof|universal|hyp)-[0-9]+(?:-[0-9]+)?\b",
                         lambda m:"preflight-universal-"+m.group(0),"\n".join(c.lines)+"\n")
            def labels(db):
                return re.findall(r"(?m)^([^\s]+)\s+\$(?:a|p|e|f)\s",db)
            old,new=labels(data),labels(extra)
            need(len(old)==len(set(old)) and len(new)==len(set(new))
                 and not set(old).intersection(new),"preflight label collision")
            if filename=="invalid.mm":
                marker=data.index("mm-negative $p")
                data=data[:marker]+extra+data[marker:]
            else:data+=extra
            p.write_text(data)
    print("UNIVERSAL_NAT_POSITIVE_AND_NEGATIVE_PREFLIGHT_PASS",flush=True)

def main():
    universal_selftest()
    p=argparse.ArgumentParser();p.add_argument("export_dir",type=pathlib.Path);p.add_argument("out",type=pathlib.Path);args=p.parse_args()
    src,out=args.export_dir,args.out;out.mkdir(parents=True,exist_ok=True)
    import coverage_gate as gate
    need((src/'commit.txt').read_text().strip()==gate.SOURCE,"wrong source commit")
    need(gate.digest(src/'export.ndjson')==gate.RAW,"wrong export digest")
    scope=read_json(src/"scope.json");cov=read_json(src/"coverage.json")
    need(len(scope)==cov["module_count"]==226,"wrong module scope")
    roots=[];seen_modules=set()
    for line in (src/"export.log").open():
        if line.startswith("MODULE|"):seen_modules.add(line.strip().split("|",1)[1])
        if line.startswith("ROOT|"):roots.append(json.loads(line.split("|",1)[1]))
    need(seen_modules==set(scope),"module manifest mismatch")
    need(len(roots)==cov["root_occurrences"] and all(r["identity_verified"] is True for r in roots),"root identity mismatch")
    need(sorted([r["module"],r["display"]] for r in roots if r["audited"])==cov["audited_rows"],"audited rows mismatch")
    need(len(cov["audited_rows"])==8245,"wrong audited row count")
    store=Store()
    for i,line in enumerate((src/"export.ndjson").open()):
        store.ingest(json.loads(line))
        if i and i%1000000==0:print("PARSED_RECORDS",i,flush=True)
    need(len(store.decls)==cov["exported_declarations"],"declaration count mismatch")
    need(all(tuple(r["name"]) in store.decls for r in roots),"missing source root")
    c=Compiler(store,base_header()); rows=[];translated=[];blocked=collections.Counter()
    for occurrence,root in enumerate(roots):
        name=tuple(root["name"]);k=store.decls[name][0]
        r={**root,"declaration_kind":k,"occurrence":occurrence}
        if not root["audited"]:
            r.update(status="BLOCKED",reason="missing declaration correspondence for "+k)
        else:
            try:
                kind,typ,body,ls=store.decls[name]
                if body is not None and store.node(typ)[0]=="forallE" and store.name(store.head(body)[0])=="of_decide_eq_true":
                    domain=store.node(typ)[1]
                    c.decide_domains[store.name(store.head(domain)[0])]+=1
                if kind=="thm" and body is not None and not ls and store.node(typ)[0]=="forallE" and store.name(store.head(body)[0])=="of_decide_eq_true" and store.name(store.head(store.node(typ)[1])[0])=="Fin":
                    f,p,case_count=c.finite_decision(body,typ)
                    label=c.emit(f,p)[0]
                    r.update(status="CLOSED_FRAGMENT_PROOF",mm_label=label,target=flat(f),
                             interpretation="exhaustive-closed-Fin-conjunction",finite_cases=case_count)
                elif store.node(typ)[0]=="forallE":
                    f,label,binders=c.universal_theorem(name)
                    r.update(status="DEPENDENT_PROOF",mm_label=label,target=flat(f),
                             interpretation="implicit-universal-Nat-Prop-and-explicit-premises",
                             binder_context=[{"kind":v[0],"name":v[1],**({"premise":flat(v[2])} if v[0]=="hyp" else {})} for v in binders])
                else:
                    f,p=c.theorem(name)
                    r.update(status="CLOSED_FRAGMENT_PROOF",mm_label=p[0],target=flat(f))
                translated.append(r)
            except Blocked as e:
                reason=str(e);blocked[reason]+=1
                r.update(status="BLOCKED",reason=reason)
        rows.append(r)
    summary={"source_commit":(src/"commit.txt").read_text().strip(),
             "export_sha256":gate.RAW,
             "blocked_nonproof_rows":sum(not r["audited"] and r["status"]=="BLOCKED" for r in rows),
             "modules":len(scope),"root_occurrences":len(roots),
             "exported_declarations":len(store.decls),"audited_rows":len(cov["audited_rows"]),
             "closed_fragment_rows":sum(r["status"]=="CLOSED_FRAGMENT_PROOF" for r in translated),
             "closed_fragment_unique":len({tuple(r["name"]) for r in translated if r["status"]=="CLOSED_FRAGMENT_PROOF"}),
             "dependent_proof_rows":sum(r["status"]=="DEPENDENT_PROOF" for r in translated),
             "blocked_audited_rows":sum(blocked.values()),
             "nonproof_root_occurrences":sum(not r["audited"] for r in roots),
             "proof_steps_generated":len(c.lines),"blocked_reasons":blocked,
             "proof_heads_encountered":c.used,"binder_blockers":c.binder_blockers,"binder_examples":c.binder_examples,"lambda_examples":c.lambda_examples,"finite_samples":c.finite_samples,"finite_decide_domains":c.decide_domains,"core_reductions":store.core_reductions,"full_semantic_correspondence":False,"full_corpus_status":"BLOCKED"}
    need(summary["closed_fragment_rows"]+summary["dependent_proof_rows"]+summary["blocked_audited_rows"]==summary["audited_rows"],"incomplete audited partition")
    (out/"unit-trace.json").write_text(json.dumps(c.units.trace,indent=2))
    (out/"core-conversions.json").write_text(json.dumps({"counts":store.core_reductions,"sample":store.core_trace,"lean4lean_blobs":{"VExpr.lean":"d21979a0df0e6a51274d36671ddba629f882fc4a","Typing/Basic.lean":"c7ae89a909b77f0e53453ca129fb9238f8ec8ee9"},"semantic_correspondence":"NOT_PROVED"},indent=2))
    (out/"finite-xor-trace.json").write_text(json.dumps(c.finite_trace,indent=2))
    (out/"rows.json").write_text(json.dumps(rows,ensure_ascii=True,indent=2)+"\n")
    (out/"summary.json").write_text(json.dumps(summary,indent=2)+"\n")
    (out/"definition-expansions.json").write_text(json.dumps(c.expansions,indent=2)+"\n")
    (out/"constructor-samples.json").write_text(json.dumps(c.samples,indent=2)+"\n")
    print(json.dumps(summary,indent=2),flush=True)
    print("CONSTRUCTOR_SAMPLES",json.dumps(c.samples),flush=True)
    need(bool(translated),"no actual source proof translated")
    good=c.database()
    (out/"translated.mm").write_text(good)
    # Append a false Nat equality using an actual source proof label.
    chosen=next((r for r in translated if r["status"]=="CLOSED_FRAGMENT_PROOF" and r["target"].startswith("= ")),None)
    need(chosen is not None,"no translated Nat equality for negative control")
    (out/"invalid.mm").write_text(good+"mm-negative $p |- = z b1 z $= "+chosen["mm_label"]+" $.\n")
    (out/"negative-control.json").write_text(json.dumps(chosen,indent=2)+"\n")
if __name__=="__main__":main()
