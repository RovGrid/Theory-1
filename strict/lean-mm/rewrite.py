#!/usr/bin/env python3
"""Translate the actual Eq.mpr/id/congrArg chains, inline known source bodies.
The target is a single-sorted equational logical fragment, not Lean's dependent
type theory. Typed source expressions remain in the export and AST map.
"""
import hashlib, json, pathlib, re, functools
OUT=pathlib.Path("lean-mm-evidence")
rows=json.loads((OUT/"kernel-terms.json").read_text())
roots={r["name"]:r for r in rows}
leaf_types={r["name"]:r["rawStatement"] for r in json.loads((OUT/"dependency-types.json").read_text())}
for r in rows:
    def gather(t):
        if t["kind"]=="theorem-reference":
            name=t["dependency"]
            if name not in roots and name not in leaf_types:
                leaf_types[name]=t["rawType"]
        for c in t["children"]: gather(c)
    gather(r["trace"])
atoms={}
def require(c,msg):
    if not c: raise ValueError(msg)
def head(e):
    a=[]
    while e[0]=="app":
        a.append(e[2]);e=e[1]
    return e,list(reversed(a))
def cname(e):
    return e[1].lstrip(chr(96)) if e[0]=="const" else ""
def nat_lit(e):
    if e[0]=="lit" and e[1].startswith("Lean.Literal.natVal "):
        return int(e[1].split()[-1])
    return None
def num(n):
    require(n>=0,"negative natural")
    return ("z",) if n==0 else ("b1" if n%2 else "b0",num(n//2))
def val(t):
    if t==("z",): return 0
    if t[0] in ("b0","b1"):
        v=val(t[1])
        return None if v is None else 2*v+int(t[0]=="b1")
    return None
def atom(e):
    k="rw-c"+hashlib.sha256(json.dumps(e,separators=(",",":")).encode()).hexdigest()
    require(k not in atoms or atoms[k]==e,"hash collision")
    atoms[k]=e
    return (k,)
def subst(e,x):
    # The five source contexts are first-order lambda bodies. Reject nested
    # binders rather than performing capture-unsafe substitution.
    if e[0]=="bvar":
        require(e[1]==0,"nonlocal bound variable")
        return x
    if e[0]=="app": return ["app",subst(e[1],x),subst(e[2],x)]
    require(e[0] in ("const","sort","lit"),"unsupported context node "+e[0])
    return e
def term(e):
    h,a=head(e); k=cname(h)
    if h[0]=="lam" and a:
        b=subst(h[3],a[0])
        for x in a[1:]: b=["app",b,x]
        return term(b)
    if k=="Eq" and len(a)==3: return ("=",term(a[1]),term(a[2]))
    if k=="And" and len(a)==2: return ("and",term(a[0]),term(a[1]))
    if k=="OfNat.ofNat" and len(a)==3 and cname(a[0])=="Nat":
        ih,ia=head(a[2]);v=nat_lit(a[1])
        require(cname(ih)=="instOfNatNat" and ia==[a[1]] and v is not None,"unrecognized natural numeral instance")
        return num(v)
    ops={"HMul.hMul":("mul","instHMul","instMulNat"),"HSub.hSub":("sub","instHSub","instSubNat"),"HAdd.hAdd":("add","instHAdd","instAddNat")}
    if k in ops and len(a)==6 and all(cname(x)=="Nat" for x in a[:3]):
        op,inst,base=ops[k];ih,ia=head(a[3])
        require(cname(ih)==inst and len(ia)==2 and cname(ia[0])=="Nat" and cname(ia[1])==base,"unrecognized natural operator instance")
        return (op,term(a[4]),term(a[5]))
    if e[0]=="app": return ("app",term(e[1]),term(e[2]))
    return atom(e)
def flat(t): return " ".join([t[0]]+[flat(x) for x in t[1:]])
def eq(a,b): return ("=",a,b)
def syn(t):
    labels={"z":"tz","b0":"tb0","b1":"tb1","s":"ts","add":"ta","mul":"tmul",
            "sub":"rw-syn-sub","app":"rw-syn-app","and":"rw-syn-and","=":"rw-syn-eq"}
    return sum((syn(x) for x in t[1:]),[])+[labels.get(t[0],"syn-"+t[0])]
def app(label,ts,*proofs): return sum((syn(t) for t in ts),[])+sum(proofs,[])+[label]
def refl(t): return app("refl",[t])
def trans(a,b,c,p,q): return app("trans",[a,b,c],p,q)
def sym(a,b,p): return app("sym",[a,b],p)
def mpr(p,q,e,h): return app("rw-mpr",[p,q],e,h)
def congr(a,b,ps):
    require(a[0]==b[0] and len(a)==len(b),"context shape mismatch")
    op=a[0]
    if len(a)==2:
        require(op in ("b0","b1","s"),"unsupported unary congruence")
        return app("cong-"+op,[a[1],b[1]],ps[0])
    require(len(a)==3 and op in ("add","mul","sub","app","and","="),"unsupported binary congruence")
    label="cong-"+op if op in ("add","mul") else "rw-cong-"+("eq" if op=="=" else op)
    return app(label,[a[1],b[1],a[2],b[2]],*ps)
def contextual(a,b,x,y,p):
    if a==b: return refl(a)
    if a==x and b==y: return p
    require(a[0]==b[0] and len(a)==len(b) and len(a)>1,"rewrite is not structural substitution")
    return congr(a,b,[contextual(i,j,x,y,p) for i,j in zip(a[1:],b[1:])])
# Independent natural-number conversion proofs, not conversion assumptions.
# These use the existing binary numeral database and a natural subtraction
# rule whose premise is an addition equality (therefore nonnegative).
@functools.lru_cache(None)
def normalize(t):
    v=val(t)
    if len(t)==1 or (v is not None and t==num(v)): return t,refl(t)
    op=t[0]; children=[normalize(c) for c in t[1:]]
    mid=(op,)+tuple(c[0] for c in children)
    p=congr(t,mid,[c[1] for c in children])
    a=mid[1]; b=mid[2] if len(mid)==3 else None
    va=val(a);vb=val(b) if b is not None else None
    r=None; rw=None
    if op=="b0" and a==("z",):
        r=("z",);rw=app("zero-even",[])
    elif op=="s" and va is not None:
        if va==0:r=num(1);rw=app("succ-z",[])
        elif va%2==0:r=("b1",a[1]);rw=app("succ-0",[a[1]])
        else:r=("b0",("s",a[1]));rw=app("succ-1",[a[1]])
    elif op=="add" and va is not None and vb is not None:
        if vb==0:r=a;rw=app("add-rz",[a])
        elif va==0:r=b;rw=app("add-lz",[b])
        else:
            i,j=va%2,vb%2;c=("add",a[1],b[1])
            r=("b0",("s",c)) if i+j==2 else ("b1",c) if i+j==1 else ("b0",c)
            rw=app("add-"+str(i)+str(j),[a[1],b[1]])
    elif op=="mul" and va is not None and vb is not None:
        if vb==0:r=num(0);rw=app("mul-rz",[a])
        elif va==0:r=num(0);rw=app("mul-lz",[b])
        elif vb%2==0:r=("b0",("mul",a,b[1]));rw=app("mul-0",[a,b[1]])
        else:r=("add",a,("b0",("mul",a,b[1])));rw=app("mul-1",[a,b[1]])
    elif op=="sub" and va is not None and vb is not None:
        require(va>=vb,"truncated subtraction is not supported")
        r=num(va-vb); target,proof=normalize(("add",b,r))
        require(target==a,"subtraction addition witness mismatch")
        rw=app("rw-sub-by-add",[a,b,r],proof)
    if rw is None:return mid,p
    p=trans(t,mid,r,p,rw)
    tail,q=normalize(r)
    return tail,trans(t,r,tail,p,q)
def align(expected,actual,proof):
    if expected==actual:return proof
    a,p=normalize(expected);b,q=normalize(actual)
    require(a==b,"unsupported definitional conversion (not discharged)")
    return mpr(expected,actual,trans(expected,a,actual,p,sym(actual,b,q)),proof)
def compile(e,expected,deps,active=()):
    h,a=head(e);k=cname(h)
    if k=="Eq.mpr" and len(a)==4:
        p,q=term(a[0]),term(a[1])
        pr=mpr(p,q,compile(a[2],eq(p,q),deps,active),compile(a[3],q,deps,active))
        return align(expected,p,pr)
    if k=="id" and len(a)==2:
        p=term(a[0]);return align(expected,p,compile(a[1],p,deps,active))
    if k=="congrArg" and len(a)==6:
        require(a[4][0]=="lam","unsupported congrArg function")
        x,y=term(a[2]),term(a[3])
        require(a[4][2]==a[0],"congrArg domain type mismatch")
        p,q=term(subst(a[4][3],a[2])),term(subst(a[4][3],a[3]))
        pr=contextual(p,q,x,y,compile(a[5],eq(x,y),deps,active))
        return align(expected,eq(p,q),pr)
    if k=="Eq.refl" and len(a)==2:
        t=term(a[1]);return align(expected,eq(t,t),refl(t))
    if k=="And.intro" and len(a)==4:
        p,q=term(a[0]),term(a[1])
        pr=app("rw-and-intro",[p,q],compile(a[2],p,deps,active),compile(a[3],q,deps,active))
        return align(expected,("and",p,q),pr)
    if not a and k in roots:
        require(k not in active,"cycle in source proofs")
        r=roots[k];actual=term(r["rawStatement"])
        pr=compile(r["trace"]["rawProof"],actual,deps,active+(k,))
        return align(expected,actual,pr)
    if not a and k in leaf_types:
        actual=term(leaf_types[k])
        if k not in deps:deps[k]=("H"+str(len(deps)),actual)
        require(deps[k][1]==actual,"inconsistent dependency type")
        return align(expected,actual,[deps[k][0]])
    raise ValueError("unsupported proof head: "+str(h[:2]))
base="""$( Rewrite fragment: source Eq.mpr, congrArg, id, And.intro, Eq.refl.
Single-sorted equality and application interpretation; typed AST retained.
No unconditional source theorem axioms. Natural subtraction is restricted
to the addition-witness rule. $)
$c sub app and $.
rw-syn-sub $a tm sub x y $.
rw-syn-app $a tm app x y $.
rw-syn-and $a tm and x y $.
rw-syn-eq $a tm = x y $.
SCOPE
 rw-sub-h $e |- = add y u x $.
 rw-sub-by-add $a |- = sub x y u $.
$}
SCOPE
 rw-mpr-e $e |- = x y $.
 rw-mpr-h $e |- y $.
 rw-mpr $a |- x $.
$}
SCOPE
 rw-and-h1 $e |- x $.
 rw-and-h2 $e |- y $.
 rw-and-intro $a |- and x y $.
$}
""".replace("SCOPE",chr(36)+"{")
for op in ("sub","app","and","="):
    label="rw-cong-"+("eq" if op=="=" else op)
    base+=chr(36)+"{\n"+f" {label}-h1 $e |- = x y $.\n {label}-h2 $e |- = u v $.\n {label} $a |- = {op} x u {op} y v $.\n"+"$}\n"
reports=[];blocks=[];conclusions=[]
for i,r in enumerate(rows):
    deps={}
    expected=term(r["rawStatement"])
    try:
        proof=compile(r["trace"]["rawProof"],expected,deps,(r["name"],))
        ren={d[0]:f"rw-h{i}-{j}" for j,d in enumerate(deps.values())}
        hs=[f"{ren[d[0]]} $e |- {flat(d[1])} $." for d in deps.values()]
        label=f"rg-theorem-{i}"
        blocks.append(chr(36)+"{\n"+"\n".join(hs)+f"\n{label} $p |- {flat(expected)} $= "+" ".join(ren.get(p,p) for p in proof)+" $.\n"+"$}\n")
        conclusions.append(expected)
        reports.append({"name":r["name"],"status":"CONDITIONAL_TRANSLATION" if deps else "CLOSED_FRAGMENT_TRANSLATION","dependencies":list(deps),"proof_steps":len(proof)})
    except ValueError as e:
        reports.append({"name":r["name"],"status":"BLOCKED","reason":str(e)})
(OUT/"rewrite-report.json").write_text(json.dumps(reports,indent=2))
print(json.dumps(reports,indent=2))
require(len(blocks)==len(rows)==7,"not all seven source bodies translated")
arith=pathlib.Path("strict/metamath/rovgrid-arithmetic.mm").read_text()
header=arith+"\n"+base
for a in sorted(atoms):header+=f"$c {a} $.\nsyn-{a} $a tm {a} $.\n"
good=header+"".join(blocks)
(OUT/"rewrite.mm").write_text(good)
require(conclusions[0][0]=="and","expected aggregate conjunction")
bad=good.replace("rg-theorem-0 $p |- "+flat(conclusions[0])+" $=","rg-theorem-0 $p |- "+flat(conclusions[0][1])+" $=",1)
require(bad!=good,"negative control missing")
(OUT/"rewrite-invalid.mm").write_text(bad)
(OUT/"rewrite-ast-map.json").write_text(json.dumps({"atoms":atoms,"source_leaf_types":leaf_types},indent=2))
print("REWRITE FRAGMENT ONLY: all seven bodies translated; primitive source dependencies remain explicit")
