#!/usr/bin/env python3
"""Actual Lean proof-term fragment, with explicit undisclosed-to-MM dependencies."""
import hashlib, json, pathlib

OUT = pathlib.Path("lean-mm-evidence")
rows = json.loads((OUT/"kernel-terms.json").read_text())
atoms, terms = {}, {}
def symbol(table, prefix, obj):
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":"))
    k = prefix + hashlib.sha256(raw.encode()).hexdigest()
    if k in table and table[k] != obj:
        raise ValueError("hash collision")
    table[k] = obj
    return k

def formula(f):
    if f[0]=="atom": return [symbol(atoms,"p",f[1])]
    if f[0]=="and": return ["and"]+formula(f[1])+formula(f[2])
    if f[0]=="eq": return ["eq"]+[symbol(terms,"t",x) for x in f[1:]]
    raise ValueError("unknown formula")

def ts(*xs):
    return ["syn-"+symbol(terms,"t",x) for x in xs]

def syntax(f):
    if f[0]=="atom": return ["syn-"+symbol(atoms,"p",f[1])]
    if f[0]=="and": return syntax(f[1])+syntax(f[2])+["syn-and"]
    if f[0]=="eq": return ts(*f[1:])+["syn-eq"]
    raise ValueError("unknown syntax")

def require(c,msg):
    if not c: raise ValueError(msg)

def compile_tree(node,deps):
    k,f,ch=node["kind"],node["type"],node["children"]
    formula(f)
    if k=="theorem-reference":
        name=node["dependency"]
        require(bool(name) and not ch,"invalid theorem reference")
        key=json.dumps([name,f],sort_keys=True)
        if key not in deps: deps[key]=("hyp-"+str(len(deps)+1),name,f)
        return [deps[key][0]]
    if k=="and-intro":
        require(len(ch)==2 and f==["and",ch[0]["type"],ch[1]["type"]],"conjunction mismatch")
        return syntax(f[1])+syntax(f[2])+compile_tree(ch[0],deps)+compile_tree(ch[1],deps)+[k]
    if k in ("and-left","and-right"):
        require(len(ch)==1 and ch[0]["type"][0]=="and","not conjunction")
        a,b=ch[0]["type"][1:]
        require(f==(a if k=="and-left" else b),"projection mismatch")
        return syntax(a)+syntax(b)+compile_tree(ch[0],deps)+[k]
    if k=="eq-refl":
        require(not ch and f[0]=="eq" and f[2]==f[3],"reflexivity mismatch")
        return ts(f[1],f[2])+[k]
    if k=="eq-symm":
        require(len(ch)==1 and ch[0]["type"][0]=="eq","not equality")
        ty,x,y=ch[0]["type"][1:]
        require(f==["eq",ty,y,x],"symmetry mismatch")
        return ts(ty,x,y)+compile_tree(ch[0],deps)+[k]
    if k=="eq-trans":
        require(len(ch)==2 and all(c["type"][0]=="eq" for c in ch),"not equality")
        ty,x,y=ch[0]["type"][1:]
        ty2,y2,z=ch[1]["type"][1:]
        require(ty==ty2 and y==y2 and f==["eq",ty,x,z],"transitivity mismatch")
        return ts(ty,x,y,z)+compile_tree(ch[0],deps)+compile_tree(ch[1],deps)+[k]
    raise ValueError("unsupported Lean constructor: "+k)

base = """$( ROVGRID actual proof-term fragment. Dependencies are essential hypotheses.
Opaque atom/term symbols map to exact Lean ASTs, not a full foundation translation. $)
$c wff tm |- and eq $.
$v p q t x y z $.
fp $f wff p $.
fq $f wff q $.
ft $f tm t $.
fx $f tm x $.
fy $f tm y $.
fz $f tm z $.
syn-and $a wff and p q $.
syn-eq $a wff eq t x y $.
OPEN_SCOPE
 ap $e |- p $.
 aq $e |- q $.
 and-intro $a |- and p q $.
$}
OPEN_SCOPE
 aa $e |- and p q $.
 and-left $a |- p $.
 and-right $a |- q $.
$}
eq-refl $a |- eq t x x $.
OPEN_SCOPE
 es $e |- eq t x y $.
 eq-symm $a |- eq t y x $.
$}
OPEN_SCOPE
 et1 $e |- eq t x y $.
 et2 $e |- eq t y z $.
 eq-trans $a |- eq t x z $.
$}
""".replace("OPEN_SCOPE",chr(36)+"{")
reports,blocks=[],[]
for i,row in enumerate(rows):
    deps={}
    try:
        require(row["statement"]==row["trace"]["type"],"actual theorem statement mismatch")
        proof=compile_tree(row["trace"],deps)
        fs=formula(row["statement"])
        ren={d[0]:f"h{i}-{j}" for j,d in enumerate(deps.values())}
        hs=[f"{ren[d[0]]} $e |- {' '.join(formula(d[2]))} $." for d in deps.values()]
        label=f"rg-theorem-{i}"
        ps=[ren.get(p,p) for p in proof]
        blocks.append((chr(36)+"{\n"+"\n".join(hs)+f"\n{label} $p |- {' '.join(fs)} $= {' '.join(ps)} $.\n$}}\n",label,fs))
        reports.append({"name":row["name"],"label":label,"status":"CONDITIONAL_TRANSLATION" if deps else "CLOSED_FRAGMENT_TRANSLATION","dependencies":[{"name":d[1],"statement":d[2]} for d in deps.values()]})
    except ValueError as e:
        reports.append({"name":row["name"],"status":"BLOCKED","reason":str(e)})
(OUT/"translation-report.json").write_text(json.dumps(reports,indent=2))
require(bool(blocks) and reports[0]["status"]=="CONDITIONAL_TRANSLATION","required aggregate was not translated")
require(len(reports[0]["dependencies"])==6,"unexpected aggregate dependency frontier")
header=base+"\n"
for table,typ in ((atoms,"wff"),(terms,"tm")):
    for name in sorted(table):
        header+=f"$c {name} $.\nsyn-{name} $a {typ} {name} $.\n"
good=header+"".join(b[0] for b in blocks)
(OUT/"translated.mm").write_text(good)
_,label,fs=blocks[0]
bad=good.replace(f"{label} $p |- {' '.join(fs)} $=",f"{label} $p |- {' '.join(formula(rows[0]['statement'][1]))} $=",1)
require(bad!=good,"missing negative control")
(OUT/"invalid.mm").write_text(bad)
(OUT/"ast-map.json").write_text(json.dumps({"atoms":atoms,"terms":terms},indent=2))
print(json.dumps(reports,indent=2))
print("CONDITIONAL LEAN TERM TRANSLATION ONLY; untranslated dependencies remain open")
