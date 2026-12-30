#!/usr/bin/env python3
"""Audit Lean 4.36 exporter 3.1 DAG, not a replacement kernel or MM proof.
Edges are typed: declaration-to-expression, expression-to-expression/name,
recursor-rule, inductive package. Keep binder nodes and original expression IDs.
The exact NDJSON is the authority for local types, universes and binder names.
"""
import argparse, collections, hashlib, json, pathlib
from array import array

ALLOWED = {("propext",), ("Classical","choice"), ("Quot","sound")}
def require(ok, msg):
    if not ok: raise ValueError(msg)
def audit(src, graph):
    names={0:()}; name_ids={():0}; levels={0}
    depths=array("I")
    decls={}; referenced=set(); counts=collections.Counter()
    digest=hashlib.sha256(); meta=None
    def emit(row):
        graph.write(json.dumps(row,separators=(",",":"))+"\n")
    def nref(n):
        require(n in names,("unknown name",n))
        return n
    def lref(n):
        require(n in levels,("unknown universe",n))
        return n
    def eref(n):
        require(isinstance(n,int) and 0<=n<len(depths),("unknown expression",n))
        return n
    def declref(n):
        nref(n); referenced.add(n); return n
    def dec(kind,v):
        n=nref(v["name"]); t=eref(v["type"])
        require(n not in decls,("duplicate declaration",names[n]))
        require(depths[t]==0,("open declaration type",names[n],depths[t]))
        for p in v["levelParams"]: nref(p)
        require(not v.get("isUnsafe",False),("unsafe declaration",names[n]))
        if kind=="axiom":
            require(names[n] in ALLOWED,("unapproved axiom",names[n]))
        row={"kind":"declaration","decl_kind":kind,"name":n,"type":t,
             "levelParams":v["levelParams"]}
        if kind in ("def","opaque","thm"):
            val=eref(v["value"])
            require(depths[val]==0,("open declaration value",names[n],depths[val]))
            row["value"]=val
        if "all" in v:
            row["mutual_names"]=[nref(x) for x in v["all"]]
        if kind=="types":
            row["constructors"]=[declref(x) for x in v["ctors"]]
            for x in v["all"]: declref(x)
        if kind=="ctors": row["inductive"]=declref(v["induct"])
        if kind=="recs":
            for x in v["all"]: declref(x)
            row["rules"]=[]
            for r in v["rules"]:
                rhs=eref(r["rhs"])
                require(depths[rhs]==0,("open recursor rhs",names[n]))
                row["rules"].append({"ctor":declref(r["ctor"]),"rhs":rhs,"nfields":r["nfields"]})
        decls[n]=kind;counts["declarations"]+=1;counts[kind]+=1
        emit(row)
    with open(src,"rb") as f:
        for raw in f:
            digest.update(raw); obj=json.loads(raw)
            if "meta" in obj:
                require(meta is None,"duplicate metadata"); meta=obj["meta"]
                require(meta["format"]["version"]=="3.1.0","unknown export format")
                emit(obj);continue
            require(meta is not None,"missing export metadata")
            if "in" in obj:
                n=obj["in"];v=obj.get("str",obj.get("num"))
                require(n not in names and v is not None,"invalid name")
                parent=nref(v["pre"])
                name=names[parent]+(v["str"] if "str" in v else v["i"],)
                require(name not in name_ids,("duplicate name",name))
                names[n]=name;name_ids[name]=n;emit(obj)
            elif "il" in obj:
                n=obj["il"];require(n not in levels,"duplicate level")
                if "succ" in obj:lref(obj["succ"])
                elif "max" in obj or "imax" in obj:
                    for p in obj.get("max",obj.get("imax")):lref(p)
                elif "param" in obj:nref(obj["param"])
                else:raise ValueError(("unknown level",obj))
                levels.add(n);emit(obj)
            elif "ie" in obj:
                n=obj["ie"];require(n==len(depths),("nonconsecutive expression",n))
                kinds=set(obj)-{"ie"};require(len(kinds)==1,("unknown expression shape",obj))
                k=next(iter(kinds));v=obj[k];d=0
                if k=="bvar":
                    require(isinstance(v,int) and v>=0,"invalid bound variable");d=v+1
                elif k=="sort":lref(v)
                elif k=="const":
                    declref(v["name"])
                    for u in v["us"]:lref(u)
                elif k=="app":d=max(depths[eref(v[x])] for x in ("fn","arg"))
                elif k in ("lam","forallE","letE"):
                    nref(v["name"]); d=max(depths[eref(v["type"])],max(0,depths[eref(v["body"])]-1))
                    if k=="letE":d=max(d,depths[eref(v["value"])])
                    counts["local_binder_nodes"]+=1;counts[k]+=1
                elif k=="proj":
                    declref(v["typeName"]);d=depths[eref(v["struct"])]
                elif k=="mdata":d=depths[eref(v["expr"])]
                elif k in ("natVal","strVal"):counts[k]+=1
                else:raise ValueError(("unsupported expression",k))
                depths.append(d);counts["expressions"]+=1
                # Exact source IDs and local scope depth, not a flattened name-only graph.
                emit(dict(obj,required_binder_depth=d))
            elif "inductive" in obj:
                for k in ("types","ctors","recs"):
                    for v in obj["inductive"][k]:dec(k,v)
            else:
                require(len(obj)==1,("unknown record",obj))
                k,v=next(iter(obj.items()))
                require(k in ("axiom","def","opaque","thm","quot"),("unknown declaration",k))
                dec(k,v)
    require(meta is not None and counts["declarations"]>0,"empty export")
    if counts["natVal"]:referenced.add(name_ids[("Nat",)])
    if counts["strVal"]:
        referenced.update(name_ids[n] for n in (("Char","ofNat"),("String","ofList")))
    require(referenced<=decls.keys(),("missing referenced declarations",[names[n] for n in referenced-decls.keys()][:20]))
    return {"source_sha256":digest.hexdigest(),"format":meta["format"]["version"],
            "counts":dict(counts),"declared_names":len(decls),
            "referenced_names":len(referenced),"syntactic_graph_closed":True,
            "axioms":[list(names[n]) for n,k in decls.items() if k=="axiom"],
            "scope":"export DAG and bound-variable scope only; premise semantics and MM translation not certified",
            "full_corpus_verified":False}
def main():
    p=argparse.ArgumentParser();p.add_argument("export");p.add_argument("output");a=p.parse_args()
    out=pathlib.Path(a.output);out.mkdir(parents=True,exist_ok=True)
    import gzip
    with gzip.open(out/"dependency-graph.ndjson.gz","wt",encoding="utf-8") as f:
        result=audit(a.export,f)
    (out/"graph-receipt.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))
if __name__=="__main__":main()
