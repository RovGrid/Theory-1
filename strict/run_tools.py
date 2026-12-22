#!/usr/bin/env python3
"""Attempt each pinned checker on the current proof or on explicit smoke fixtures.
A smoke or build result is never promoted to a full mathematical certificate.
"""
import json, os, pathlib, subprocess, sys
ROOT=pathlib.Path(__file__).resolve().parents[1]
OUT=ROOT/"strict-evidence"
OUT.mkdir(exist_ok=True)
LOCK=json.loads((ROOT/"strict/tools.lock.json").read_text())
TOOLS={t["name"]:t for t in LOCK["tools"]}
SOURCES=pathlib.Path(os.environ.get("RUNNER_TEMP",str(ROOT/".strict-tools")))/"rovgrid-tools"
SOURCES.mkdir(parents=True,exist_ok=True)
LIB=ROOT/".lake/build/lib/lean"
def run(args, cwd=ROOT, stdin=None, allow_failure=False):
    print("+",*map(str,args),flush=True)
    p=subprocess.run(list(map(str,args)),cwd=cwd,input=stdin,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=900)
    print(p.stdout,flush=True)
    if p.returncode and not allow_failure: raise RuntimeError("nonzero exit: "+str(p.returncode))
    return p
def fetch(name):
    t=TOOLS[name]; dest=SOURCES/name
    if not dest.exists():
        run(["git","init",dest])
        run(["git","remote","add","origin","https://github.com/"+t["repo"]+".git"],dest)
        run(["git","fetch","--depth","1","origin",t["revision"]],dest)
        run(["git","checkout","--detach","FETCH_HEAD"],dest)
    actual=run(["git","rev-parse","HEAD"],dest).stdout.strip()
    if actual!=t["revision"]: raise RuntimeError("revision mismatch")
    return dest
def build_lean(name):
    dest=fetch(name)
    # Port the checker, never downgrade the ROVGRID project.
    (dest/"lean-toolchain").write_text(LOCK["project_toolchain"]+"\n")
    run(["lake","update","--keep-toolchain"],dest)
    run(["lake","build"],dest)
    manifest=dest/"lake-manifest.json"
    if manifest.exists(): (OUT/(name+"-manifest.json")).write_text(manifest.read_text())
    return dest/".lake/build/bin"
def lean_tool(name):
    if name=="Lean4Checker":
        run(["lake","env","leanchecker","strict.StrictChain"])
        return "SCOPED_PASS"
    bins=build_lean(name)
    if name=="Result-Graph":
        run(["lake","env",bins/"result-graph","--root","strict.StrictChain","--json",OUT/"result-graph.json","--stats"])
        run(["lake","env",bins/"result-graph","--root","ROVGRID_V13_IntegratedChain","--json",OUT/"result-graph-baseline.json","--stats"])
        for f in ["result-graph.json","result-graph-baseline.json"]:
            if not (OUT/f).stat().st_size: raise RuntimeError("empty graph")
    elif name=="LeanDepViz":
        run(["lake","env",bins/"depviz","--roots","strict.StrictChain","--json-out",OUT/"depviz.json","--dot-out",OUT/"depviz.dot"])
        if not (OUT/"depviz.json").stat().st_size: raise RuntimeError("empty graph")
    elif name=="LeanParanoia":
        for n in ["derived_triangular","derived_cyclotomic","derived_face_compatibility","constructed_chain"]:
            p=run(["lake","env",bins/"paranoia","ROVGRID.StrictCandidate."+n])
            if not json.loads(p.stdout.strip().splitlines()[-1]).get("success"): raise RuntimeError("checker did not certify theorem")
    elif name=="SafeVerify":
        # Compile the independently frozen reference source, then compare its declarations.
        target=OUT/"reference"; target.mkdir(exist_ok=True)
        source=target/"ROVGRID_V13_IntegratedChain.lean"
        source.write_text(run(["git","show",LOCK["baseline"]+":ROVGRID_V13_IntegratedChain.lean"]).stdout)
        ref=target/"ROVGRID_V13_IntegratedChain.olean"
        run(["lake","env","lean","-o",ref,source])
        report=OUT/"safeverify.json"
        run(["lake","env",bins/"safe_verify","--save",report,ref,LIB/"ROVGRID_V13_IntegratedChain.olean"])
        rows=json.loads(report.read_text())
        if not isinstance(rows,list) or not rows or any(r.get("failureMode") is not None for r in rows):
            raise RuntimeError("missing or failed reference comparisons")
    else: raise RuntimeError("unknown checker")
    return "SCOPED_PASS"
def mm_tool(name):
    dest=fetch(name)
    good=ROOT/"strict/metamath/valid.mm"; bad=ROOT/"strict/metamath/invalid.mm"
    if name=="MMVerify":
        cmd=lambda f:[sys.executable,dest/"mmverify.py",f]
    elif name=="Metamath-Knife":
        run(["cargo","build","--release","--locked"],dest)
        cmd=lambda f:[dest/"target/release/metamath-knife","--verify",f]
    else:
        run(["bash","build.sh"],dest)
        exes=[p for p in (dest/"build").rglob("metamath") if p.is_file() and os.access(p,os.X_OK)]
        if not exes: raise RuntimeError("metamath executable not found")
        def verify(f):
            return run([exes[0]],stdin=f"read {f}\nverify proof *\nexit\n",allow_failure=True)
        p=verify(good); q=verify(bad)
        if p.returncode or "?Error" in p.stdout or "verified" not in p.stdout.lower():
            raise RuntimeError("positive fixture not confirmed")
        if not q.returncode and "?Error" not in q.stdout: raise RuntimeError("invalid proof not rejected")
        return "SMOKE_PASS"
    run(cmd(good))
    p=run(cmd(bad),allow_failure=True)
    if not p.returncode: raise RuntimeError("invalid proof not rejected by exit status")
    return "SMOKE_PASS"
def main():
    name=sys.argv[1]
    report={"tool":name,"status":"BLOCKED","scope":"candidate or abstract smoke only"}
    try:
        report["status"]=mm_tool(name) if name in ["Metamath","Metamath-Knife","MMVerify"] else lean_tool(name)
    except Exception as e:
        report["detail"]=str(e)
        print("BLOCKED:",e,flush=True)
    finally:
        (OUT/(name+"-status.json")).write_text(json.dumps(report,indent=2)+"\n")
    return int(report["status"]=="BLOCKED")
if __name__=="__main__": sys.exit(main())
