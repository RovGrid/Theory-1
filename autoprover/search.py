#!/usr/bin/env python3
"""One fixed goal, two distinct attempts, no commits or retry workflows."""
import hashlib, json, os, pathlib, re, shutil, signal, subprocess, time
ROOT=pathlib.Path.cwd()
HERE=ROOT/"autoprover"
OUT=pathlib.Path(os.environ["AUTOPROVER_OUT"])
OUT.mkdir(parents=True,exist_ok=True)
LIB=ROOT/".lake/build/lib/lean"
ALLOWED={"propext","Classical.choice","Quot.sound"}
def run(args, timeout, log):
    print("+",*map(str,args),flush=True)
    p=subprocess.Popen(list(map(str,args)),cwd=ROOT,stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,text=True,start_new_session=True)
    try: out,_=p.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        os.killpg(p.pid,signal.SIGKILL)
        out,_=p.communicate()
        out+="\nTIMEOUT\n"
        (OUT/log).write_text(out)
        return 124,out
    (OUT/log).write_text(out)
    print(out,flush=True)
    return p.returncode,out
def compile_dependencies():
    visited=set()
    def visit(module):
        if module in visited: return
        visited.add(module)
        source=ROOT/(module.replace(".","/")+".lean")
        if not source.is_file(): return # library dependency, resolved by Lake
        for line in source.read_text().splitlines():
            m=re.match(r"^\s*(?:public\s+)?import\s+([\w.]+)",line)
            if m: visit(m.group(1))
        target=LIB/(module.replace(".","/")+".olean")
        target.parent.mkdir(parents=True,exist_ok=True)
        rc,_=run(["lake","env","lean","-DwarningAsError=true","-o",target,source],180,"build-"+module+".log")
        if rc: raise RuntimeError("Dependency build blocked: "+module)
    for module in ["ROVGRID_V13_IntegratedChain","strict.StrictChain"]: visit(module)
def axiom_check(text):
    for line in text.splitlines():
        if "'ROVGRID.AutoProver.triangular_parameter_unique'" not in line: continue
        if "does not depend on any axioms" in line: return True
        m=re.search(r"depends on axioms:\s*\[([^]]*)\]",line)
        if m: return {a.strip() for a in m.group(1).split(",") if a.strip()}<=ALLOWED
    return False
def main():
    result={"status":"BLOCKED","scope":"one fixed bridge, experimental","attempts":[]}
    try:
        # Copy of the project on an ephemeral runner only.
        rc,_=run(["lake","update","--keep-toolchain"],600,"install.log")
        if rc: raise RuntimeError("Lake dependency install failed")
        rc,_=run(["lake","exe","cache","get"],600,"cache.log")
        if rc: raise RuntimeError("Mathlib cache retrieval failed")
        rc,_=run(["lake","build","Hammer"],900,"hammer-build.log")
        if rc: raise RuntimeError("Hammer build failed")
        if (ROOT/"lake-manifest.json").exists(): shutil.copy2(ROOT/"lake-manifest.json",OUT/"lake-manifest.json")
        # Match the verified main workflow: Archive is outside Mathlib's
        # umbrella import and needs an explicit build target.
        rc,_=run(["lake","build","Archive.Wiedijk100Theorems.PerfectNumbers"],600,"archive-build.log")
        if rc: raise RuntimeError("Archive dependency build failed")
        compile_dependencies()
        template=(HERE/"Goal.lean.in").read_text()
        assert template.count("__SEARCH_TACTIC__")==1
        result["goal_sha256"]=hashlib.sha256(template.encode()).hexdigest()
        deadline=time.monotonic()+900
        # Each attempt has a fixed statement and a different search strategy.
        strategies=[
            ("hammer_seeded","hammer [ROVGRID.StrictCandidate.derived_triangular, ROVGRID.V13Integrated.shell_to_dynamic] {parallelism := false, aesopPremises := 0, duperPremisesShort := 0, duperPremisesLong := 0, grindPremises := 0, smtPremises := 0}"),
            ("hammer_local","hammer [ROVGRID.StrictCandidate.derived_triangular, ROVGRID.V13Integrated.shell_to_dynamic] {parallelism := false}")
        ]
        path=ROOT/"AutoProverCandidate.lean"
        for name,tactic in strategies:
            remaining=int(deadline-time.monotonic())
            if remaining<=0: break
            src=template.replace("__SEARCH_TACTIC__",tactic)
            path.write_text(src)
            (OUT/(name+".lean")).write_text(src)
            target=LIB/"AutoProverCandidate.olean"
            target.unlink(missing_ok=True)
            rc,log=run(["lake","env","lean","-o",target,path],min(420,remaining),name+".log")
            ok=rc==0 and axiom_check(log) and target.is_file()
            result["attempts"].append({"name":name,"exit":rc,"axioms_ok":ok})
            if ok:
                remaining=int(deadline-time.monotonic())
                if remaining<=0: break
                rc,_=run(["lake","env","leanchecker","AutoProverCandidate"],min(60,remaining),"replay.log")
                if rc==0:
                    result["status"]="CANDIDATE_PASS"
                    shutil.copy2(path,OUT/"verified-candidate.lean")
                    break
        else:
            result["status"]="UNPROVEN"
        if result["status"]=="BLOCKED": result["status"]="UNPROVEN"
    except Exception as e:
        result["detail"]=str(e)
    finally:
        (OUT/"result.json").write_text(json.dumps(result,indent=2)+"\n")
        print(json.dumps(result,indent=2),flush=True)
    # Unproved search goals are expected research outcomes, not production failures.
    return 1 if result["status"]=="BLOCKED" else 0
if __name__=="__main__": raise SystemExit(main())
