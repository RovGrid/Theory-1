#!/usr/bin/env python3
"""Original strict checker, isolated fixtures, complete receipts; never waive a failure."""
import importlib.util,json,traceback
from pathlib import Path
spec=importlib.util.spec_from_file_location("runner","strict/run_tools.py")
r=importlib.util.module_from_spec(spec);spec.loader.exec_module(r)
rows={}
def persist():
    (r.OUT/"runtime-results.json").write_text(json.dumps(rows,indent=2)+"\n")
def check(bins,ns,n):
    full=ns+"."+n
    try:
        p=r.run(["lake","env",bins/"paranoia",full],allow_failure=True,timeout=1200)
        (r.OUT/(n+".log")).write_text(p.stdout)
        data=json.loads(p.stdout.strip().splitlines()[-1])
        if not isinstance(data,dict) or type(data.get("success")) is not bool or not isinstance(data.get("failures"),dict):
            raise ValueError("malformed checker receipt")
        row={"exit":p.returncode,"result":data}
    except Exception as e:
        row={"error":str(e),"traceback":traceback.format_exc()}
    rows[full]=row
    persist()
    return row
def accepted(row):
    return row.get("exit")==0 and row.get("result",{}).get("success") is True and not row["result"]["failures"]
def rejected(row,kinds):
    failures=row.get("result",{}).get("failures",{})
    return row.get("exit")==1 and row.get("result",{}).get("success") is False and "KernelRejection" not in failures and "Replay" not in failures and bool(set(failures)&set(kinds))
def main():
    bins=r.build_lean("LeanParanoia")
    generated=[]
    try:
        for module in ["RuntimePositive","RuntimeNegative"]:
            source=Path("ROVGRID")/(module+".lean")
            if source.exists(): raise RuntimeError("fixture would overwrite a source: "+str(source))
            text=Path("strict/fixtures")/(module+".lean.txt")
            source.write_text(text.read_text())
            generated.append(source)
            target=r.LIB/"ROVGRID"/(module+".olean")
            target.parent.mkdir(parents=True,exist_ok=True)
            r.run(["lake","env","lean","-o",target,source])
        positive="ROVGRID.RuntimePositive"
        negative="ROVGRID.RuntimeNegative"
        target="ROVGRID.StrictCandidate"
        baseline=accepted(check(bins,positive,"basic"))
        # Valid arithmetic and coreName probes are diagnostics, not forged proofs.
        arithmetic={n:check(bins,positive,n) for n in ["intRefl","ratRefl","intAdd","ratAdd"]}
        core=check(bins,negative,"coreName")
        core_runtime_rejection=rejected(core,["Unsafe","CustomAxioms"])
        controls={n:rejected(check(bins,negative,n),k) for n,k in [
            ("forged",["CustomAxioms"]),("forged_transitive",["CustomAxioms"]),
            ("admitted",["Sorry"]),("unsafe_root",["Unsafe"]),
            ("native_eval",["NativeComputation","CustomAxioms"])]}
        targets={n:accepted(check(bins,target,n)) for n in [
            "derived_cyclotomic","derived_triangular","derived_face_compatibility","constructed_chain"]}
        ok=baseline and core_runtime_rejection and all(controls.values()) and all(targets.values())
        verdict={"scope":"four strict candidate roots; not full corpus",
                 "baseline":baseline,"known_core_runtime_rejection":core_runtime_rejection,
                 "arithmetic_diagnostics":{n:accepted(v) for n,v in arithmetic.items()},
                 "negative_controls":controls,"targets":targets,"pass":ok}
        (r.OUT/"runtime-verdict.json").write_text(json.dumps(verdict,indent=2)+"\n")
        print("ORIGINAL_RUNTIME_VERDICT",json.dumps(verdict),flush=True)
        return 0 if ok else 1
    finally:
        for source in generated: source.unlink(missing_ok=True)
if __name__=="__main__": raise SystemExit(main())
