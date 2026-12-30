#!/usr/bin/env python3
"""Use the unchanged strict checker. A failure is a failure, not a scope waiver."""
import importlib.util,json,subprocess
from pathlib import Path
spec=importlib.util.spec_from_file_location("runner","strict/run_tools.py")
r=importlib.util.module_from_spec(spec);spec.loader.exec_module(r)
bins=r.build_lean("LeanParanoia")
for module in ["RuntimePositive","RuntimeNegative"]:
    target=r.LIB/"ROVGRID"/(module+".olean")
    target.parent.mkdir(parents=True,exist_ok=True)
    r.run(["lake","env","lean","-o",target,"ROVGRID/"+module+".lean"])
rows={}
def check(ns,n):
    full=ns+"."+n
    p=r.run(["lake","env",bins/"paranoia",full],allow_failure=True,timeout=1200)
    (r.OUT/(n+".log")).write_text(p.stdout)
    try: data=json.loads(p.stdout.strip().splitlines()[-1])
    except Exception: data={"parse_error":True}
    rows[full]={"exit":p.returncode,"result":data}
    (r.OUT/"runtime-results.json").write_text(json.dumps(rows,indent=2)+"\n")
    return p.returncode,data
positive="ROVGRID.RuntimePositive"
negative="ROVGRID.RuntimeNegative"
target="ROVGRID.StrictCandidate"
def accepted(result):
    code,data=result
    return code==0 and data.get("success") is True
def rejected(result,kinds):
    code,data=result
    return code==1 and data.get("success") is False and bool(set(data.get("failures",{}))&set(kinds))
baseline=accepted(check(positive,"basic"))
for n in ["intRefl","ratRefl","intAdd","ratAdd"]: check(positive,n)
controls=[rejected(check(negative,n),k) for n,k in [
    ("forged",["CustomAxioms"]),("forged_transitive",["CustomAxioms"]),
    ("admitted",["Sorry"]),("unsafe_root",["Unsafe"]),
    ("native_eval",["NativeComputation","CustomAxioms"]),
    ("coreName",["Unsafe","CustomAxioms"])]]
targets=[accepted(check(target,n)) for n in [
    "derived_cyclotomic","derived_triangular","derived_face_compatibility","constructed_chain"]]
ok=baseline and all(controls) and all(targets)
print("ORIGINAL_RUNTIME_TARGETS",targets,"CONTROLS",controls,"PASS",ok,flush=True)
raise SystemExit(0 if ok else 1)
