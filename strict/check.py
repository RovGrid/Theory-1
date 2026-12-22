#!/usr/bin/env python3
"""Fail-closed staging gate. No claim of full verification until adapters exist."""
import json, pathlib, re, shutil, subprocess, sys
ROOT=pathlib.Path(__file__).resolve().parents[1]
LOCK=json.loads((ROOT/"strict/tools.lock.json").read_text())
def run(*args):
    return subprocess.run(args,cwd=ROOT,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
def audit():
    blockers=[]
    baseline=LOCK["baseline"]
    # Freeze every tracked Lean proof source in the verified revision.
    ls=run("git","ls-tree","-r","--name-only",baseline)
    if ls.returncode:
        blockers.append("Verified baseline unavailable")
    else:
        frozen=[f for f in ls.stdout.splitlines() if f.endswith(".lean")]
        for f in frozen:
            d=run("git","diff","--exit-code",baseline,"--",f)
            if d.returncode:
                blockers.append("Frozen proof changed or missing: "+f)
    if not shutil.which("lake"):
        blockers.append("Lean toolchain absent: candidate not verified")
    else:
        p=run("lake","env","lean","-DwarningAsError=true","strict/StrictChain.lean")
        print(p.stdout)
        if p.returncode:
            blockers.append("Lean candidate compilation failed (or dependencies absent)")
        else:
            names=["derived_triangular","derived_cyclotomic","derived_face_compatibility","constructed_chain"]
            for name in names:
                if not re.search(r"ROVGRID\.StrictCandidate\."+name+r"['\s].*(depends on axioms:|does not depend on any axioms)",p.stdout):
                    blockers.append("Missing axiom audit: "+name)
            if re.search(r"sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler",p.stdout):
                blockers.append("Forbidden proof dependency")
    for t in LOCK["tools"]:
        if t["toolchain"] and t["toolchain"] != LOCK["project_toolchain"]:
            blockers.append(t["name"]+": upstream toolchain mismatch; port/rebuild and audit required")
    # These obligations are deliberately unresolved. A successful local compile
    # or the historical three workflows cannot replace them.
    blockers.extend([
        "Kernel-derived full dependency graph and local-hypothesis policy not integrated",
        "SafeVerify reference/signature replay not integrated",
        "Strict candidate independent Z3 and SymLean verification not integrated",
        "Metamath translations and semantic correspondence not established",
        "All three Metamath verifier executions and negative controls not established",
        "Full-corpus declared bridge obligations not yet discharged"])
    for b in blockers: print("BLOCKED:",b)
    print("STRICT CLOSURE: NOT VERIFIED")
    return 1
if __name__=="__main__":
    sys.exit(audit())
