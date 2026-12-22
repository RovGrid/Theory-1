#!/usr/bin/env python3
"""Kernel audit of the new constructed chain, plus deliberately invalid controls."""
import pathlib, re, subprocess, tempfile
ROOT=pathlib.Path(__file__).resolve().parents[1]
BASE="231f37c09168906d89ddf737f685e567786a666c"
OUT=ROOT/"strict-evidence"
OUT.mkdir(exist_ok=True)
LIB=ROOT/".lake/build/lib/lean"
def run(args, *, expect=0, log=None):
    p=subprocess.run(args,cwd=ROOT,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(p.stdout,flush=True)
    if log: (OUT/log).write_text(p.stdout)
    if (p.returncode==0)!=(expect==0): raise RuntimeError(f"Unexpected exit {p.returncode}: {args}")
    return p.stdout
def compile_module(path,mod,log):
    target=LIB/(mod.replace(".","/")+".olean")
    target.parent.mkdir(parents=True,exist_ok=True)
    return run(["lake","env","lean","-DwarningAsError=true","-o",str(target),path],log=log)
def check_axioms(log,names):
    allowed={"propext","Classical.choice","Quot.sound"}
    for name in names:
        line=next((l for l in log.splitlines() if "'"+name+"'" in l and
            ("depends on axioms:" in l or "does not depend on any axioms" in l)),None)
        if line is None: raise RuntimeError("Missing axiom report: "+name)
        if "does not depend on any axioms" in line: continue
        m=re.search(r"\[([^]]*)\]",line)
        if not m or not {s.strip() for s in m.group(1).split(",") if s.strip()}<=allowed:
            raise RuntimeError("Unauthorized axiom: "+line)
def main():
    frozen=run(["git","ls-tree","-r","--name-only",BASE]).splitlines()
    files=[f for f in frozen if f.endswith(".lean")]
    if not files: raise RuntimeError("Empty frozen baseline")
    run(["git","diff","--exit-code",BASE,"--",*files])
    log=compile_module("strict/StrictChain.lean","strict.StrictChain","native-axioms.log")
    check_axioms(log,["ROVGRID.StrictCandidate."+n for n in
        ["derived_triangular","derived_cyclotomic","derived_face_compatibility","constructed_chain"]])
    compile_module("ROVGRID_V13_IntegratedChain.lean","ROVGRID_V13_IntegratedChain","integrated.log")
    compile_module("ROVGRID/StrictCandidate.lean","ROVGRID.StrictCandidate","paranoia-shim.log")
    run(["lake","env","leanchecker","strict.StrictChain"],log="kernel-replay.log")
    run(["lake","env","leanchecker","ROVGRID_V13_IntegratedChain"],log="kernel-replay-baseline.log")
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        p=pathlib.Path(tmp)/"Invalid.lean"
        p.write_text("import Mathlib\nexample : (1 : Nat) = 2 := by decide\n")
        run(["lake","env","lean",str(p)],expect=1,log="negative-invalid.log")
        p.write_text("import Mathlib\naxiom forbidden : False\ntheorem forged : False := forbidden\n#print axioms forged\n")
        bad=run(["lake","env","lean",str(p)],log="negative-axiom.log")
        try: check_axioms(bad,["forged"])
        except RuntimeError: pass
        else: raise RuntimeError("Axiom policy failed negative control")
    print("NATIVE CANDIDATE AND NEGATIVE CONTROLS: PASS (scoped)")
if __name__=="__main__": main()
