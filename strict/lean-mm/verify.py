#!/usr/bin/env python3
import os, pathlib, sys
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[1]))
from run_tools import fetch,run,ROOT
name=sys.argv[1]
dest=fetch(name)
mode=sys.argv[2] if len(sys.argv)>2 else "original"
assert mode in ("original","rewrite")
good=ROOT/("lean-mm-evidence/rewrite.mm" if mode=="rewrite" else "lean-mm-evidence/translated.mm")
bad=ROOT/("lean-mm-evidence/rewrite-invalid.mm" if mode=="rewrite" else "lean-mm-evidence/invalid.mm")
if name=="MMVerify":
    cmd=lambda f:[sys.executable,dest/"mmverify.py",f]
elif name=="Metamath-Knife":
    run(["cargo","build","--release","--locked"],dest)
    cmd=lambda f:[dest/"target/release/metamath-knife","--verify",f]
elif name=="Metamath":
    run(["bash","build.sh"],dest)
    exe=next(p for p in [dest/"metamath",dest/"build/src/metamath"] if p.is_file() and os.access(p,os.X_OK))
    def verify(f):
        return run([exe],stdin=f'set scroll continuous\nread "{f}"\nverify proof *\nexit\n',allow_failure=True)
    p,q=verify(good),verify(bad)
    marker = "all proofs in the database were verified"
    # The CLI also prints that summary after reporting an invalid proof.
    # Require absence of diagnostics on the positive database, and exactly
    # the intended proof-result mismatch (not a parser error) on the negative.
    positive = p.stdout.lower()
    negative = q.stdout.lower()
    assert p.returncode == 0 and marker in positive and "?error" not in positive and "?fatal" not in positive, "positive proof not confirmed"
    assert negative.count("?error") == 1 and "?fatal" not in negative and "?error on line" in negative and 'label "rg-theorem-0", type "$p":' in negative and "does not match the statement being proved" in negative, "negative proof rejection not confirmed"
    print("SCOPED_PASS: conditional Lean proof-term fragment")
    sys.exit(0)
else:
    raise ValueError(name)
run(cmd(good))
assert run(cmd(bad),allow_failure=True).returncode!=0
print("SCOPED_PASS: conditional Lean proof-term fragment")
