#!/usr/bin/env python3
import os, pathlib, sys
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[1]))
from run_tools import fetch,run,ROOT
name=sys.argv[1]
dest=fetch(name)
good=ROOT/"lean-mm-evidence/translated.mm"
bad=ROOT/"lean-mm-evidence/invalid.mm"
if name=="MMVerify":
    cmd=lambda f:[sys.executable,dest/"mmverify.py",f]
elif name=="Metamath-Knife":
    run(["cargo","build","--release","--locked"],dest)
    cmd=lambda f:[dest/"target/release/metamath-knife","--verify",f]
elif name=="Metamath":
    run(["bash","build.sh"],dest)
    exe=next(p for p in [dest/"metamath",dest/"build/src/metamath"] if p.is_file() and os.access(p,os.X_OK))
    def verify(f):
        return run([exe],stdin=f'read "{f}"\nverify proof *\nexit\n',allow_failure=True)
    p,q=verify(good),verify(bad)
    marker="all proofs in the database were verified"
    assert p.returncode==0 and marker in p.stdout.lower()
    assert marker not in q.stdout.lower() and "rg-theorem-0" in q.stdout.lower() and ("error" in q.stdout.lower() or "does not match" in q.stdout.lower())
    print("SCOPED_PASS: conditional Lean proof-term fragment")
    sys.exit(0)
else:
    raise ValueError(name)
run(cmd(good))
assert run(cmd(bad),allow_failure=True).returncode!=0
print("SCOPED_PASS: conditional Lean proof-term fragment")
