#!/usr/bin/env python3
"""Verify positive source certificate and proof-result negative, with pinned engines."""
import pathlib,sys,os,json,subprocess
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[1]))
from run_tools import fetch,ROOT

def run(args, cwd=ROOT, stdin=None, allow_failure=False, timeout=900):
    # Match the shared runner's success/failure contract while allowing this
    # proof bridge's explicit finite build and replay deadlines.
    print("+", *map(str, args), flush=True)
    p = subprocess.run(list(map(str, args)), cwd=cwd, input=stdin, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       timeout=timeout)
    print(p.stdout, flush=True)
    if p.returncode and not allow_failure:
        raise RuntimeError("nonzero exit: " + str(p.returncode))
    return p
name=sys.argv[1];folder=pathlib.Path(sys.argv[2]).resolve()
good,bad=folder/"translated.mm",folder/"invalid.mm"
dest=fetch(name)
if name=="Metamath":
    run(["bash","build.sh"],dest,timeout=3600)
    exe=next(p for p in [dest/"metamath",dest/"build/src/metamath"] if p.is_file() and os.access(p,os.X_OK))
    def verify(f):
        return run([exe],stdin=f'set scroll continuous\nread "{f}"\nverify proof *\nexit\n',allow_failure=True,timeout=7200)
    p,q=verify(good),verify(bad)
    positive,negative=p.stdout.lower(),q.stdout.lower()
    assert p.returncode==0 and "all proofs in the database were verified" in positive and "?error" not in positive and "?fatal" not in positive
    assert negative.count("?error")==1 and "?fatal" not in negative and 'label "mm-negative", type "$p"' in negative and "does not match the statement being proved" in negative
elif name in ("Metamath-Knife","MMVerify"):
    if name=="Metamath-Knife":
        run(["cargo","build","--release","--locked"],dest,timeout=3600)
        cmd=lambda f:[dest/"target/release/metamath-knife","--verify",f]
    else:cmd=lambda f:[sys.executable,dest/"mmverify.py",f]
    run(cmd(good),timeout=7200)
    q=run(cmd(bad),allow_failure=True,timeout=7200)
    assert q.returncode!=0,"false proof not rejected"
    assert "mm-negative" in q.stdout or "proof" in q.stdout.lower(),"negative proof diagnostic missing"
else:raise ValueError(name)
print("CLOSED_FRAGMENT_VERIFIED",name,folder.name)
