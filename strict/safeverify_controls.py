#!/usr/bin/env python3
"""Run actual SafeVerify positive/negative controls; no proof policy exemptions."""
from pathlib import Path
import json, os, subprocess, sys
BIN=Path(sys.argv[1]).resolve()
ROOT=Path(sys.argv[2]).resolve()
ROOT.mkdir(parents=True, exist_ok=True)
env=os.environ.copy()
env["LEAN_PATH"]=str(ROOT)
def run(cmd, cwd, log):
    p=subprocess.run([str(a) for a in cmd],cwd=cwd,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=180)
    log.write_text(p.stdout)
    print(p.stdout,flush=True)
    return p
(ROOT/"Required.lean").write_text("import Init\ndef required : Nat := 42\n")
p=run(["lean","-DwarningAsError=true","-o","Required.olean","Required.lean"],ROOT,ROOT/"required-compile.log")
assert p.returncode==0
fixtures={
 "ref":"import Init\ntheorem safeTest : True := True.intro\n",
 "good":"import Init\ntheorem safeTest : True := True.intro\n",
 "bad":"import Init\ntheorem safeTest : (1 : Nat) = 1 := rfl\n",
 "axiom":"import Init\naxiom added : True\ntheorem safeTest : True := added\n",
 "importref":"import Required\ntheorem safeTest : True := True.intro\n",
 "leakref":"import Init\ntheorem safeTest : True := True.intro\ntheorem targetOnly : True := True.intro\n",
 "defref":"import Init\ndef safeValue : Nat := 42\n",
 "defbad":"import Init\ndef safeValue : Nat := 43\n",
}
for name,src in fixtures.items():
 d=ROOT/name;d.mkdir(exist_ok=True);(d/"Control.lean").write_text(src)
 p=run(["lean","-DwarningAsError=true","-o","Control.olean","Control.lean"],d,d/"compile.log")
 assert p.returncode==0,name
tests=[
 ("positive","ref","good",0,"SafeVerify check passed",None,None),
 ("type","ref","bad",1,"theorem type mismatch","safeTest","thmType"),
 ("axiom","ref","axiom",1,"disallowed axioms","safeTest","axioms"),
 ("missing-import","importref","good",1,"missing 1 transitive imports",None,None),
 ("no-target-leak","leakref","good",1,"targetOnly","targetOnly","notFound"),
 ("def-mismatch","defref","defbad",1,"definition type or value mismatch","safeValue","defnCheck"),
]
receipt=[]
for label,ref,sub,code,marker,declaration,failure in tests:
 report=ROOT/(label+".json")
 p=run([BIN,"--verbose","--save",report,ROOT/ref/"Control.olean",ROOT/sub/"Control.olean"],ROOT,ROOT/(label+".log"))
 assert p.returncode==code and marker in p.stdout,(label,p.returncode)
 if declaration is not None:
  rows=dict(json.loads(report.read_text()))
  assert rows[declaration]["failureMode"]==failure,(label,rows)
  if label=="no-target-leak":assert rows[declaration]["solutionInfo"] is None
 if code==0:
  rows=json.loads(report.read_text())
  assert rows and all(x[1]["failureMode"] is None and x[1]["targetInfo"] is not None and x[1]["solutionInfo"] is not None for x in rows)
 receipt.append({"test":label,"expected_exit":code,"actual_exit":p.returncode,"pass":True})
(ROOT/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
print("6/6 SafeVerify controls PASS")
