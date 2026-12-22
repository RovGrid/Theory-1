#!/usr/bin/env python3
"""Fail closed: scoped check results are not full-corpus acceptance evidence."""
import json,pathlib,sys
ROOT=pathlib.Path(__file__).resolve().parents[1]
OUT=ROOT/"strict-evidence"
tools=["LeanDepViz","LeanParanoia","Lean4Checker","SafeVerify","Result-Graph","Metamath","Metamath-Knife","MMVerify"]
blocked=[]
for name in tools:
    p=OUT/(name+"-status.json")
    status=json.loads(p.read_text()).get("status") if p.is_file() else "NOT_RUN"
    print(name,status)
    if status not in {"SCOPED_PASS","SMOKE_PASS"}: blocked.append(name+": "+str(status))
# These are mathematical obligations, not errors to silence in CI.
blocked += [
 "Complete kernel-derived graph covering every required corpus theorem and local hypothesis",
 "Explicit approved-premise policy and discharge of all required bridge obligations",
 "Independent Z3 and SymLean regression of the new chain",
 "Faithful full Lean-to-Metamath translation and semantic correspondence",
 "Metamath verification of the translated ROVGRID corpus (not just fixtures)"
]
for b in blocked: print("BLOCKED:",b)
print("STRICT FULL-CORPUS CLOSURE: NOT VERIFIED")
sys.exit(1)
