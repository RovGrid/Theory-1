#!/usr/bin/env python3
"""Check exact open frontier and real proof bodies; never claim full MM closure."""
import json
from pathlib import Path
p=Path("lean-mm-evidence")
rows=json.loads((p/"rewrite-report.json").read_text())
leaves=json.loads((p/"leaf-kernel-terms.json").read_text())
expected={
"ROVGRID.EulerTotient.phi136","ROVGRID.EulerTotient.phi888",
"ROVGRID.EulerTotient.phi1024","ROVGRID.EulerTotient.codon_count",
"ROVGRID.EulerTotient.mutation_edges","ROVGRID.Hopf160Concrete.rank_P",
"ROVGRID.Hopf160Concrete.rank_Q",
"ROVGRID.EulerTotient.double_euler_closure._proof_1_1"}
def verify(rows,leaves):
    assert len(rows)==7 and len({r["name"] for r in rows})==7
    assert len(leaves)==len(expected) and {r["name"] for r in leaves}==expected
    assert all(r["status"]=="CONDITIONAL_TRANSLATION" for r in rows)
    assert {d for r in rows for d in r["dependencies"]}==expected
    assert all(r["rawStatement"] and r["rawProof"] and r["directConstants"] for r in leaves)
    return {"scope":"raw proof export, not semantic translation","open_frontier":sorted(expected),"exported_bodies":len(leaves),"full_corpus_verified":False}
r=verify(rows,leaves)
for a,b in [(rows[:-1],leaves),(rows,leaves[:-1]),(rows,[dict(x,rawProof=[]) for x in leaves])]:
    try: verify(a,b)
    except AssertionError: pass
    else: raise RuntimeError("negative frontier control accepted")
(p/"leaf-frontier-audit.json").write_text(json.dumps(r,indent=2)+"\n")
print(json.dumps(r,indent=2))
