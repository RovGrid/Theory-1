#!/usr/bin/env python3
import io,json,tempfile
from pathlib import Path
from audit_export_graph import audit
base=[
 {"meta":{"format":{"version":"3.1.0"}}},
 {"in":1,"str":{"pre":0,"str":"x"}},
 {"in":2,"str":{"pre":0,"str":"id"}},
 {"ie":0,"sort":0},
 {"ie":1,"bvar":0},
 {"ie":2,"forallE":{"name":1,"type":0,"body":1,"binderInfo":"default"}},
 {"ie":3,"lam":{"name":1,"type":0,"body":1,"binderInfo":"default"}},
 {"thm":{"name":2,"type":2,"value":3,"levelParams":[],"all":[2]}}
]
# These are parser/graph fixtures only, not a claim that a kernel accepted the term.
def run(rows):
    with tempfile.TemporaryDirectory() as d:
        p=Path(d)/"input.ndjson"
        p.write_text("".join(json.dumps(r)+"\n" for r in rows))
        return audit(p,io.StringIO())
assert run(base)["counts"]["local_binder_nodes"]==2
bad=[
 base[:-1]+[{"thm":{"name":2,"type":2,"value":1,"levelParams":[]}}],
 base[:-1]+[{"thm":{"name":2,"type":999,"value":3,"levelParams":[]}}],
 base[:-1]+[{"axiom":{"name":2,"type":2,"levelParams":[]}}],
 base[:-1]+[{"ie":4,"const":{"name":1,"us":[]}},{"thm":{"name":2,"type":2,"value":4,"levelParams":[]}}],
 base+base[-1:]
]
for rows in bad:
    try:run(rows)
    except (ValueError,KeyError):pass
    else:raise AssertionError("invalid graph accepted")
print("GRAPH CONTROLS: 1 positive + 5 negative; syntax and coverage only")
