#!/usr/bin/env python3
from pathlib import Path
import json
root=Path(__file__).resolve().parent
audit=root/'Audit/Combined'
old=json.loads((audit/'CombinedSourceManifest.json').read_text())
m=json.loads((audit/'ReleaseSourceManifest.json').read_text())
expected=json.loads((audit/'ReleaseNamedTheorems.json').read_text())
assert len(old)==165 and len(m)==176 and all(m[n]==v for n,v in old.items())
lines=(root/'combined_build/logs/axioms.log').read_text().splitlines()
modules=[x.split('|',1)[1] for x in lines if x.startswith('MODULE|')]
assert len(modules)==len(m) and set(modules)==set(m)
assert not any(x.startswith('BLOCK|') for x in lines)
rows=[x.split('|',3) for x in lines if x.startswith('ROW|')]
assert sum(x[1] in old for x in rows)==6531
for n,decls in expected.items():
    for d in decls:
        assert any(x[1]==n and x[2].split('.')[-1]==d for x in rows),(n,d)
print('RELEASE_SCOPE_AUDIT',len(modules),len(rows),'PASS')
