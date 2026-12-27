#!/usr/bin/env python3
from pathlib import Path
import json
root=Path(__file__).resolve().parent
m=json.loads((root/'Audit/Combined/CombinedSourceManifest.json').read_text())
lines=(root/'combined_build/logs/axioms.log').read_text().splitlines()
modules=[x.split('|',1)[1] for x in lines if x.startswith('MODULE|')]
assert len(modules)==len(m) and set(modules)==set(m), (len(modules),set(m)-set(modules))
assert not any(x.startswith('BLOCK|') for x in lines)
rows=[x for x in lines if x.startswith('ROW|')]
assert len(rows)==6531, len(rows)
print('FROZEN_SCOPE_AUDIT',len(modules),len(rows),'PASS')
