#!/usr/bin/env python3
import hashlib,json,pathlib,sys
p=pathlib.Path(sys.argv[1])
scope=json.loads((p/'scope.json').read_text())
old=set(json.loads((p/'old-modules.json').read_text()))
lines=(p/'logs/axioms.log').read_text().splitlines()
assert not any(x.startswith('BLOCK|') for x in lines)
mods=[x.split('|',1)[1] for x in lines if x.startswith('MODULE|')]
assert len(mods)==len(scope)==197 and set(mods)==set(scope)
rows=sorted(x.split('|',3)[1:3] for x in lines if x.startswith('ROW|'))
frozen=[r for r in rows if r[0] in old]
assert len(frozen)==6815,len(frozen)
assert hashlib.sha256(json.dumps(frozen,ensure_ascii=True,separators=(',',':')).encode()).hexdigest()=='48493a98120fe85c0d6fae4f1b171c956075a3c1c5b9ff6c29a4e8295bf9da31'
print('BASELINE_DECLARATION_IDENTITY',len(frozen),'PASS; NEW AUDITED ROWS',len(rows)-len(frozen))
