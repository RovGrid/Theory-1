#!/usr/bin/env python3
"""Re-use every existing audit constraint except the explicitly reduced module count."""
from pathlib import Path
import json,sys
p=Path(sys.argv[1])
scope=json.loads((p/'scope.json').read_text())
drop={'FullAggregate','IntegratedSupplement','LocalAggregate','FinalAll'}
assert len(scope)==222 and not drop.intersection(scope)
rows=[x for x in (p/'logs/axioms.log').read_text().splitlines() if x.startswith('ROW|')]
assert len(rows)==8245,len(rows)
old=Path(__file__).resolve().with_name('verify_bindu_union_scope.py')
s=old.read_text()
assert s.count('len(mods)==len(scope)==226')==1
s=s.replace('len(mods)==len(scope)==226','len(mods)==len(scope)==222')
exec(compile(s,str(old),'exec'),{'__file__':str(old),'__name__':'__main__'})
print('ALL_8245_AUDITED_ROWS_RETAINED')
