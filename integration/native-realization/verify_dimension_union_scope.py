#!/usr/bin/env python3
"""Keep every previous source and audit gate, then require the new named proofs."""
import json,pathlib,sys,tempfile,subprocess,re
p=pathlib.Path(sys.argv[1])
here=pathlib.Path(__file__).resolve().parent
scope=json.loads((p/'scope.json').read_text())
assert len(scope)==227 and 'DimensionClosure' in scope
lines=(p/'logs/axioms.log').read_text().splitlines()
assert not any(x.startswith('BLOCK|') for x in lines)
mods=[x.split('|',1)[1] for x in lines if x.startswith('MODULE|')]
assert len(mods)==227 and set(mods)==set(scope)
base=[x for x in lines if x!='MODULE|DimensionClosure' and not x.startswith('ROW|DimensionClosure|')]
old_rows=[x for x in base if x.startswith('ROW|')]
assert len(old_rows)==8245,len(old_rows)
with tempfile.TemporaryDirectory() as d:
    q=pathlib.Path(d);(q/'logs').mkdir()
    (q/'scope.json').write_text(json.dumps({k:v for k,v in scope.items() if k!='DimensionClosure'}))
    (q/'old-modules.json').write_bytes((p/'old-modules.json').read_bytes())
    (q/'logs/axioms.log').write_text('\n'.join(base)+'\n')
    subprocess.run([sys.executable,str(here/'verify_bindu_union_scope.py'),str(q)],check=True)
prefix='ROVGRID.DimensionClosure.'
names=set()
for line in lines:
    if not line.startswith('ROW|DimensionClosure|'):continue
    _,_,name,axioms=line.split('|',3)
    assert name.startswith(prefix) and name not in names,line
    names.add(name)
    assert re.fullmatch(r'#?\[[^\]]*\]',axioms.strip()),line
    assert {s.strip() for s in axioms.strip().lstrip('#').strip('[]').split(',') if s.strip()} <= {'propext','Classical.choice','Quot.sound'},line
src=here.parents[1]/scope['DimensionClosure']['path']
expected={prefix+n for n in re.findall(r'(?m)^#print axioms (\w+)\s*$',src.read_text())}
assert len(expected)==22 and expected<=names,(expected-names,len(expected))
print('EXACT_8245_BASE_ROWS_PASS; DIMENSION_NAMED_THEOREMS',len(expected),'TOTAL_DIMENSION_AUDITED_ROWS',len(names))
