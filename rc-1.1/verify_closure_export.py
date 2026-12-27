#!/usr/bin/env python3
"""Check exact root coverage and explicit axiom policy for Lean 4.36.0 NDJSON."""
import collections,json,pathlib,sys
p=pathlib.Path(sys.argv[1])
manifest=json.loads((p/'scope.json').read_text())
roots={}
occurrences=[]
modules=[]
for line in (p/'export.log').open():
    if line.startswith('MODULE|'): modules.append(line.strip().split('|',1)[1])
    if line.startswith('ROOT|'):
        r=json.loads(line.split('|',1)[1])
        k=tuple(r['name'])
        assert r['identity_verified'] is True, ('unverified identity',r)
        if k in roots:
            old=roots[k]
            assert (old['display'],old['audited'])==(r['display'],r['audited']), ('inconsistent root',k)
        else:
            roots[k]=r
        occurrences.append(r)
assert len(modules)==len(manifest) and set(modules)==set(manifest)
assert roots and all(r['module'] in manifest for r in occurrences)
names={0:()}
found=set()
axioms=set()
n=0
def declaration(v,kind):
    global n
    name=names[v['name']]
    n+=1
    if name in roots: found.add(name)
    if kind=='axiom': axioms.add(name)
with (p/'export.ndjson').open() as f:
    for line in f:
        obj=json.loads(line)
        if 'in' in obj:
            v=obj.get('str',obj.get('num'))
            assert v is not None and obj['in'] not in names
            names[obj['in']]=names[v['pre']]+(v['str'] if 'str' in v else v['i'],)
        for kind in ('axiom','def','opaque','thm','quot'):
            if kind in obj: declaration(obj[kind],kind)
        if 'inductive' in obj:
            for key in ('types','ctors','recs'):
                for v in obj['inductive'][key]: declaration(v,key)
assert found==set(roots),('missing roots',list(set(roots)-found)[:20])
assert axioms <= {('propext',),('Classical','choice'),('Quot','sound')},axioms
rows=sorted((r['module'],r['display']) for r in occurrences if r['audited'])
assert rows
receipt={'module_count':len(modules),'root_count':len(roots),'root_occurrences':len(occurrences),'repeated_root_occurrences':len(occurrences)-len(roots),'exported_declarations':n,'export_bytes':(p/'export.ndjson').stat().st_size,'axioms':[list(a) for a in sorted(axioms)],'audited_rows':rows}
(p/'coverage.json').write_text(json.dumps(receipt,indent=2)+'\n')
print({k:v for k,v in receipt.items() if k!='audited_rows'},flush=True)
