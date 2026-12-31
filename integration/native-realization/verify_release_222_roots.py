#!/usr/bin/env python3
"""Require exact root-occurrence multiset and source scope preservation against the proven export."""
import collections,hashlib,json,pathlib,sys
p,b=map(pathlib.Path,sys.argv[1:3])
drop={'FullAggregate','IntegratedSupplement','LocalAggregate','FinalAll'}
assert (b/'commit.txt').read_text().strip()=='158d5fa7fea6e1a24f0ccd83ed8b0da7e72f2d07'
def ledger(path):
    h=hashlib.sha256(); roots=[]; modules=[]
    for line in (path/'export.log').open():
        if line.startswith('MODULE|'):modules.append(line.strip().split('|',1)[1])
        if line.startswith('ROOT|'):
            r=json.loads(line.split('|',1)[1])
            assert r['identity_verified'] is True
            canon=json.dumps({k:r[k] for k in ('audited','display','identity_verified','module','name')},ensure_ascii=False,separators=(',',':'))
            h.update(('ROOT|'+canon+'\n').encode())
            roots.append(canon)
    return roots,modules,h.hexdigest()
a,am,ah=ledger(b)
c,cm,ch=ledger(p)
assert ah=='510ae14132914ea5e4754fcccbbbfe9c19b39771741c872637fe94da4950e078',ah
assert len(am)==len(set(am))==226 and len(cm)==len(set(cm))==222
assert set(am)-drop==set(cm) and drop<=set(am)
assert len(a)==len(c)==9975
assert collections.Counter(a)==collections.Counter(c),'Root occurrence identity changed'
assert sum(json.loads(r)['audited'] for r in c)==8245
assert len({json.dumps(json.loads(r)['name']) for r in c})==9971
old=json.loads((b/'scope.json').read_text())
new=json.loads((p/'scope.json').read_text())
assert set(old)-drop==set(new)
t=json.loads((p/'source-transport.json').read_text())
assert set(t['rewritten_imports_only'])=={'Integrated','AllTogether','MasterAll'}
for n,v in new.items():
    if n not in t['rewritten_imports_only']: assert v==old[n],n
    else:
        assert t['rewritten_imports_only'][n]['original_sha256']==old[n]['sha256']
        assert t['rewritten_imports_only'][n]['new_sha256']==v['sha256']
report=json.loads((p/'coverage.json').read_text())
assert report['module_count']==222 and report['root_occurrences']==9975 and report['root_count']==9971
assert len(report['audited_rows'])==8245
assert report['exported_declarations']==69855,report['exported_declarations']
result={'modules':222,'root_occurrences':9975,'unique_roots':9971,'audited_rows':8245,
        'exported_declarations':69855,'root_occurrence_multiset_equal':True,
        'old_ordered_root_sha256':ah,'new_ordered_root_sha256':ch}
(p/'contraction-receipt.json').write_text(json.dumps(result,indent=2)+'\n')
print('EXACT_222_CONTRACTION_PASS',result)
