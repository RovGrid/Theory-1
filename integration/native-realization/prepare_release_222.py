#!/usr/bin/env python3
"""Contract four import-only vertices of the immutable 226-module corpus."""
from pathlib import Path
import hashlib,json,re,subprocess,sys
here=Path(__file__).resolve().parent
repo=here.parents[1]
out=Path(sys.argv[1]).resolve()
subprocess.run([sys.executable,str(here/'prepare_bindu_union.py'),str(out)],check=True)
p=out/'scope.json'
old=json.loads(p.read_text())
assert len(old)==226
drop={
 'FullAggregate':['FullMathematics','FullGeometry','FullAtlas'],
 'IntegratedSupplement':['Mathematics','Geometry','Theology'],
 'LocalAggregate':['LocalMathematics','LocalGeometry','LocalAtlas'],
 'FinalAll':['AllTogether','AuthorUpdates'],
}
for n,v in old.items():
    assert hashlib.sha256((out/(n+'.lean')).read_bytes()).hexdigest()==v['sha256'],n
for n,deps in drop.items():
    actual=(out/(n+'.lean')).read_text().splitlines()
    assert actual==['import '+d for d in deps],(n,actual)
    assert set(deps)==set(old[n]['dependencies'])
    assert all(d in old and d not in drop for d in deps)
scope={k:dict(v) for k,v in old.items() if k not in drop}
assert len(scope)==222
def expand(d):
    return drop.get(d,[d])
def rewrite_imports(s):
    def sub(m):
        line=m[0]
        words=m[2].split()
        if not any(w in drop for w in words):return line
        assert all(re.fullmatch(r'[A-Za-z0-9_.]+',w) for w in words),line
        return '\n'.join(m[1]+d for w in words for d in expand(w))
    return re.sub(r'(?m)^((?:public |private |meta )?import[ \t]+)([^\r\n]+)$',sub,s)
def imported(s):
    return [w for m in re.finditer(r'(?m)^(?:public |private |meta )?import[ \t]+([^\r\n]+)$',s)
            for w in m[1].split('--',1)[0].split()]
changed={}
for n,v in scope.items():
    f=out/(n+'.lean')
    before=f.read_bytes()
    s=before.decode('utf-8')
    after=rewrite_imports(s)
    deps=imported(after)
    assert not set(deps)&set(drop),(n,deps)
    expected={x for d in old[n]['dependencies'] for x in expand(d)}
    # Original metadata is authoritative; a contracted import edge must be explicit.
    assert expected <= set(deps),(n,expected-set(deps))
    v['dependencies']=list(dict.fromkeys(x for d in old[n]['dependencies'] for x in expand(d)))
    if after!=s:
        # Exact preservation of every non-import line; no proof-text editing.
        body=lambda x:re.sub(r'(?m)^(?:public |private |meta )?import[ \t]+[^\r\n]+\n?', '',x)
        assert body(s)==body(after),n
        f.write_bytes(after.encode('utf-8'))
        changed[n]={'original_sha256':v['sha256'],'new_sha256':hashlib.sha256(f.read_bytes()).hexdigest(),
                    'original_imports':imported(s),'new_imports':deps}
        v['sha256']=changed[n]['new_sha256']
    else:
        assert hashlib.sha256(f.read_bytes()).hexdigest()==v['sha256']
assert set(changed)=={'Integrated','AllTogether','MasterAll'},changed.keys()
for n in drop:(out/(n+'.lean')).unlink()
p.write_text(json.dumps(scope,indent=2)+'\n')
order=[n for n in (out/'build-order.txt').read_text().splitlines() if n not in drop]
assert len(order)==222 and set(order)==set(scope)
positions={n:i for i,n in enumerate(order)}
for n,v in scope.items():
    assert all(d in positions and positions[d]<positions[n] for d in v['dependencies']),(n,v['dependencies'])
(out/'build-order.txt').write_text('\n'.join(order)+'\n')
oldmods=json.loads((out/'old-modules.json').read_text())
(out/'old-modules.json').write_text(json.dumps([n for n in oldmods if n not in drop])+'\n')
cfg=out/'lakefile.toml'
s,count=re.subn(r'(?m)^roots = (\[.*\])$',lambda m:'roots = '+json.dumps([n for n in json.loads(m[1]) if n not in drop]),cfg.read_text())
assert count==1
cfg.write_text(s)
for filename,pat,repl in [
    ('ClosureExport.lean',r'def sourceModules : List String := \[[^\n]+\]','def sourceModules : List String := '+json.dumps(list(scope))),
    ('AuditMaster.lean',r'let names : List String := \[[^\n]+\]','let names : List String := '+json.dumps(list(scope)))
]:
    f=out/filename
    s,count=re.subn(pat,lambda _:repl,f.read_text(),count=1)
    assert count==1
    assert not set(imported(s))&set(drop)
    f.write_text(s)
for f in out.glob('*.lean'):
    assert f.stem not in drop and not set(imported(f.read_text()))&set(drop),f
receipt={'base_commit':'158d5fa7fea6e1a24f0ccd83ed8b0da7e72f2d07',
         'base_modules':226,'release_modules':222,'removed_import_only':drop,
         'rewritten_imports_only':changed,'retained_byte_identical':222-len(changed),
         'scope_sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
(out/'source-transport.json').write_text(json.dumps(receipt,indent=2)+'\n')
print('IMPORT_ONLY_CONTRACTION_PASS',json.dumps(receipt))
