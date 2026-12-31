#!/usr/bin/env python3
"""Extend the exact, unchanged 226-module staging process by one verified module."""
from pathlib import Path
import hashlib,json,re,subprocess,sys
here=Path(__file__).resolve().parent
repo=here.parents[1]
out=Path(sys.argv[1]).resolve()
subprocess.run([sys.executable,str(here/'prepare_bindu_union.py'),str(out)],check=True)
p=out/'scope.json'
scope=json.loads(p.read_text())
assert len(scope)==226
for n,v in scope.items():
    assert hashlib.sha256((out/(n+'.lean')).read_bytes()).hexdigest()==v['sha256'],n
n='DimensionClosure'
src=repo/'research/native-dimension-closure/DimensionClosure.lean'
data=src.read_bytes()
assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()=='9086990ce59f79c38ae6bdef055283d565f708a1','Verified dimension source changed'
assert n not in scope
assert all(b'namespace ROVGRID.DimensionClosure' not in (out/(k+'.lean')).read_bytes() for k in scope)
deps=['NativeRealization','SourceFirst']
assert all(d in scope for d in deps)
(out/(n+'.lean')).write_bytes(data)
scope[n]={'path':str(src.relative_to(repo)),'sha256':hashlib.sha256(data).hexdigest(),'dependencies':deps}
p.write_text(json.dumps(scope,indent=2)+'\n')
with (out/'build-order.txt').open('a') as f:f.write(n+'\n')
with (out/'BinduCandidateRoot.lean').open('a') as f:f.write('import DimensionClosure\n')
cfg=out/'lakefile.toml'
s,count=re.subn(r'(?m)^roots = (\[.*\])$',lambda m:'roots = '+json.dumps(json.loads(m[1])+[n]),cfg.read_text())
assert count==1
cfg.write_text(s)
for filename,pat,repl in [
    ('ClosureExport.lean',r'def sourceModules : List String := \[[^\n]+\]','def sourceModules : List String := '+json.dumps(list(scope))),
    ('AuditMaster.lean',r'let names : List String := \[[^\n]+\]','let names : List String := '+json.dumps(list(scope)))
]:
    p=out/filename
    s,count=re.subn(pat,lambda _:repl,p.read_text(),count=1)
    assert count==1
    p.write_text(s)
print('EXACT_SOURCE_COVERAGE',len(scope),'226 byte-preserved + 1 dimension supplement')
