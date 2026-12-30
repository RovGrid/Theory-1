#!/usr/bin/env python3
"""Stage the immutable 225-source corpus and the exact NativeBindu supplement.
The import-only BinduCandidateRoot is harness, not a 227th proof module.
"""
from pathlib import Path
import hashlib,json,re,subprocess,sys
here=Path(__file__).resolve().parent
repo=here.parents[1]
out=Path(sys.argv[1]).resolve()
subprocess.run([sys.executable,str(here/'prepare_e8_union.py'),str(out)],check=True)
scope_path=out/'scope.json'
raw=scope_path.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='3c75b542d2eaec50ccdf84c0f7ed4db8a8734409d74e61854c9709e8d41744bc','Pinned 225 scope changed'
scope=json.loads(raw)
assert len(scope)==225
for n,v in scope.items():
    assert hashlib.sha256((out/(n+'.lean')).read_bytes()).hexdigest()==v['sha256'],n
n='BinduPossibilityView'
src=repo/'research/native-bindu/BinduPossibilityView.lean'
data=src.read_bytes()
digest=hashlib.sha256(data).hexdigest()
assert digest=='676d6c42ec74f69132767cbe656f2d9716128fba5306933ee655de57fe217458'
assert n not in scope
assert all(b'namespace ROVGRID.BinduPossibilityView' not in (out/(k+'.lean')).read_bytes() for k in scope)
(out/(n+'.lean')).write_bytes(data)
scope[n]={'path':str(src.relative_to(repo)),'sha256':digest,'dependencies':[]}
scope_path.write_text(json.dumps(scope,indent=2)+'\n')
with (out/'build-order.txt').open('a') as f:f.write(n+'\n')
(out/'BinduCandidateRoot.lean').write_text('import E8LogicalReconstruction\nimport BinduPossibilityView\n')
cfg=out/'lakefile.toml'
s=cfg.read_text()
s,count=re.subn(r'(?m)^roots = (\[.*\])$',lambda m:'roots = '+json.dumps(json.loads(m[1])+[n,'BinduCandidateRoot']),s)
assert count==1
cfg.write_text(s)
for filename,pat,repl in [
    ('ClosureExport.lean',r'def sourceModules : List String := \[[^\n]+\]','def sourceModules : List String := '+json.dumps(list(scope))),
    ('AuditMaster.lean',r'let names : List String := \[[^\n]+\]','let names : List String := '+json.dumps(list(scope)))
]:
    p=out/filename
    s,count=re.subn(pat,lambda _:repl,p.read_text(),count=1)
    assert count==1
    if filename=='ClosureExport.lean':s=s.replace('module := `E8LogicalReconstruction','module := `BinduCandidateRoot')
    else:s=s.replace('import E8LogicalReconstruction','import BinduCandidateRoot')
    p.write_text(s)
print('EXACT_SOURCE_COVERAGE',len(scope),'225 byte-preserved + 1 supplement')
