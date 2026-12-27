#!/usr/bin/env python3
"""Stage exactly the frozen 165 modules for the six-kernel export, without editing sources."""
from pathlib import Path
import json, hashlib, re, shutil, sys
root=Path(__file__).resolve().parent
m=json.loads((root/'Audit/Combined/CombinedSourceManifest.json').read_text())
assert len(m)==165 and 'FinalAll' in m
assert all(set(v['dependencies']) <= set(m) for v in m.values())
seen=set(); todo=['FinalAll']
while todo:
    n=todo.pop()
    if n not in seen:
        seen.add(n); todo.extend(m[n]['dependencies'])
assert seen==set(m), set(m)-seen
out=Path(sys.argv[1]).resolve()
assert not out.exists(), out
out.mkdir(parents=True)
for n,v in m.items():
    assert re.fullmatch(r'[A-Za-z0-9_]+',n), n
    p=root/v['path']; data=p.read_bytes()
    assert hashlib.sha256(data).hexdigest()==v['sha256'], n
    assert p.name==n+'.lean', n
    (out/(n+'.lean')).write_bytes(data)
for name in ['lean-toolchain','lake-manifest.json']:
    shutil.copyfile(root/name,out/name)
config=(root/'lakefile.toml').read_text()
assert config.count('defaultTargets = ["LeanLab"]')==1
assert config.count('[[lean_lib]]\nname = "LeanLab"')==1
config=config.replace('defaultTargets = ["LeanLab"]','defaultTargets = ["RCFinal"]')
config=config.replace('[[lean_lib]]\nname = "LeanLab"','[[lean_lib]]\nname = "RCFinal"\nroots = '+json.dumps(list(m)))
(out/'lakefile.toml').write_text(config)
print('EXACT_SOURCE_COVERAGE',len(m),flush=True)
