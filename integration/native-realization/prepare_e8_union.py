#!/usr/bin/env python3
"""Preserve the exact frozen 176 modules; stage all recovered and new source."""
from pathlib import Path
import hashlib, json, re, shutil, sys
here=Path(__file__).resolve().parent
repo=here.parents[1]
rc=repo/'rc-1.1'
raw=(rc/'Audit/Combined/ReleaseSourceManifest.json').read_bytes()
assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()=='1a9dcf8f1867f4b702e0b9f8ae741006482a5061'
old=json.loads(raw)
assert len(old)==176
m={k:dict(v) for k,v in old.items()}
sources={k:rc/v['path'] for k,v in old.items()}
prov=json.loads((here/'supplement/ARCHIVE_PROVENANCE.json').read_text())
assert len(prov)==22
for a in prov:
    n=Path(a['module']).stem
    assert n not in sources
    p=here/'supplement'/a['module']
    assert hashlib.sha256(p.read_bytes()).hexdigest()==a['sha256'],n
    sources[n]=p
for n in ['NativeRealization','UnifiedThreeLayers','FeedbackProvenance','OverlapExchangeBridge','InternalDimension','UnifiedMaster']:
    assert n not in sources
    sources[n]=here/('NativeRealization.lean' if n=='NativeRealization' else 'supplement/'+n+'.lean')
assert hashlib.sha256(sources['NativeRealization'].read_bytes()).hexdigest()=='e37764a19f213ee44a550f8c8f7d5f88b54f93eaa47c8bb6d4628bb89feda7fc'
for n in ['UST','Certificates','ScaledCodec','Controls','USTSourceBridge','USTUnifiedMaster']:
    assert n not in sources
    sources[n]=repo/'research/ust'/(n+'.lean')
for n,p in [('NecessityAudit','research/review-five/NecessityAudit.lean'),('SourceCapacity','research/source-capacity/SourceCapacity.lean')]:
    assert n not in sources
    sources[n]=repo/p
for n in ['NativeSelection','PairSum','Symmetry','OrbitControls','ReflectionBridge','UnifiedNative','NativeSelectionMaster']:
    assert n not in sources
    sources[n]=repo/'research/native-selection'/(n+'.lean')
for n in ['NativePhysics','NativePhysicsMaster']:
    assert n not in sources
    sources[n]=repo/'research/native-physics'/(n+'.lean')
for n in ['Bridge8','Glue','Rigidity']:
    assert n not in sources
    sources[n]=repo/'research/e8-logical'/(n+'.lean')
sources['E8LogicalReconstruction']=repo/'research/e8-logical/E8LogicalReconstruction.lean'
for n,p in sources.items():
    data=p.read_bytes()
    sha=hashlib.sha256(data).hexdigest()
    if n in old: assert sha==old[n]['sha256'],n
    else:
        imports=[i.split('--')[0].strip() for i in re.findall(r'^import\s+([^\n]+)',data.decode(),re.M)]
        m[n]={'path':str(p.relative_to(repo)),'sha256':sha,'dependencies':[i for i in imports if i in sources]}
assert len(m)==225
seen=set(); active=set(); order=[]
def visit(n):
    assert n not in active,('cycle',n)
    if n in seen:return
    active.add(n)
    for d in m[n]['dependencies']:visit(d)
    active.remove(n);seen.add(n);order.append(n)
visit('E8LogicalReconstruction')
assert seen==set(m),set(m)-seen
out=Path(sys.argv[1]).resolve()
assert not out.exists(),out
out.mkdir(parents=True)
for n,p in sources.items():
    (out/(n+'.lean')).write_bytes(p.read_bytes())
for name in ['lean-toolchain','lake-manifest.json']:
    shutil.copyfile(rc/name,out/name)
config=(rc/'lakefile.toml').read_text()
config=config.replace('defaultTargets = ["LeanLab"]','defaultTargets = ["RCUnified"]')
config=config.replace('[[lean_lib]]\nname = "LeanLab"','[[lean_lib]]\nname = "RCUnified"\nroots = '+json.dumps(order))
(out/'lakefile.toml').write_text(config)
(out/'scope.json').write_text(json.dumps(m,indent=2)+'\n')
(out/'build-order.txt').write_text('\n'.join(order)+'\n')
(out/'old-modules.json').write_text(json.dumps(list(old))+'\n')
export=(rc/'ClosureExport.lean').read_text()
export=re.sub(r'def sourceModules : List String := \[[^\n]+\]', 'def sourceModules : List String := '+json.dumps(list(m)),export,count=1)
export=export.replace('module := `MasterAll','module := `E8LogicalReconstruction')
(out/'ClosureExport.lean').write_text(export)
audit=(rc/'Audit/Combined/AuditMaster.lean').read_text().replace('import MasterAll','import E8LogicalReconstruction')
audit=re.sub(r'let names : List String := \[[^\n]+\]','let names : List String := '+json.dumps(list(m)),audit,count=1)
(out/'AuditMaster.lean').write_text(audit)
print('EXACT_SOURCE_COVERAGE',len(m),flush=True)
