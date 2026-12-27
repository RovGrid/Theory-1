"""Fresh reproducible source replay after installing the pinned Lean and Mathlib dependencies.
Run: lake exe cache get; lake exe cache get Archive.Wiedijk100Theorems.PerfectNumbers
Then: python3 verify_combined.py. The source manifest hashes every active source.
"""
from pathlib import Path
import subprocess, os, json, hashlib, concurrent.futures
root=Path(__file__).resolve().parent
audit=root/'Audit/Combined'
manifest=json.loads((audit/'ReleaseSourceManifest.json').read_text())
out=root/'combined_build';out.mkdir(exist_ok=True)
logs=out/'logs';logs.mkdir(exist_ok=True)
for n,m in manifest.items():
 assert hashlib.sha256((root/m['path']).read_bytes()).hexdigest()==m['sha256'],n
env=os.environ.copy()
env['LEAN_PATH']=str(out)+':'+subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=root,env=env,text=True).strip()
def run(n):
 p=root/manifest[n]['path']
 with (logs/(n+'.log')).open('w') as f:
  rc=subprocess.run(['lean','-j1','-o',str(out/(n+'.olean')),p.name],cwd=p.parent,env=env,stdout=f,stderr=subprocess.STDOUT).returncode
 return n,rc
pending=set(manifest);finished={};running={}
with concurrent.futures.ThreadPoolExecutor(max_workers=int(os.environ.get("ROVGRID_COMPILE_JOBS","1"))) as ex:
 while pending or running:
  for n in list(pending):
   if any(d in finished and finished[d]!=0 for d in manifest[n]['dependencies']):finished[n]=-1;pending.remove(n)
  for n in manifest:
   if len(running)>=int(os.environ.get("ROVGRID_COMPILE_JOBS","1")):break
   if n in pending and all(finished.get(d)==0 for d in manifest[n]['dependencies']):
    pending.remove(n);running[ex.submit(run,n)]=n
  if not running:break
  done,_=concurrent.futures.wait(running,return_when=concurrent.futures.FIRST_COMPLETED)
  for f in done:
   n,e=f.result();running.pop(f);finished[n]=e;print(n,e,flush=True)
 assert len(finished)==len(manifest) and all(v==0 for v in finished.values()),finished
# Individually replay every module's declarations from its actual imported environment.
# Sequential by default to avoid the memory blowup of one large monolithic replay.
for n in manifest:
 with (logs/(n+'.kernel.log')).open('w') as f:
  e=subprocess.run(['leanchecker','-v',n],cwd=root,env=env,stdout=f,stderr=subprocess.STDOUT).returncode
 print('KERNEL',n,e,flush=True)
 assert e==0,n
for name,cmd in [
 ('aggregate_leanchecker',['leanchecker','MasterAll']),
 ('axioms',['lean','-j1',str(audit/'AuditMaster.lean')])
]:
 with (logs/(name+'.log')).open('w') as f:
  e=subprocess.run(cmd,cwd=root,env=env,stdout=f,stderr=subprocess.STDOUT).returncode
 print(name,e,flush=True)
 assert e==0,name
print('COMBINED_PASS',flush=True)
