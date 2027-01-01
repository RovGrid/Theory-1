import sys,pathlib,json,hashlib,time,subprocess
p=pathlib.Path(sys.argv[1]);checker=pathlib.Path(sys.argv[2]).resolve();sha=lambda q:hashlib.file_digest(q.open('rb'),'sha256').hexdigest()
assert sha(checker)=='8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8'
files=sorted(p.glob('*.receipt.json'));assert files
for f in files:
 r=json.loads(f.read_text());assert r['status']=='EXACT_TRANSPORT_NOT_CHECKED' and r['checker_sha256']==sha(checker)
 base=f.name.removesuffix('.receipt.json');x=p/(base+'.ndjson');cfg=p/(base+'.config.json');log=p/(base+'.log');tm=p/(base+'.time.log');gm=p/(base+'.groups.bin');assert sha(x)==r['projection_sha256'] and sha(gm)==r['group_bitmap_sha256'] and json.loads(cfg.read_text())==r['configuration']
 conf=r['configuration'];seed_only=(r['lo'],r['hi'])==(666938,666939);assert conf['unpermitted_axiom_hard_error'] is (not seed_only) and conf['permitted_axioms']==['propext','Classical.choice','Quot.sound'] and conf['nat_extension'] and conf['string_extension'];assert pathlib.Path(conf['export_file_path']).resolve()==x.resolve(); b=gm.read_bytes();assert bool(b[666938])==seed_only
 print('REPLAY',base,r['selected_groups'],r['expressions'],flush=True);st=time.time()
 with log.open('wb')as w:rc=subprocess.run((['/usr/bin/time','-v','-o',str(tm)] if pathlib.Path('/usr/bin/time').exists() else [])+[str(checker),str(cfg)],stdout=w,stderr=subprocess.STDOUT).returncode
 if rc==0:
  logtext=log.read_text()
  if seed_only:assert 'Skipped exported but unpermitted axioms ["sorryAx"]' in logtext
  else:assert 'Skipped exported but unpermitted axioms' not in logtext
 r.update(exit=rc,elapsed_seconds=time.time()-st,log_sha256=sha(log),status=('ORIGINAL_POLICY_UNUSED_AXIOM_DECLARATION_ACCOUNTED' if seed_only else 'STRICT_NANODA_PASS') if rc==0 else 'FAILED');f.write_text(json.dumps(r,indent=2));print('RESULT',base,rc,r['elapsed_seconds'],flush=True)
 assert rc==0, f'Nanoda failed {base}: exit {rc}'
 x.unlink()
