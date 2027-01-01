import collections,gzip,hashlib,json,pathlib,shutil,stat,sys,zipfile
H=lambda p: hashlib.file_digest(p.open('rb'),'sha256').hexdigest()
archive=pathlib.Path(sys.argv[1]);work=pathlib.Path(sys.argv[2]);out=pathlib.Path(sys.argv[3]);out.mkdir(parents=True,exist_ok=True)
assert H(archive)=='fd3d0d44b8c892d5dcb7eea2997ce1622b8711be121689f0c7c8aa4eefe46c07'
root=work/'rovgrid-metamath';assert H(work/'rovgrid-metamath.tar.gz')=='42de49b92c7fb31a4ebf41ddb1e3b6fbf3b9acc6a5a2d846e7bd0893395a9508'
prefix='metamath-work/rovgrid-metamath/state/'
extracted=work/'checkpoint-state'
extracted.mkdir()
with zipfile.ZipFile(archive) as z:
    assert z.testzip() is None
    assert len(set(z.namelist()))==len(z.namelist())
    for i in z.infolist():
        p=pathlib.PurePosixPath(i.filename)
        assert not p.is_absolute() and '..' not in p.parts and not stat.S_ISLNK(i.external_attr>>16)
        if not i.filename.startswith(prefix) or i.is_dir():continue
        sub=pathlib.PurePosixPath(i.filename[len(prefix):]);dest=extracted.joinpath(*sub.parts)
        dest.parent.mkdir(parents=True,exist_ok=True)
        with z.open(i) as src,dest.open('wb') as f:shutil.copyfileobj(src,f)
    for name in ['metamath-resume.log','metamath-work/original-checksums.log']:
        with z.open(name) as f:(out/pathlib.Path(name).name).write_bytes(f.read())
def ledger(p):return [json.loads(l) for l in p.read_text().splitlines() if l.strip()]
base=ledger(root/'state/ledger.jsonl')
new=ledger(extracted/'ledger.jsonl')
assert len(new)>=len(base) and new[:len(base)]==base
oldfail=ledger(root/'state/fail.jsonl');newfail=ledger(extracted/'fail.jsonl');assert newfail[:len(oldfail)]==oldfail
seen=set();ids=set();proofhash={}
for p in new:
    assert p['audit'] is True and set(p['verifiers'])=={'knife','metamath.exe','mmverify.py'} and all(v is True for v in p['verifiers'].values())
    part=int(p['part']);assert part not in ids;ids.add(part)
    q=extracted/'parts'/f'{part}.link.gz';assert q.is_file()
    verified=set()
    with gzip.open(q,'rt') as f:
        for line in f:
            cols=line.rstrip('\n').split('\t')
            if cols[0]=='PROVED':
                n=int(cols[1]);assert 0<=n<69855 and n not in verified;verified.add(n)
    assert verified==set(p['proved']) and not (verified&seen)
    seen|=verified;proofhash[str(part)]=H(q)
    if part in {int(x['part']) for x in base}:
        assert H(root/'state'/'parts'/f'{part}.link.gz')==proofhash[str(part)]
initial={i for p in base for i in p['proved']}
assert len(initial)==62988 and len(seen)>=65527 and len(seen)<=66488
# Replace only committed state records on this fresh copy. Preserve exact incoming
# artifact and all other records in GitHub; exclude unfinished/unreceipted links.
for name in ['ledger.jsonl','fail.jsonl']:
    shutil.copy2(extracted/name,root/'state'/name)
for p in new:
    part=int(p['part'])
    shutil.copy2(extracted/'parts'/f'{part}.link.gz',root/'state'/'parts'/f'{part}.link.gz')
# State may contain other committed bookkeeping files produced by the pipeline;
# keep authenticated original files, verify all new state paths in manifest.
manifest={str(p.relative_to(extracted)):H(p) for p in sorted(extracted.rglob('*')) if p.is_file()}
report={'artifact_sha256':H(archive),'source_archive_sha256':H(work/'rovgrid-metamath.tar.gz'),
    'base_parts':len(base),'checkpoint_parts':len(new),'base_proved':len(initial),'checkpoint_proved':len(seen),
    'remaining':66488-len(seen),'distinct_proved':len(seen),'new_proved':len(seen)-len(initial),
    'all_receipts_have_three_acceptances_and_link_audit':True,'proof_link_sha256':proofhash,
    'state_manifest_sha256':manifest,'scope':'older 226 corpus; accepted recorded receipts, not new independent replay'}
(out/'checkpoint-verified.json').write_text(json.dumps(report,indent=2))
shutil.copy2(extracted/'ledger.jsonl',out/'ledger.jsonl')
shutil.copy2(extracted/'fail.jsonl',out/'fail.jsonl')
print(json.dumps({k:v for k,v in report.items() if k not in ['proof_link_sha256','state_manifest_sha256']}),flush=True)
