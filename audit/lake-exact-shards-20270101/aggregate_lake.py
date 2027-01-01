import sys,pathlib,json,hashlib
p=pathlib.Path(sys.argv[1]);sha=lambda q:hashlib.file_digest(q.open('rb'),'sha256').hexdigest();S='02a840cf5b434541132595e8bdfa6e2187ccfe1d7e3570b9b547bc3408a3c7e6';E='8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8'
ins=sorted(p.rglob('input.json'));assert len(ins)==12, len(ins)
inputs=[json.loads(x.read_text()) for x in ins];assert all(d['sha256']==S and d['checker_sha256']==E and not d['test_limit'] and d['lanes']==12 for d in inputs);assert set(d['lane'] for d in inputs)==set(range(12));N=inputs[0]['groups'];assert all(d['groups']==N and d['named']==inputs[0]['named'] and d['expressions']==inputs[0]['expressions'] for d in inputs)
receipts=[]
for f in sorted(p.rglob('*.receipt.json')):
 d=json.loads(f.read_text());assert d['source_sha256']==S and d['group_count']==N and d['exit']==0 and d['status']==('ORIGINAL_POLICY_UNUSED_AXIOM_DECLARATION_ACCOUNTED' if (d['lo'],d['hi'])==(666938,666939) else 'STRICT_NANODA_PASS') and d['checker_sha256']==E
 base=f.name.removesuffix('.receipt.json');bitmap=f.parent/(base+'.groups.bin');log=f.parent/(base+'.log');assert sha(bitmap)==d['group_bitmap_sha256'] and sha(log)==d['log_sha256'];b=bitmap.read_bytes();assert len(b)==N and all(x in (0,1)for x in b) and sum(b)==d['selected_groups'] and all(b[d['lo']:d['hi']]);c=d['configuration'];assert c['unpermitted_axiom_hard_error'] is ((d['lo'],d['hi'])!=(666938,666939)) and bool(b[666938])==((d['lo'],d['hi'])==(666938,666939)) and c['permitted_axioms']==['propext','Classical.choice','Quot.sound'] and c['nat_extension'] and c['string_extension'];receipts.append(d)
cur=0
for r in sorted(receipts,key=lambda d:d['lo']):assert r['lo']==cur and r['hi']>cur;cur=r['hi']
assert cur==N
res={'status':'EXACT_EXTENDED_LAKE_ORIGINAL_USED_AXIOM_POLICY_SHARDED_PASS','source_sha256':S,'groups':N,'named':inputs[0]['named'],'all_groups_covered':True,'strict_nonseed_groups':N-1,'isolated_unused_axiom_declaration':666938,'raw_strict_all_declarations_pass':False,'metadata_references_preserved':296,'shards':len(receipts),'checker_sha256':E,'scope':'Original extended Lake export at 505df081385e807ac748472f074f03efe01e3c8d; not replacement for repaired 227 canonical certificate','receipts':receipts};pathlib.Path('extended-lake-nanoda-receipt.json').write_text(json.dumps(res,indent=2));print({k:v for k,v in res.items() if k!='receipts'})
