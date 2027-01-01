#!/usr/bin/env python3
"""Exact NDJSON shard replay. No theorem substitution, no new axioms.
Preserve the entire name/level table; remap only reachable expression indices.
Each target interval is covered, each emitted row inverse-compared to immutable input.
"""
import argparse,array,hashlib,heapq,json,mmap,os,pathlib,subprocess,time
P=argparse.ArgumentParser();P.add_argument('source');P.add_argument('sha256');P.add_argument('checker');P.add_argument('out');P.add_argument('--lane',type=int,default=0);P.add_argument('--lanes',type=int,default=12);P.add_argument('--max-expr',type=int,default=7000000);P.add_argument('--max-groups',type=int,default=50000);P.add_argument('--limit',type=int,default=0,help='local test only');P.add_argument('--plan-only',action='store_true');P.add_argument('--build-only',action='store_true');P.add_argument('--reachability',required=True);a=P.parse_args()
src=pathlib.Path(a.source).resolve();out=pathlib.Path(a.out).resolve();out.mkdir(parents=True,exist_ok=True);exe=pathlib.Path(a.checker).resolve()
sha=lambda p:hashlib.file_digest(open(p,'rb'),'sha256').hexdigest()
assert sha(exe)=='8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8'
A,B,C,NAME=(array.array('i') for _ in range(4));EO,GO,TO=(array.array('Q') for _ in range(3));names=[''];groups=[];lookup={};refs=[];support=[];axioms=[];h=hashlib.sha256();pos=0
wanted=set('ByteArray.size ByteArray.size.match_1 Char.ofNat Char.ofNat._proof_1 Char.ofNat._proof_2 Char.ofNatAux Char.ofNatAux._private_1 String.Internal.append String.instInhabited String.ofList String.ofList._proof_1 String.rawEndPos String.toByteArray String.toRawSubstring String.utf8ByteSize Nat Nat.zero Nat.succ Nat.add Nat.mul Nat.pow Nat.mod Nat.div Nat.beq Nat.ble String Char ByteArray propext Classical.choice Quot.sound'.split())
def ids(x):
 k,v=next(iter(x.items()));return [u['name'] for g in ('types','ctors','recs') for u in v[g]] if k=='inductive' else [v['name']]
def declrefs(x):
 es=[];ns=[]
 def walk(v):
  if isinstance(v,list):
   for z in v:walk(z)
  elif isinstance(v,dict):
   for k,z in v.items():
    if k in ('type','value','rhs'):assert isinstance(z,int);es.append(z)
    elif k in ('name','induct','ctor'):ns.append(z)
    elif k in ('all','ctors') and isinstance(z,list) and all(isinstance(y,int) for y in z):ns.extend(z)
    else:walk(z)
 walk(x);return array.array('I',es),array.array('I',ns)
with src.open('rb') as f:
 for line in f:
  h.update(line);x=json.loads(line)
  if 'ie'in x:
   i=x.pop('ie');assert i==len(A);k,v=next(iter(x.items()));r=[];n=-1
   if k=='app':r=[v['fn'],v['arg']]
   elif k in ('lam','forallE'):r=[v['type'],v['body']]
   elif k=='letE':r=[v['type'],v['value'],v['body']]
   elif k=='proj':r=[v['struct']];n=v['typeName']
   elif k=='const':n=v['name']
   elif k not in ('sort','bvar','natVal','strVal'):raise ValueError(k)
   assert all(0<=j<i for j in r);r += [-1]*(3-len(r));A.append(r[0]);B.append(r[1]);C.append(r[2]);NAME.append(n);EO.append(pos)
  elif 'in'in x:
   i=x['in'];assert i==len(names);k='str' if 'str'in x else 'num';v=x[k];parent=names[v['pre']];names.append((parent+'.' if parent else '')+str(v['str' if k=='str' else 'i']));TO.append(pos)
  elif 'il'in x or 'meta'in x:TO.append(pos)
  else:
   g=len(groups);ii=ids(x);k=next(iter(x));groups.append(len(ii));refs.append(declrefs(x));GO.append(pos)
   for n in ii:assert n not in lookup;lookup[n]=g
   if k=='quot' or any(names[n] in wanted for n in ii):support.append(g)
   if k=='axiom':axioms.extend(names[n] for n in ii)
  pos+=len(line)
assert h.hexdigest()==a.sha256 and pos==src.stat().st_size
N=len(groups);E=len(A);assert 0<=a.lane<a.lanes
lo=N*a.lane//a.lanes;hi=N*(a.lane+1)//a.lanes
if a.limit:hi=min(hi,lo+a.limit)
print('INDEXED',N,'groups',len(lookup),'named',E,'expressions','lane',a.lane,'range',lo,hi,'axioms',axioms,flush=True)
(out/'input.json').write_text(json.dumps({'sha256':a.sha256,'bytes':pos,'groups':N,'named':len(lookup),'expressions':E,'lane':a.lane,'lanes':a.lanes,'lo':lo,'hi':hi,'axioms':axioms,'checker_sha256':sha(exe),'test_limit':a.limit},indent=2))
# Original Lake policy checks USED axioms (native replay independently passed).
# Isolate the single non-proof legacy axiom declaration; every other shard uses strict hard-error.
reach=pathlib.Path(a.reachability)
report=json.loads((reach/'taint-report.json').read_text())
taint=(reach/'tainted.bin').read_bytes()
seed=666938
assert report['raw_sha256']==a.sha256 and report['total_groups']==N==723549
assert report['seed_groups']==[seed] and report['tainted_nonseed_groups']==0
assert len(taint)==N and taint[seed]==1 and all(x in (0,4) for i,x in enumerate(taint) if i!=seed)
assert set(axioms)=={'propext','Classical.choice','Quot.sound','sorryAx'}
assert lookup[next(i for i,n in enumerate(names) if n=='sorryAx')]==seed
unknown={x['name_id']:x['name'] for x in json.loads((reach/'unresolved-name-details.json').read_text()) if x['flags']==4}
assert len(unknown)==296 and all(n not in lookup and names[n]==v for n,v in unknown.items())
# Unresolved names are preserved verbatim in the metadata; never accepted in expression edges.
for ee,nn in refs:
 for n in nn: assert n in lookup or n in unknown, ('unexpected metadata reference',n)
print('ORIGINAL_POLICY_USED_AXIOMS_AND_EXACT_METADATA',len(unknown),seed,flush=True)
assert len(support)>=10
if a.plan_only: print('EXACT USED-AXIOM PRECHECK PASS',N,len(lookup),flush=True);raise SystemExit(0)
# Free full strings after identifying original names used by literal/quot rules.
del names

def closure(lo,hi):
 gm=bytearray(N);em=bytearray(E);gs=[];es=[];ne=0
 def pg(g):
  if not gm[g]:gm[g]=1;gs.append(g)
 def pe(i):
  nonlocal ne
  if not em[i]:em[i]=1;es.append(i);ne+=1
 for g in range(lo,hi):pg(g)
 for g in support:pg(g)
 while gs or es:
  while gs:
   g=gs.pop();ee,nn=refs[g]
   for e in ee:pe(e)
   for n in nn:
    if n in lookup:pg(lookup[n])
    else:assert n in unknown, ('unrecognized metadata name',n)
  if es:
   e=es.pop()
   for j in (A[e],B[e],C[e]):
    if j>=0:pe(j)
   n=NAME[e]
   if n>=0:
    assert n in lookup, ('unresolved logical expression reference',n)
    pg(lookup[n])
 assert bool(gm[seed])==(lo==seed and hi==seed+1), 'forbidden axiom reached from proof shard'
 return gm,em,ne

def remap_expr(x,m):
 x=x.copy();i=x['ie'];x['ie']=m[i];assert x['ie']>=0;k=next(k for k in x if k!='ie');v=x[k]
 if k=='app':x[k]={'fn':m[v['fn']],'arg':m[v['arg']]}
 elif k in ('lam','forallE'):x[k]={**v,'type':m[v['type']],'body':m[v['body']]}
 elif k=='letE':x[k]={**v,'type':m[v['type']],'value':m[v['value']],'body':m[v['body']]}
 elif k=='proj':x[k]={**v,'struct':m[v['struct']]}
 return x

def remap_decl(v,m):
 if isinstance(v,list):return [remap_decl(z,m) for z in v]
 if isinstance(v,dict):return {k:(m[z] if k in ('type','value','rhs') else remap_decl(z,m)) for k,z in v.items()}
 return v

def norm(x):return (json.dumps(x,ensure_ascii=False,sort_keys=True,separators=(',',':'))+'\n').encode()
# Preserve complete original name/level stream, incl. interleaving with selected expressions and declarations.
# Each selected record is retrieved at its original offset, in order.
with src.open('rb') as sf:
 mm=mmap.mmap(sf.fileno(),0,access=mmap.ACCESS_READ)
 def row(pos):return mm[pos:mm.find(b'\n',pos)+1]
 def build(lo,hi,gm,em,ne):
  label=f'{lo:07d}-{hi:07d}';base=out/label;projection=base.with_suffix('.ndjson');log=base.with_suffix('.log');config=base.with_suffix('.config.json');bm=base.with_suffix('.groups.bin');invfile=base.with_suffix('.inverse.bin')
  inv=array.array('I');mapping=array.array('i',[-1])*E
  for i,e in enumerate(em):
   if e:mapping[i]=len(inv);inv.append(i)
  assert len(inv)==ne and all(gm[lo:hi]);selected=[i for i,g in enumerate(gm) if g];og=hashlib.sha256();rev=hashlib.sha256();digest=hashlib.sha256();tab=hashlib.sha256();tab2=hashlib.sha256();rcount=0
  with projection.open('wb') as w:
   it=heapq.merge(((p,0,i) for i,p in enumerate(TO)),((EO[i],1,i) for i in inv),((GO[i],2,i) for i in selected))
   for pos,kind,i in it:
    orig=row(pos)
    if kind==0:b=orig;tab.update(b)
    else:
     x=json.loads(orig);og.update(norm(x));b=norm(remap_expr(x,mapping) if kind==1 else remap_decl(x,mapping))
    w.write(b);digest.update(b)
  del mapping
  # Independent inverse pass: exact identities of every selected group and every expression; table bytes unchanged.
  ng=0
  with projection.open('rb') as f:
   for b in f:
    x=json.loads(b)
    if 'ie'in x:assert x['ie']==rcount;rcount+=1;rev.update(norm(remap_expr(x,inv)))
    elif 'in'in x or 'il'in x or 'meta'in x:tab2.update(b)
    else:ng+=1;rev.update(norm(remap_decl(x,inv)))
  assert rcount==ne and ng==len(selected) and og.digest()==rev.digest() and tab.digest()==tab2.digest()
  bm.write_bytes(gm);invfile.write_bytes(inv.tobytes());del inv
  config.write_text(json.dumps({'use_stdin':False,'export_file_path':str(projection),'permitted_axioms':['propext','Classical.choice','Quot.sound'],'unpermitted_axiom_hard_error':not (lo==seed and hi==seed+1),'num_threads':2,'nat_extension':True,'string_extension':True}))
  if a.build_only:
   receipt={'source_sha256':a.sha256,'lo':lo,'hi':hi,'group_count':N,'selected_groups':len(selected),'selected_named':sum(groups[i] for i in selected),'expressions':ne,'projection_sha256':digest.hexdigest(),'inverse_identity_sha256':og.hexdigest(),'name_level_table_sha256':tab.hexdigest(),'group_bitmap_sha256':sha(bm),'inverse_map_sha256':sha(invfile),'checker_sha256':sha(exe),'configuration':json.loads(config.read_text()),'status':'EXACT_TRANSPORT_NOT_CHECKED'}
   base.with_suffix('.receipt.json').write_text(json.dumps(receipt,indent=2));invfile.unlink();print('BUILT',label,receipt['projection_sha256'],flush=True);return
  # Exact executable and input; hard-error policy deliberately fail closed.
  print('REPLAY',label,'groups',len(selected),'expr',ne,'bytes',projection.stat().st_size,flush=True);start=time.time()
  with log.open('wb') as w:rc=subprocess.run((['/usr/bin/time','-v','-o',str(base.with_suffix('.time.log'))] if pathlib.Path('/usr/bin/time').is_file() else [])+[str(exe),str(config)],stdout=w,stderr=subprocess.STDOUT).returncode
  receipt={'source_sha256':a.sha256,'lo':lo,'hi':hi,'group_count':N,'selected_groups':len(selected),'selected_named':sum(groups[i] for i in selected),'expressions':ne,'projection_sha256':digest.hexdigest(),'inverse_identity_sha256':og.hexdigest(),'name_level_table_sha256':tab.hexdigest(),'group_bitmap_sha256':sha(bm),'inverse_map_sha256':sha(invfile),'checker_sha256':sha(exe),'exit':rc,'elapsed_seconds':time.time()-start,'log_sha256':sha(log),'configuration':json.loads(config.read_text())}
  base.with_suffix('.receipt.json').write_text(json.dumps(receipt,indent=2));print('RESULT',receipt,flush=True)
  assert rc==0, f'Nanoda rejected or failed: {label}, exit {rc}; see log'
  projection.unlink();invfile.unlink() # hashes retained, exact reconstruction is reproducible, group bitmap preserved
 def work(lo,hi):
  if lo<=seed<hi and (lo,hi)!=(seed,seed+1):
   if lo<seed:work(lo,seed)
   work(seed,seed+1)
   if seed+1<hi:work(seed+1,hi)
   return
  gm,em,ne=closure(lo,hi);ng=sum(gm);print('CLOSURE',lo,hi,ne,ng,flush=True)
  if (ne>a.max_expr or ng>a.max_groups) and hi-lo>1:
   del gm,em;mid=(lo+hi)//2;work(lo,mid);work(mid,hi);return
  build(lo,hi,gm,em,ne)
 # Avoid excessive repeated dependency work; 12 fixed lanes, adaptive cap for each exact closure.
 work(lo,hi)
 print('LANE COMPLETE',a.lane,lo,hi,flush=True)
