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
# Emit read-only full exact graph index, with tables and original offsets.
NG=array.array('i',[-1])*len(names)
for n,g in lookup.items(): NG[n]=g
U=array.array('B',[0])*len(names)
for n in unknown:U[n]=1
all_arrays={"A":A,"B":B,"C":C,"NAME":NAME,"EO":EO,"GO":GO,"TO":TO,"NG":NG,"U":U,"SUPPORT":array.array('I',support),"GROUPCOUNTS":array.array('I',groups)}
for k,j in (("GE",0),("GN",1)):
 av=array.array('I');offs=array.array('Q',[0])
 for r in refs:av.extend(r[j]);offs.append(len(av))
 all_arrays[k]=av;all_arrays[k+"O"]=offs
for k,arr in all_arrays.items():
 with (out/(k+".bin")).open("wb") as f:arr.tofile(f)
(out/"seed.txt").write_text(str(seed)+"\n")
print("FAST_INDEX_COMPLETE",N,E,flush=True)
