import json,sys,pathlib,collections
p=pathlib.Path(sys.argv[1]);r=json.loads((p/'input.json').read_text());t=(p/'tainted.bin').read_bytes();assert len(t)==r['groups'] and all(x<8 for x in t);seed=set(json.loads((p/'seed.json').read_text()));assert all(t[x]&1 for x in seed);roots=set(pathlib.Path(sys.argv[2]).read_text().splitlines());seen=set();badroots=set();uncertainroots=set();bad=[];uncertain=[];cnt=collections.Counter();local=[];local_uncertain=[]
for line in (p/'group-names.jsonl').open():
 g=json.loads(line);ns=set(g['names']);seen|=ns&roots; flags=t[g['id']]
 if flags&1:
  cnt[g['kind']]+=1;badroots|=ns&roots;bad.append(g)
  if any(n.startswith('ROVGRID.') or n.startswith('RovGrid.') for n in ns):local.append(g)
 if flags&6:
  uncertainroots|=ns&roots;uncertain.append({**g,'flags':flags})
  if any(n.startswith('ROVGRID.') or n.startswith('RovGrid.') for n in ns):local_uncertain.append(g)
assert len(bad)==sum(bool(x&1) for x in t) and len(uncertain)==sum(bool(x&6) for x in t)
unknown={int(a):int(b) for a,b in (x.split() for x in (p/'unresolved-names.tsv').read_text().splitlines())}
resolved=[]
for i,line in enumerate((p/'all-names.jsonl').open()):
 if i in unknown:resolved.append({'name_id':i,'name':json.loads(line),'flags':unknown[i]})
assert len(resolved)==len(unknown)
result={'scope':'full legacy Lake export, reachability audit only, not Nanoda verification','raw_sha256':r['sha256'],'total_groups':r['groups'],'named':r['named'],'seed_groups':sorted(seed),'tainted_groups':len(bad),'tainted_group_kinds':dict(cnt),'tainted_nonseed_groups':len(bad)-len(seed),'no_known_forbidden_dependency_groups':len(t)-len(bad),'unresolved_reference_groups':len(uncertain),'unknown_names':len(unknown),'fully_resolved_no_forbidden_dependency_groups':sum(x==0 for x in t),'old_227_original_named_roots_intersecting':len(seen),'old_227_original_named_roots_tainted':sorted(badroots),'old_227_original_named_roots_unresolved':sorted(uncertainroots),'ROVGRID_namespace_tainted_groups':local,'ROVGRID_namespace_unresolved_groups':local_uncertain,'method':'Monotone fixed point over all original expressions, constant names and atomic declaration groups. Bits independently distinguish known forbidden dependencies from unresolved references in expressions or metadata, never count unresolved as clean.'}
(p/'tainted-groups.json').write_text(json.dumps(bad,ensure_ascii=False,indent=2));(p/'unresolved-groups.json').write_text(json.dumps(uncertain,ensure_ascii=False,indent=2));(p/'unresolved-name-details.json').write_text(json.dumps(resolved,ensure_ascii=False,indent=2));(p/'taint-report.json').write_text(json.dumps(result,ensure_ascii=False,indent=2));print(json.dumps({k:v for k,v in result.items() if not k.endswith('_groups') or isinstance(v,int)},ensure_ascii=False,indent=2))
