import json,sys,pathlib,hashlib,collections
p=pathlib.Path(sys.argv[1]);r=json.loads((p/'input.json').read_text());t=(p/'tainted.bin').read_bytes();assert len(t)==r['groups'] and all(x in(0,1)for x in t);seed=set(json.loads((p/'seed.json').read_text()));assert all(t[x]for x in seed);roots=set(pathlib.Path(sys.argv[2]).read_text().splitlines());seen=set();badroots=set();bad=[];cnt=collections.Counter();local=[]
for line in (p/'group-names.jsonl').open():
 g=json.loads(line);ns=set(g['names']);seen|=ns&roots
 if t[g['id']]:
  cnt[g['kind']]+=1;badroots|=ns&roots;bad.append(g)
  if any(n.startswith('ROVGRID.') or n.startswith('RovGrid.') for n in ns):local.append(g)
assert len(bad)==sum(t)
result={'scope':'full legacy Lake export, reachability audit only, not Nanoda verification','raw_sha256':r['sha256'],'total_groups':r['groups'],'named':r['named'],'seed_groups':sorted(seed),'tainted_groups':len(bad),'tainted_group_kinds':dict(cnt),'tainted_nonseed_groups':len(bad)-len(seed),'untainted_groups':len(t)-len(bad),'old_227_original_named_roots_intersecting':len(seen),'old_227_original_named_roots_tainted':sorted(badroots),'ROVGRID_namespace_tainted_groups':local,'method':'Monotone fixed point over all original expressions, constant names and atomic declaration groups; no group removed; a reference into a tainted group taints its dependents.'}
(p/'tainted-groups.json').write_text(json.dumps(bad,ensure_ascii=False,indent=2));(p/'taint-report.json').write_text(json.dumps(result,ensure_ascii=False,indent=2));print(json.dumps(result,ensure_ascii=False,indent=2))
