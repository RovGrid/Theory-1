#!/usr/bin/env python3
"""Verify the entire frozen ordered root ledger survives the additive export."""
import hashlib,json,pathlib,sys
p=pathlib.Path(sys.argv[1])
h=hashlib.sha256()
n=a=new=0
for line in (p/'export.log').open():
    if not line.startswith('ROOT|'):continue
    r=json.loads(line.split('|',1)[1])
    if r['module']=='DimensionClosure':
        new+=1;continue
    canonical={k:r[k] for k in ('audited','display','identity_verified','module','name')}
    h.update(('ROOT|'+json.dumps(canonical,ensure_ascii=False,separators=(',',':'))+'\n').encode())
    n+=1;a+=int(r['audited'])
assert (n,a)==(9975,8245),(n,a)
assert h.hexdigest()=='510ae14132914ea5e4754fcccbbbfe9c19b39771741c872637fe94da4950e078',h.hexdigest()
assert new>=22,new
print('FROZEN_ORDERED_ROOT_LEDGER_PASS',n,'AUDITED',a,'NEW_ROOT_OCCURRENCES',new)
