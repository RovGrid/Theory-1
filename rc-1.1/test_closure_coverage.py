#!/usr/bin/env python3
"""Fail-closed regression tests for module-level audit multiplicity."""
import json,pathlib,subprocess,sys,tempfile
checker=pathlib.Path(__file__).resolve().with_name('verify_closure_export.py')
with tempfile.TemporaryDirectory() as tmp:
    p=pathlib.Path(tmp)
    (p/'scope.json').write_text(json.dumps({'A':{},'B':{}}))
    root={'module':'A','name':['Lean','Grind','OrderedRing','congr_simp'],'display':'Lean.Grind.OrderedRing.congr_simp','audited':True,'identity_verified':True}
    other=dict(root,module='B')
    def check(records, export, success):
        (p/'export.log').write_text('MODULE|A\nMODULE|B\n'+''.join('ROOT|'+json.dumps(x)+'\n' for x in records))
        (p/'export.ndjson').write_text(''.join(json.dumps(x)+'\n' for x in export))
        result=subprocess.run([sys.executable,str(checker),str(p)],capture_output=True,text=True)
        assert (result.returncode==0)==success,(result.stdout,result.stderr)
    name_records=[{'in':i,'str':{'pre':i-1,'str':s}} for i,s in enumerate(root['name'],1)]
    good=name_records+[{'thm':{'name':4}}]
    check([root,other],good,True)
    report=json.loads((p/'coverage.json').read_text())
    assert report['root_count']==1 and report['root_occurrences']==2
    assert report['audited_rows']==[['A',root['display']],['B',root['display']]]
    check([root,dict(other,identity_verified=False)],good,False)
    check([root,dict(other,audited=False)],good,False)
    check([root,other],name_records,False)
    check([root,other],good+[{'in':5,'str':{'pre':0,'str':'sorryAx'}},{'axiom':{'name':5}}],False)
print('Coverage regression tests: 5/5 PASS (synthetic fixtures, not kernel proofs)')
