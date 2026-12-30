#!/usr/bin/env python3
import hashlib,json,pathlib,sys
p=pathlib.Path(sys.argv[1])
scope=json.loads((p/'scope.json').read_text())
old=set(json.loads((p/'old-modules.json').read_text()))
lines=(p/'logs/axioms.log').read_text().splitlines()
assert not any(x.startswith('BLOCK|') for x in lines)
mods=[x.split('|',1)[1] for x in lines if x.startswith('MODULE|')]
assert len(mods)==len(scope)==226 and set(mods)==set(scope)
rows=sorted(x.split('|',3)[1:3] for x in lines if x.startswith('ROW|'))
frozen=[r for r in rows if r[0] in old]
assert len(frozen)==6815,len(frozen)
assert hashlib.sha256(json.dumps(frozen,ensure_ascii=True,separators=(',',':')).encode()).hexdigest()=='48493a98120fe85c0d6fae4f1b171c956075a3c1c5b9ff6c29a4e8295bf9da31'
print('BASELINE_DECLARATION_IDENTITY',len(frozen),'PASS; NEW AUDITED ROWS',len(rows)-len(frozen))

added={'BinduPossibilityView','UST','Certificates','ScaledCodec','Controls','USTSourceBridge','USTUnifiedMaster','NecessityAudit','SourceCapacity','NativeSelection','PairSum','Symmetry','OrbitControls','ReflectionBridge','UnifiedNative','NativeSelectionMaster','NativePhysics','NativePhysicsMaster','E8LogicalReconstruction','Bridge8','Glue','Rigidity'}
base204=[r for r in rows if r[0] not in added]
assert len(base204)==7679,len(base204)
expected=json.loads((pathlib.Path(__file__).resolve().parent/'ust-base204-dimension-rows.json').read_text())
assert [r for r in base204 if r[0]=='InternalDimension']==expected
print('EXACT_BASE_204_AUDITED_ROWS',len(base204),'PASS')
previous=[r for r in base204 if r[0]!='InternalDimension']
assert len(previous)==7538,len(previous)
assert hashlib.sha256(json.dumps(previous,ensure_ascii=True,separators=(',',':')).encode()).hexdigest()=='3431ed0dfd139b3c2053fd52db3b932ab50fdee466dbb33e9bf507a9705581b8'
print('PREVIOUS_203_AUDITED_ROW_IDENTITY',len(previous),'PASS; INTERNAL_DIMENSION_ROWS',len(base204)-len(previous))

prior_ust={'UST','Certificates','ScaledCodec','Controls','USTSourceBridge','USTUnifiedMaster'}
prior_rows=[r for r in rows if r[0] in prior_ust]
expected_ust=json.loads((pathlib.Path(__file__).resolve().parent/'selection-base210-ust-rows.json').read_text())
assert prior_rows==expected_ust,(len(prior_rows),len(expected_ust))
assert len(base204)+len(prior_rows)==7730
expected_names=json.loads((pathlib.Path(__file__).resolve().parent/'native-selection-handoff-names.json').read_text())
assert set(expected_names)<=set(r[1] for r in rows),set(expected_names)-set(r[1] for r in rows)
print('EXACT_210_BASE_DECLARATIONS',7730,'PASS; HANDOFF_THEOREMS',len(expected_names),'PASS')

required_e8={'source_arity','difference_selects_code','translation_preserves_affine','translation_transitive','not_full_permutation_symmetry','word_rule','word_coord_reduced','residue_exists','rule_residue','lift_iff_rule','inverse_left','target_iff_rule','inverse_right','exact_integer_image','norm_transport','sign_residue','metric_uniform'}
assert {'ROVGRID.E8LogicalReconstruction.'+n for n in required_e8} <= {r[1] for r in rows if r[0]=='E8LogicalReconstruction'}
print('E8 EXACT NEW THEOREM COVERAGE',len(required_e8))

required_rigidity={'Bridge8.'+n for n in ['extract','lift','metric','pairNorm','image','onto','undo','redo','scaled']} | {'Glue.'+n for n in ['whole','selected','reverse','rigidity','aff','bits']} | {'Rigidity.'+n for n in ['least','principal','conjugate','classification','pointOnly','oneFlipMetric']}
assert required_rigidity <= {r[1] for r in rows}, required_rigidity-{r[1] for r in rows}
print('CODEX 21 THEOREM COVERAGE',len(required_rigidity))

# Preserve every theorem/axiom row of the complete verified 225, not merely the frozen base.
base225=[r for r in rows if r[0]!='BinduPossibilityView']
assert len(base225)==8224,len(base225)
assert hashlib.sha256(json.dumps(base225,ensure_ascii=True,separators=(',',':')).encode()).hexdigest()=='69a3891496092299977bf93ad6aca514a4a77725e62b753ff1c16b8455d64ae4'
new_names={'source_indistinguishable','source_not_injective','same_equivalence','source_factors','refinement_preserves','selection_agrees','selection_iff','distinct_selections_same_source','bool_source_not_injective','normalization_invariant','distinct_cardinalities_same_normalization'}
assert {'ROVGRID.BinduPossibilityView.'+n for n in new_names}<={r[1] for r in rows if r[0]=='BinduPossibilityView'}
prefix='ROVGRID.BinduPossibilityView.'
expected_generated={'CountRatio.mk.sizeOf_spec','CountRatio.mk.injEq','CountRatio.bounded','CountRatio.whole_pos','CountRatio.mk.inj','Selected.mk.sizeOf_spec','Selected.unique','Selected.admissible','Selected.mk.injEq','Selected.mk.inj'}
actual={}
for line in lines:
    if line.startswith('ROW|BinduPossibilityView|'):
        _,_,name,axioms=line.split('|',3)
        assert name.startswith(prefix) and name not in actual,line
        actual[name]=axioms.strip()
assert set(actual)=={prefix+n for n in new_names|expected_generated},actual
for name,axioms in actual.items():
    # Lean prints Array Name as #[], not []. The only two nonempty
    # axiom arrays observed are generated constructor injectivity iff lemmas.
    allowed='#['+'propext'+']' if name in {prefix+'CountRatio.mk.injEq',prefix+'Selected.mk.injEq'} else '#[]'
    assert axioms==allowed,(name,axioms,allowed)
print('EXACT_225_ROWS PASS; 11 NAMED BINDU THEOREMS AXIOM FREE')
