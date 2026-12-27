import Temporal
namespace Atlas.Exact
open ROVGRID.Temporal
def components := [[16,13,10,22],[13,10,10,19],[20,6,2]]
theorem amounts : components.map (value standard) = [520,160,208] ∧
    components.map (value ordinal) = [61,52,28] ∧
    components.map (value small) = [16,7,10] := by decide +kernel
theorem totals : value standard components.flatten = 888 ∧
    value ordinal components.flatten = 141 ∧
    value small components.flatten = 33 := by decide +kernel
theorem english : ([1,13,9,20,13,9,11,5,18,15,22] : List Nat).sum = 136 := by decide
theorem phrase : value standard [22,22,2,6,14,14,6,2,5] = 921 ∧
    value standard [22,2,6,14,5] = 463 := by decide +kernel
end Atlas.Exact
#print axioms Atlas.Exact.amounts
#print axioms Atlas.Exact.totals
#print axioms Atlas.Exact.english
#print axioms Atlas.Exact.phrase
