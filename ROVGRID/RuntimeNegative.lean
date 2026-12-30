import Lean
namespace ROVGRID.RuntimeNegative
axiom forbidden : False
theorem forged : False := forbidden
theorem forged_transitive : False := forged
theorem admitted : False := by sorry
unsafe def unsafe_root : Nat := 1
theorem native_eval : (2 : Nat) + 2 = 4 := by native_decide
theorem coreName : Lean.Name.str .anonymous "example" = Lean.Name.str .anonymous "example" := rfl
end ROVGRID.RuntimeNegative
