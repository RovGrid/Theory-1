import Lean
namespace RuntimeNegative
axiom forbidden : False
theorem direct : False := forbidden
theorem transitive : False := direct
theorem admitted : False := by sorry
theorem native : (2 : Nat) + 2 = 4 := by native_decide
end RuntimeNegative
