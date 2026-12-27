import Mathlib

/- LeanLab | Theory-1 | 028ec73c34ca2eca0ab9da0ad9d74df6a12353b8 | LeanLab.lean | historical check 49104890823 -/
section
namespace LeanLab

theorem arithmetic_smoke : (2 : ℕ) + 2 = 4 := by
  norm_num

theorem algebra_smoke (x : ℚ) : (x + 1)^2 = x^2 + 2*x + 1 := by
  ring

#print axioms arithmetic_smoke
#print axioms algebra_smoke

end LeanLab
end
