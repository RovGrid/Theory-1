import Mathlib

/-!
# ROVGRID — Reality Offset Kernel
Research candidate, separate from the audited RationalIntegralClosure commit.

The classical positive integral for 22/7 - pi is used as an independent
rational-function definition of the offset, not as a new formula for pi.
The selection of this kernel by ROVGRID's axioms is an open question.
The original integer lattice remains unchanged. The corrected observable
is real-valued and is not itself the original rational lattice ratio.

Next formalization: integrate the decomposition on [0,1], evaluate the
polynomial primitive and the arctangent term, and prove convergence of
the corrected observable. No assertion of CI verification is made here.
-/

namespace ROVGRID.RealityOffset

def kernel (x : ℝ) : ℝ :=
  x^4 * (1 - x)^4 / (1 + x^2)

def polynomial (x : ℝ) : ℝ :=
  x^6 - 4*x^5 + 5*x^4 - 4*x^2 + 4

def offset : ℝ :=
  ∫ x in (0 : ℝ)..1, kernel x

theorem kernel_decomposition (x : ℝ) :
    kernel x = polynomial x - 4 / (1 + x^2) := by
  have h : 1 + x^2 ≠ 0 := by positivity
  unfold kernel polynomial
  field_simp [h] <;> ring

theorem kernel_nonnegative (x : ℝ) : 0 ≤ kernel x := by
  unfold kernel
  positivity

theorem polynomial_integral_value :
    (1 : ℚ)/7 - 4/6 + 5/5 - 4/3 + 4 = 22/7 := by
  norm_num

def corrected (D : ℝ) : ℝ := 22/7 - offset - 6/D

theorem correction_preserves_difference (D : ℝ) :
    corrected D = (22/7 - 6/D) - offset := by
  unfold corrected
  ring

#print axioms kernel_decomposition
#print axioms kernel_nonnegative
#print axioms polynomial_integral_value
#print axioms correction_preserves_difference

end ROVGRID.RealityOffset
