import Mathlib

/-!
# ROVGRID — Exact Distinct Harmonic Reconstruction: verified-scope candidate

This module deliberately contains only the lemmas written below.
The full CRT existence theorem, torus injectivity equivalence, and exact
minimality are NOT asserted here. See the complete CODEX_TASK.md.
No assumptions replacing the missing construction, and no proof placeholders.
-/

namespace ROVGRID.ExactDistinctHarmonic

def minChannels (E : ℕ) : ℕ := (3 * (E + 1) + 1) / 2

theorem minChannels_zero : minChannels 0 = 2 := by decide

theorem minChannels_one : minChannels 1 = 3 := by decide

theorem minChannels_period (E : ℕ) :
    minChannels (E + 2) = minChannels E + 3 := by
  unfold minChannels
  omega

theorem minChannels_bound (E M : ℕ) (h : 3 * (E + 1) ≤ 2 * M) :
    minChannels E ≤ M := by
  unfold minChannels
  omega

theorem survivor_bound (E : ℕ) (h : 2 ≤ E) :
    3 ≤ minChannels E - E := by
  unfold minChannels
  omega

theorem projective_capacity (E : ℕ) :
    minChannels E ≤ 3 * (minChannels E - E - 1) := by
  unfold minChannels
  omega

/-- The arithmetic counting step after classifying rows by their parity. -/
theorem parity_count_lower_bound (E n00 n01 n10 n11 : ℕ)
    (hx : E + 1 ≤ n10 + n11)
    (hy : E + 1 ≤ n01 + n11)
    (hxy : E + 1 ≤ n01 + n10) :
    minChannels E ≤ n00 + n01 + n10 + n11 := by
  apply minChannels_bound
  omega

/-- A row detects either zero or two of the three nontrivial sign changes. -/
def detects (n : ℕ) : ℕ := if n % 2 = 0 then 0 else 1

theorem parity_row (a b : ℕ) :
    detects a + detects b + detects (a + b) ≤ 2 := by
  unfold detects
  split <;> split <;> split <;> omega

theorem unit_preservation (x y : ℝ) :
    (x^2-y^2)^2 + (2*x*y)^2 = (x^2+y^2)^2 := by
  ring

section Group
variable {G : Type*} [CommGroup G]

theorem harmonic_recover (z : G) : z^3 / z^2 = z := by
  apply div_eq_iff_eq_mul.mpr
  simp only [pow_succ, pow_zero, one_mul, mul_one]
  <;> ac_rfl
theorem harmonic_closure (z : G) : (z^2)^3 = (z^3)^2 := by group

theorem base_uv (x y : G) :
    (x*y)^2/(x*y^2) = x ∧ (x*y^2)/(x*y) = y := by
  constructor <;> apply div_eq_iff_eq_mul.mpr <;>
    simp only [pow_succ, pow_zero, one_mul, mul_one] <;> ac_rfl

theorem base_uw (x y : G) :
    (x*y)^3/(x^2*y^3) = x ∧ (x^2*y^3)/(x*y)^2 = y := by
  constructor <;> apply div_eq_iff_eq_mul.mpr <;>
    simp only [pow_succ, pow_zero, one_mul, mul_one] <;> ac_rfl

theorem base_vw (x y : G) :
    (x^2*y^3)^2/(x*y^2)^3 = x ∧ (x*y^2)^2/(x^2*y^3) = y := by
  constructor <;> apply div_eq_iff_eq_mul.mpr <;>
    simp only [pow_succ, pow_zero, one_mul, mul_one] <;> ac_rfl

end Group

def det (a b c d : ℤ) : ℤ := a*d-c*b

theorem base_determinants :
    det 1 1 1 2 = 1 ∧ det 1 1 2 3 = 1 ∧ det 1 2 2 3 = -1 := by
  decide

theorem nonunit_determinant_control :
    det 1 1 1 3 = 2 ∧ det 1 1 3 3 = 0 := by
  decide

#print axioms minChannels_zero
#print axioms minChannels_one
#print axioms minChannels_period
#print axioms minChannels_bound
#print axioms survivor_bound
#print axioms projective_capacity
#print axioms parity_count_lower_bound
#print axioms parity_row
#print axioms unit_preservation
#print axioms harmonic_recover
#print axioms harmonic_closure
#print axioms base_uv
#print axioms base_uw
#print axioms base_vw
#print axioms base_determinants
#print axioms nonunit_determinant_control

end ROVGRID.ExactDistinctHarmonic
