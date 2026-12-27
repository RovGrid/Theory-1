import Mathlib

/- Cycles 31–32, independent real-lift formalization. These statements
   isolate the sharp diameter inequality and its matching witness.
   The circular branch and Chebyshev-center steps are not asserted here. -/
namespace ROVGRID.HarmonicDimension
open Finset

theorem diameter_bound {ι : Type*} [Fintype ι]
    (a eps : ℝ) (b : ι → ℝ)
    (hpair : ∀ j, |a + b j| ≤ 2 * eps)
    (hsum : |∑ j, b j| ≤ 2 * eps) :
    (Fintype.card ι : ℝ) * |a| ≤ 2 * eps * (Fintype.card ι + 1) := by
  classical
  have heq : (Fintype.card ι : ℝ) * a = (∑ j, (a + b j)) - ∑ j, b j := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    ring
  have hnonneg : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  calc
    (Fintype.card ι : ℝ) * |a| = |(Fintype.card ι : ℝ) * a| := by rw [abs_mul, abs_of_nonneg hnonneg]
    _ = |(∑ j, (a + b j)) - ∑ j, b j| := by rw [heq]
    _ ≤ |∑ j, (a + b j)| + |∑ j, b j| := by
      simpa [sub_eq_add_neg] using abs_add_le (∑ j, (a + b j)) (-(∑ j, b j))
    _ ≤ (∑ j, |a + b j|) + 2 * eps := add_le_add (Finset.abs_sum_le_sum_abs _ _) hsum
    _ ≤ (∑ _j : ι, 2 * eps) + 2 * eps := add_le_add (Finset.sum_le_sum fun j _ => hpair j) le_rfl
    _ = 2 * eps * (Fintype.card ι + 1) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      ring

/-- With n=d−1 other coordinates, the explicit indistinguishable-pair
    construction saturates the diameter inequality. For an observed
    product containing k other coordinates, its lifted difference is
    either k*b or a+k*b. -/
theorem witness_bounds (n k : ℕ) (hn : 0 < n) (hk : k ≤ n)
    (eps : ℝ) (he : 0 ≤ eps) :
    let a := 2 * ((n : ℝ) + 1) * eps / (n : ℝ)
    let b := -2 * eps / (n : ℝ)
    |(k : ℝ) * b| ≤ 2 * eps ∧
    (0 < k → |a + (k : ℝ) * b| ≤ 2 * eps) := by
  dsimp
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hkR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  constructor
  · rw [abs_le]
    constructor
    · rw [← mul_div_assoc, le_div_iff₀ hnR]
      nlinarith [mul_nonneg (sub_nonneg.mpr hkR) he]
    · rw [← mul_div_assoc, div_le_iff₀ hnR]
      nlinarith [mul_nonneg hk0 he, mul_nonneg hnR.le he]
  · intro hkpos
    have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hkpos
    rw [← mul_div_assoc, ← add_div, abs_le]
    constructor
    · rw [le_div_iff₀ hnR]
      nlinarith [mul_nonneg (sub_nonneg.mpr hkR) he, mul_nonneg hnR.le he]
    · rw [div_le_iff₀ hnR]
      nlinarith [mul_nonneg (sub_nonneg.mpr hk1) he]

#print axioms diameter_bound
#print axioms witness_bounds
end ROVGRID.HarmonicDimension
