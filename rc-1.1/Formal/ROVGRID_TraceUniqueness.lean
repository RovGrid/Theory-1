import Mathlib
import ROVGRID_Hopf160Concrete

/- ROVGRID_TraceUniqueness | Theory-1 | 0069dcf796026b29b54115be67eb3cbdb5ef85bf | ROVGRID_TraceUniqueness.lean | historical check 49104890823 -/
section
namespace ROVGRID.TraceUniqueness
open scoped BigOperators
set_option warningAsError true

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℚ

def unit {d : ℕ} (i j : Fin d) : Mat d :=
  fun a b => if a = i ∧ b = j then 1 else 0

theorem unit_mul {d : ℕ} (i j k l : Fin d) :
    unit i j * unit k l = if j = k then unit i l else 0 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · by_cases h : j = k
    · subst k
      by_cases ha : a = i <;> by_cases hb : b = l <;> simp [unit, ha, hb]
    · simp [unit, h]
  · intro x _ hx
    simp [unit, hx]
  · simp

theorem diag_sum {d : ℕ} :
    (∑ i : Fin d, unit i i) = (1 : Mat d) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single a]
  · by_cases h : a = b <;> simp [unit, h, eq_comm]
  · intro i _ hi
    simp [unit, Ne.symm hi]
  · simp

theorem expansion {d : ℕ} (X : Mat d) :
    X = ∑ i, ∑ j, X i j • unit i j := by
  ext a b
  symm
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp [unit]
    · intro j _ hj
      simp [unit, Ne.symm hj]
    · simp
  · intro i _ hi
    simp [unit, Ne.symm hi]
  · simp

theorem offdiag_zero {d : ℕ} (T : Mat d →ₗ[ℚ] ℚ)
    (hc : ∀ X Y, T (X*Y) = T (Y*X))
    (i j : Fin d) (h : i ≠ j) : T (unit i j) = 0 := by
  have hh := hc (unit i j) (unit j j)
  simpa [unit_mul, Ne.symm h] using hh

theorem diag_equal {d : ℕ} (T : Mat d →ₗ[ℚ] ℚ)
    (hc : ∀ X Y, T (X*Y) = T (Y*X))
    (i j : Fin d) : T (unit i i) = T (unit j j) := by
  simpa [unit_mul] using hc (unit i j) (unit j i)

theorem normalized_trace_unique {d : ℕ} (hd : 0 < d)
    (T : Mat d →ₗ[ℚ] ℚ) (hI : T 1 = 1)
    (hc : ∀ X Y, T (X*Y) = T (Y*X)) (X : Mat d) :
    T X = X.trace / (d : ℚ) := by
  let i0 : Fin d := ⟨0, hd⟩
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  have hdiag : ∀ i, T (unit i i) = T (unit i0 i0) :=
    fun i => diag_equal T hc i i0
  have hsum : (d : ℚ) * T (unit i0 i0) = 1 := by
    calc
      _ = ∑ i : Fin d, T (unit i i) := by simp [hdiag]
      _ = T (∑ i : Fin d, unit i i) := by simp
      _ = 1 := by rw [diag_sum, hI]
  have hval : T (unit i0 i0) = 1 / (d : ℚ) := by
    apply (eq_div_iff hdq).2
    simpa [mul_comm] using hsum
  calc
    T X = T (∑ i, ∑ j, X i j • unit i j) :=
      congrArg (fun Y => T Y) (expansion X)
    _ = ∑ i, ∑ j, X i j * T (unit i j) := by
      simp [smul_eq_mul]
    _ = ∑ i, X i i * (1 / (d : ℚ)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · rw [hdiag, hval]
      · intro j _ hj
        rw [offdiag_zero T hc i j (Ne.symm hj), mul_zero]
      · simp
    _ = X.trace / (d : ℚ) := by
      rw [← Finset.sum_mul]
      simp [Matrix.trace, Matrix.diag, div_eq_mul_inv]

open ROVGRID.Hopf160Concrete

theorem hopf_trace_closure (T : Mat 160 →ₗ[ℚ] ℚ)
    (hI : T 1 = 1) (hc : ∀ X Y, T (X*Y) = T (Y*X)) :
    T P = 36/160 ∧ T Q = 37/160 ∧ T J = 1/160 ∧ T Q - T P = 1/160 := by
  have hp := normalized_trace_unique (by decide : 0 < (160 : ℕ)) T hI hc P
  have hq := normalized_trace_unique (by decide : 0 < (160 : ℕ)) T hI hc Q
  have hj := normalized_trace_unique (by decide : 0 < (160 : ℕ)) T hI hc J
  have hpt : P.trace = 36 := by
    rw [← rank_cast_eq_trace P pp, rank_P]
    norm_num
  have hqt : Q.trace = 37 := by
    rw [← rank_cast_eq_trace Q qq, rank_Q]
    norm_num
  rw [hpt] at hp
  rw [hqt] at hq
  rw [trace_J] at hj
  norm_num at hp hq hj ⊢
  exact ⟨hp, hq, hj, by linarith⟩

-- The electroweak identification is equivalent to an additional coupling constraint.
theorem coupling_equivalence (g h : ℝ) (hg : 0 < g) :
    h^2 / (g^2+h^2) = 37/160 ↔ h^2/g^2 = 37/123 := by
  have hg2 : 0 < g^2 := by positivity
  have hs : 0 < g^2+h^2 := by positivity
  constructor
  · intro he
    have he' := (div_eq_iff (ne_of_gt hs)).mp he
    apply (div_eq_iff (ne_of_gt hg2)).mpr
    linarith
  · intro he
    have he' := (div_eq_iff (ne_of_gt hg2)).mp he
    apply (div_eq_iff (ne_of_gt hs)).mpr
    linarith

-- The purely algebraic trace result alone cannot select the physical coupling.
theorem coupling_not_fixed :
    (1:ℚ)^2 / ((1:ℚ)^2+(1:ℚ)^2) ≠ 37/160 ∧
    ((1:ℚ)/2)^2 / ((1:ℚ)^2+((1:ℚ)/2)^2) ≠ 37/160 := by
  norm_num

#print axioms unit_mul
#print axioms diag_sum
#print axioms expansion
#print axioms offdiag_zero
#print axioms diag_equal
#print axioms normalized_trace_unique
#print axioms hopf_trace_closure
#print axioms coupling_equivalence
#print axioms coupling_not_fixed
end ROVGRID.TraceUniqueness
end
