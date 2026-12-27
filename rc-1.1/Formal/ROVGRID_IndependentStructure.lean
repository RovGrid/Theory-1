import ROVGRID_GenesisContainerUniqueness

/- ROVGRID_IndependentStructure | Lab | a3be82be248b937b1d915fc4948cf07b28b7a508 | ROVGRID_IndependentStructure.lean | historical check 50660816358 -/
section
namespace ROVGRID.IndependentStructure

-- q (alphabet size) and n (number of positions) are independent.
-- The word-space exponents 5 and 4 and the closure rule are retained.
def U (q n : ℚ) : ℚ := 1 + n * (q * (q - 1) / 2)
def D (q n : ℚ) : ℚ := 1 + n * q * (q - 1)
def E (q n : ℚ) : ℚ := 2 * D q n - 1
def G (q n : ℚ) : ℚ := D q n * (E q n - 1) / n
abbrev R := ROVGRID.GenesisContainer.R

theorem directed_count (q n : ℚ) : D q n = 2 * U q n - 1 := by
  unfold D U
  ring

theorem geometric_polynomial (q n : ℚ) (hn : n ≠ 0) :
    G q n = 2 * q * (q - 1) * D q n := by
  unfold G E
  apply (div_eq_iff hn).2
  unfold D
  ring

theorem residual_factorization (q n : ℚ) (hn : n ≠ 0) :
    R q - G q n =
      q * (q - 1)^2 * (2*q^2 + 3*q + 4 - 4*n*q) / 2 := by
  rw [geometric_polynomial q n hn]
  change q^5 - q^2*(q^2+1)/2 - 2*q*(q-1)*D q n = _
  unfold D
  ring

-- Normalization is a central projection in homogeneous coordinates
-- on the domain where the scale is nonzero.
def projectionScale (q : ℚ) : ℚ := q*(q-1)^2/2

theorem projection_scale_positive (q : ℚ) (hq : 2 ≤ q) :
    0 < projectionScale q := by
  have h0 : 0 < q := by linarith
  have h1 : 0 < q-1 := by linarith
  unfold projectionScale
  positivity

theorem central_projection (q n : ℚ) (hq : 2 ≤ q) (hn : n ≠ 0) :
    (R q - G q n) / projectionScale q =
      2*q^2 + 3*q + 4 - 4*n*q := by
  apply (div_eq_iff (ne_of_gt (projection_scale_positive q hq))).2
  rw [residual_factorization q n hn]
  unfold projectionScale
  ring

theorem closure_equation (q n : ℚ) (hq : 2 ≤ q) (hn : n ≠ 0) :
    R q = G q n ↔ 4*n*q = 2*q^2 + 3*q + 4 := by
  constructor
  · intro h
    have h0 : q ≠ 0 := by intro hz; linarith
    have h1 : q - 1 ≠ 0 := by intro hz; linarith
    have hf := residual_factorization q n hn
    rw [h, sub_self] at hf
    have hz : q * (q - 1)^2 * (2*q^2 + 3*q + 4 - 4*n*q) = 0 := by
      linarith
    have hb := (mul_eq_zero.mp hz).resolve_left
      (mul_ne_zero h0 (pow_ne_zero 2 h1))
    linarith
  · intro h
    have hz : 2*q^2 + 3*q + 4 - 4*n*q = 0 := by linarith
    have hf := residual_factorization q n hn
    rw [hz, mul_zero, zero_div] at hf
    linarith

/-- Joint uniqueness: neither q = 4 nor n = q - 1 is assumed. -/
theorem independent_unique (q n : ℕ) (hq : 2 ≤ q) (hn : 1 ≤ n) :
    R (q : ℚ) = G (q : ℚ) (n : ℚ) ↔ q = 4 ∧ n = 3 := by
  constructor
  · intro h
    have hqQ : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
    have hnQ : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have he := (closure_equation (q : ℚ) (n : ℚ) hqQ (by linarith)).mp h
    have hiQ : (q : ℚ) * (4*(n : ℚ)-2*(q : ℚ)-3) = 4 := by
      nlinarith only [he]
    have hi : (q : ℤ) * (4*(n : ℤ)-2*(q : ℤ)-3) = 4 := by
      exact_mod_cast hiQ
    have hqZ : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
    have hm : 1 ≤ 4*(n : ℤ)-2*(q : ℤ)-3 := by
      by_contra hbad
      have hnon : 4*(n : ℤ)-2*(q : ℤ)-3 ≤ 0 := by omega
      have hp := mul_nonpos_of_nonneg_of_nonpos
        (show (0 : ℤ) ≤ (q : ℤ) by omega) hnon
      omega
    have hle : (q : ℤ) ≤ 4 := calc
      (q : ℤ) = (q : ℤ) * 1 := by ring
      _ ≤ (q : ℤ) * (4*(n : ℤ)-2*(q : ℤ)-3) :=
        mul_le_mul_of_nonneg_left hm (by omega)
      _ = 4 := hi
    have hq4 : q ≤ 4 := by exact_mod_cast hle
    have hc : q = 2 ∨ q = 3 ∨ q = 4 := by omega
    rcases hc with h2 | h3 | h4
    · subst q
      omega
    · subst q
      omega
    · subst q
      exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩
    norm_num [ROVGRID.GenesisContainer.R, G, E, D]

theorem arity_derived (q n : ℕ) (hq : 2 ≤ q) (hn : 1 ≤ n)
    (h : R (q : ℚ) = G (q : ℚ) (n : ℚ)) : n = q - 1 := by
  obtain ⟨rfl, rfl⟩ := (independent_unique q n hq hn).mp h
  decide

theorem old_model_bridge (q : ℚ) (hq : q ≠ 1) :
    G q (q-1) = ROVGRID.GenesisContainer.G q := by
  rw [geometric_polynomial q (q-1) (sub_ne_zero.mpr hq),
      ROVGRID.GenesisContainer.geometric_polynomial q hq,
      ROVGRID.GenesisContainer.directed_count]
  unfold D
  ring

theorem recovered_counts :
    U 4 3 = 19 ∧ D 4 3 = 37 ∧ E 4 3 = 73 ∧
    R 4 = 888 ∧ G 4 3 = 888 ∧
    D 4 3 * E 4 3 = 2701 ∧ D 4 3 + 3 * R 4 = 2701 := by
  norm_num [U, D, E, G, ROVGRID.GenesisContainer.R]

-- Scope audit: integrality and the fixed word-length exponents matter.
theorem rational_counterexample :
    R 2 = G 2 (9/4) ∧ (9/4 : ℚ) ≠ 3 := by
  norm_num [ROVGRID.GenesisContainer.R, G, E, D]

theorem free_exponent_counterexample :
    (4:ℚ)^8 - 4^2*(4^2+1)/2 = G 4 227 ∧ (227:ℕ) ≠ 3 := by
  norm_num [G, E, D]

#print axioms residual_factorization
#print axioms central_projection
#print axioms closure_equation
#print axioms independent_unique
#print axioms arity_derived
#print axioms old_model_bridge
#print axioms recovered_counts
#print axioms rational_counterexample
#print axioms free_exponent_counterexample

end ROVGRID.IndependentStructure
end
