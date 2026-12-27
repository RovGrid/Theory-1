import Mathlib

/- ROVGRID_Complete | Theory-1 | 028ec73c34ca2eca0ab9da0ad9d74df6a12353b8 | ROVGRID_Complete.lean | historical check 49104890823 -/
section
/- ROVGRID — Amit Mike Rov
   Unified working source of the 37 theorems verified in run 48729088972.
   Source revision: bd2275621c4cfe2b6c04c88886df14e441f326b1.
   The two original verified files remain unchanged.
-/

namespace ROVGRID

set_option warningAsError true

def F (n : ℚ) : ℚ := 4 * n^3 + 4 * n

def T (n : ℚ) : ℚ := n * (n + 1) / 2

def R (n : ℚ) : ℚ := (2 * n)^2 - T n

-- Two exact representations of the four-dimensional shell polynomial.
theorem shell_polynomial (n : ℚ) :
    F n = ((n + 1)^4 - (n - 1)^4) / 2 := by
  unfold F
  ring

theorem cyclotomic_difference (n : ℚ) :
    F n = (n^2 + n + 1)^2 - (n^2 - n + 1)^2 := by
  unfold F
  ring

theorem remainder_polynomial (n : ℚ) :
    R n = (7 * n^2 - n) / 2 := by
  unfold R T
  ring

-- Factorization of the intersection equation on all rational inputs.
theorem balance_factor (k : ℚ) :
    F (3*k) - R (8*k) = 4*k*(k-2)*(27*k-2) := by
  unfold F R T
  ring

-- The rational domain has THREE roots; the positive integer domain has ONE.
theorem rational_roots (k : ℚ) :
    F (3*k) = R (8*k) ↔ k = 0 ∨ k = 2 ∨ k = 2/27 := by
  constructor
  · intro h
    have hz : 4*k*(k-2)*(27*k-2) = 0 := by
      rw [← balance_factor k, h, sub_self]
    rcases mul_eq_zero.mp hz with hl | hr
    · rcases mul_eq_zero.mp hl with h4k | hk2
      · left; linarith
      · right; left; linarith
    · right; right; linarith
  · intro h
    rcases h with h0 | h2 | h27
    · subst k; norm_num [F, R, T]
    · subst k; norm_num [F, R, T]
    · rw [h27]; norm_num [F, R, T]

theorem unique_positive_integer (k : ℤ) (hk : 0 < k) :
    F (3*(k : ℚ)) = R (8*(k : ℚ)) ↔ k = 2 := by
  constructor
  · intro h
    have hz : (4 : ℚ)*(k : ℚ)*((k : ℚ)-2)*(27*(k : ℚ)-2) = 0 := by
      rw [← balance_factor (k : ℚ), h, sub_self]
    have hzInt : (4 : ℤ)*k*(k-2)*(27*k-2) = 0 := by
      exact_mod_cast hz
    rcases mul_eq_zero.mp hzInt with hl | hr
    · rcases mul_eq_zero.mp hl with h4k | hk2
      · omega
      · omega
    · omega
  · intro h
    subst k
    norm_num [F, R, T]

theorem core_values :
    F 6 = 888 ∧ R 16 = 888 ∧ T 16 = 136 ∧
      (32 : ℚ)^2 = 1024 ∧ (24 : ℚ)*37 = 888 := by
  norm_num [F, R, T]

theorem core_identity : (32 : ℚ)^2 = T 16 + F 6 := by
  norm_num [F, T]

#print axioms shell_polynomial
#print axioms cyclotomic_difference
#print axioms remainder_polynomial
#print axioms balance_factor
#print axioms rational_roots
#print axioms unique_positive_integer
#print axioms core_values
#print axioms core_identity

end ROVGRID


namespace ROVGRID

set_option warningAsError true

-- Finite differences: the cubic's discrete invariant is independent of n.
theorem first_difference (n : ℚ) :
    F (n+1) - F n = 12*n^2 + 12*n + 8 := by
  unfold F
  ring

theorem second_difference (n : ℚ) :
    F (n+2) - 2*F (n+1) + F n = 24*(n+1) := by
  unfold F
  ring

theorem third_difference (n : ℚ) :
    F (n+3) - 3*F (n+2) + 3*F (n+1) - F n = 24 := by
  unfold F
  ring

-- General scaling law; no restriction to the selected ratio 3:8.
theorem scaled_factor (a b k : ℚ) :
    F (a*k) - R (b*k) =
      k * (4*a^3*k^2 - (7*b^2/2)*k + 4*a + b/2) := by
  unfold F R T
  ring

theorem scaled_nonzero (a b k : ℚ) (hk : k ≠ 0) :
    F (a*k) = R (b*k) ↔
      4*a^3*k^2 - (7*b^2/2)*k + 4*a + b/2 = 0 := by
  constructor
  · intro h
    have hz : k * (4*a^3*k^2 - (7*b^2/2)*k + 4*a + b/2) = 0 := by
      rw [← scaled_factor a b k, h, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left hk
  · intro h
    have hz := scaled_factor a b k
    rw [h, mul_zero] at hz
    exact sub_eq_zero.mp hz

-- Second decomposition from the corpus: union and complement.
def H (k : ℚ) : ℚ := 16*k^3 + 4*k
def C (k : ℚ) : ℚ := 112*k^3 - 4*k
def V (k : ℚ) : ℚ := 128*k^3

theorem union_inclusion_exclusion (k : ℚ) :
    H k = 16*k^3 + 8*k - 4*k := by
  unfold H
  ring

theorem cubic_partition (k : ℚ) :
    H k + C k = V k := by
  unfold H C V
  ring

theorem cubic_balance (k : ℚ) :
    F (3*k) - C k = -4*k*(k-2)*(k+2) := by
  unfold F C
  ring

theorem cubic_balance_positive (k : ℚ) (hk : 0 < k) :
    F (3*k) = C k ↔ k = 2 := by
  constructor
  · intro h
    have hz : -4*k*(k-2)*(k+2) = 0 := by
      rw [← cubic_balance k, h, sub_self]
    rcases mul_eq_zero.mp hz with hl | hr
    · rcases mul_eq_zero.mp hl with h4k | hk2
      · linarith
      · linarith
    · linarith
  · intro h
    subst k
    norm_num [F, C]

theorem complement_difference (k : ℚ) :
    C k - R (8*k) = 112*k^2*(k-2) := by
  unfold C R T
  ring

theorem triple_intersection_positive (k : ℚ) (hk : 0 < k) :
    (F (3*k) = R (8*k) ∧ F (3*k) = C k) ↔ k = 2 := by
  constructor
  · intro h
    exact (cubic_balance_positive k hk).mp h.2
  · intro h
    subst k
    norm_num [F, R, T, C]

theorem simultaneous_partition :
    V 2 = 1024 ∧ H 2 = 136 ∧ C 2 = 888 ∧
      T 16 = H 2 ∧ R 16 = C 2 ∧ (32 : ℚ)^2 = V 2 := by
  norm_num [V, H, C, T, R]

-- Signs of the original difference on the positive rational domain.
theorem sign_small (k : ℚ) (hk : 0 < k) (h : k < 2/27) :
    R (8*k) < F (3*k) := by
  have h1 : 0 < 4*k := by linarith
  have h2 : k-2 < 0 := by linarith
  have h3 : 27*k-2 < 0 := by linarith
  have hp := mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h1 h2) h3
  rw [← balance_factor k] at hp
  exact sub_pos.mp hp

theorem sign_middle (k : ℚ) (hl : 2/27 < k) (hr : k < 2) :
    F (3*k) < R (8*k) := by
  have h1 : 0 < 4*k := by linarith
  have h2 : k-2 < 0 := by linarith
  have h3 : 0 < 27*k-2 := by linarith
  have hp := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 h2) h3
  rw [← balance_factor k] at hp
  exact sub_neg.mp hp

theorem sign_large (k : ℚ) (hk : 2 < k) :
    R (8*k) < F (3*k) := by
  have h1 : 0 < 4*k := by linarith
  have h2 : 0 < k-2 := by linarith
  have h3 : 0 < 27*k-2 := by linarith
  have hp := mul_pos (mul_pos h1 h2) h3
  rw [← balance_factor k] at hp
  exact sub_pos.mp hp

#print axioms first_difference
#print axioms second_difference
#print axioms third_difference
#print axioms scaled_factor
#print axioms scaled_nonzero
#print axioms union_inclusion_exclusion
#print axioms cubic_partition
#print axioms cubic_balance
#print axioms cubic_balance_positive
#print axioms complement_difference
#print axioms triple_intersection_positive
#print axioms simultaneous_partition
#print axioms sign_small
#print axioms sign_middle
#print axioms sign_large

end ROVGRID

namespace ROVGRID.Phase

set_option warningAsError true

-- Algebraic operator identities, valid in any ring (including endomorphism rings).
theorem eighth_power {A : Type*} [Ring A] (L : A)
    (h : L^4 = -1) : L^8 = 1 := by
  calc
    L^8 = (L^4)^2 := by rw [← pow_mul]
    _ = 1 := by rw [h]; simp

theorem folded_square {A : Type*} [Ring A] (L : A)
    (h : L^4 = -1) : (L^2)^2 = -1 := by
  rw [← pow_mul]
  exact h

theorem folded_fourth {A : Type*} [Ring A] (L : A)
    (h : L^4 = -1) : (L^2)^4 = 1 := by
  rw [← pow_mul]
  exact eighth_power L h

theorem folded_not_order_two {A : Type*} [Ring A] (L : A)
    (h : L^4 = -1) (hn : (-1 : A) ≠ 1) :
    (L^2)^2 ≠ 1 := by
  rw [folded_square L h]
  exact hn

-- An eigenvalue satisfying the original fourth-power constraint
-- has eighth power one. Squaring folds its phase to fourth order.
theorem folded_eigenvalue (z : ℂ) (h : z^4 = -1) :
    (z^2)^2 = -1 ∧ (z^2)^4 = 1 := by
  exact ⟨folded_square z h, folded_fourth z h⟩

-- Under the stronger constraint L^4=-I, only two folded eigenvalues
-- are possible over the complex numbers, not four.
theorem folded_eigenvalue_classification (z : ℂ) (h : z^4 = -1) :
    z^2 = Complex.I ∨ z^2 = -Complex.I := by
  have hs : (z^2)^2 = -1 := folded_square z h
  have hp : (z^2 - Complex.I) * (z^2 + Complex.I) = 0 := by
    linear_combination hs - Complex.I_sq
  rcases mul_eq_zero.mp hp with h1 | h2
  · left
    exact sub_eq_zero.mp h1
  · right
    linear_combination h2

-- General fourth roots, with no stronger negative-square constraint.
theorem fourth_root_classification (z : ℂ) (h : z^4 = 1) :
    z = 1 ∨ z = -1 ∨ z = Complex.I ∨ z = -Complex.I := by
  have hp : (z-1)*(z+1)*(z-Complex.I)*(z+Complex.I) = 0 := by
    linear_combination h - (z^2-1)*Complex.I_sq
  rcases mul_eq_zero.mp hp with h123 | h4
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · left
        exact sub_eq_zero.mp h1
      · right; left
        linear_combination h2
    · right; right; left
      exact sub_eq_zero.mp h3
  · right; right; right
    linear_combination h4

-- A concrete finite-state model, not a derivation from E8.
abbrev Vacuum := Fin 136
abbrev Dynamic := Fin 222 × Fin 4
abbrev Cell := Vacuum ⊕ Dynamic

theorem dynamic_card : Fintype.card Dynamic = 888 := by
  simp [Dynamic]

theorem cell_card : Fintype.card Cell = 1024 := by
  simp [Cell, Vacuum, Dynamic]

-- A four-phase cycle on each of 222 independent labels.
def phaseStep (x : Dynamic) : Dynamic := (x.1, x.2 + 1)

theorem phaseStep_four (x : Dynamic) :
    phaseStep (phaseStep (phaseStep (phaseStep x))) = x := by
  rcases x with ⟨j, i⟩
  apply Prod.ext
  · rfl
  · change (((i + 1) + 1) + 1) + 1 = i
    fin_cases i <;> decide

theorem phaseStep_two_ne (x : Dynamic) :
    phaseStep (phaseStep x) ≠ x := by
  rcases x with ⟨j, i⟩
  fin_cases i <;> simp [phaseStep, Fin.ext_iff]

-- Conditional dispersion result: evenness removes odd polynomial coefficients.
theorem odd_coefficients_zero (a b c d : ℚ)
    (h : ∀ p : ℚ, a + b*p + c*p^2 + d*p^3 =
      a + b*(-p) + c*(-p)^2 + d*(-p)^3) :
    b = 0 ∧ d = 0 := by
  have h1 := h 1
  have h2 := h 2
  norm_num at h1 h2
  constructor <;> linarith

-- Evenness alone does not exclude a linear dependence on |p|.
theorem even_linear_magnitude :
    (∀ p : ℚ, |(-p)| = |p|) ∧ (∀ p : ℚ, 0 ≤ p → |p| = p) := by
  exact ⟨abs_neg, fun p hp => abs_of_nonneg hp⟩

-- A geometric area fraction gives the same energy fraction only
-- under a condition on the mean densities (here with positive total).
theorem area_energy_bridge (a b : ℚ) (h : 2*a+b ≠ 0) :
    2*a/(2*a+b) = 2/3 ↔ a = b := by
  constructor
  · intro he
    have hx : 2*a = (2/3)*(2*a+b) := (div_eq_iff h).mp he
    linarith
  · intro he
    apply (div_eq_iff h).mpr
    rw [he]
    ring

#print axioms eighth_power
#print axioms folded_square
#print axioms folded_fourth
#print axioms folded_not_order_two
#print axioms folded_eigenvalue
#print axioms folded_eigenvalue_classification
#print axioms fourth_root_classification
#print axioms dynamic_card
#print axioms cell_card
#print axioms phaseStep_four
#print axioms phaseStep_two_ne
#print axioms odd_coefficients_zero
#print axioms even_linear_magnitude
#print axioms area_energy_bridge

end ROVGRID.Phase
end
