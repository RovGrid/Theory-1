import Mathlib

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
