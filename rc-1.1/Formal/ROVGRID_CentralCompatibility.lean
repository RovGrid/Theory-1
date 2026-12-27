import Mathlib

/- ROVGRID_CentralCompatibility | Lab | a3be82be248b937b1d915fc4948cf07b28b7a508 | ROVGRID_CentralCompatibility.lean | historical check 50660816358 -/
section
namespace ROVGRID.CentralCompatibility

-- q and n are independent; k counts one of two equal exterior blocks.
-- The central deletion condition is m = 2*k+1.
def residual (q : ℚ) (k : ℕ) : ℚ :=
  q^(2*k+1) - (q^(2*k) + q^k)/2

def geometric (q n : ℚ) : ℚ := 2*q*(q-1)*(1+n*q*(q-1))

-- Clear denominators over integers, so no truncated natural subtraction occurs.
def Closed (q n k : ℕ) : Prop :=
  2*(q:ℤ)^(2*k+1) - (q:ℤ)^(2*k) - (q:ℤ)^k =
    4*(q:ℤ)*((q:ℤ)-1)*(1+(n:ℤ)*(q:ℤ)*((q:ℤ)-1))

theorem closed_iff (q n k : ℕ) :
    Closed q n k ↔ residual (q:ℚ) k = geometric (q:ℚ) (n:ℚ) := by
  unfold Closed residual geometric
  constructor
  · intro h
    have hQ : 2*(q:ℚ)^(2*k+1) - (q:ℚ)^(2*k) - (q:ℚ)^k =
        4*(q:ℚ)*((q:ℚ)-1)*(1+(n:ℚ)*(q:ℚ)*((q:ℚ)-1)) := by
      exact_mod_cast h
    linarith only [hQ]
  · intro h
    have hQ : 2*(q:ℚ)^(2*k+1) - (q:ℚ)^(2*k) - (q:ℚ)^k =
        4*(q:ℚ)*((q:ℚ)-1)*(1+(n:ℚ)*(q:ℚ)*((q:ℚ)-1)) := by
      linarith only [h]
    exact_mod_cast hQ

private theorem cancel_first_power (q n j : ℕ) (hq : 2 ≤ q)
    (h : Closed q n (j+1)) :
    (q:ℤ)^j * (2*(q:ℤ)^(j+2) - (q:ℤ)^(j+1) - 1) =
      4*((q:ℤ)-1)*(1+(n:ℤ)*(q:ℤ)*((q:ℤ)-1)) := by
  have hp1 : (q:ℤ)^(2*(j+1)+1) = (q:ℤ)^(j+1)*(q:ℤ)^(j+2) := by
    rw [← pow_add]
    congr 1
    omega
  have hp2 : (q:ℤ)^(2*(j+1)) = (q:ℤ)^(j+1)*(q:ℤ)^(j+1) := by
    rw [← pow_add]
    congr 1
    omega
  unfold Closed at h
  rw [hp1, hp2, pow_succ (q:ℤ) j] at h
  have hz : (q:ℤ)*((q:ℤ)^j *
      (2*(q:ℤ)^(j+2) - (q:ℤ)^(j+1) - 1) -
      4*((q:ℤ)-1)*(1+(n:ℤ)*(q:ℤ)*((q:ℤ)-1))) = 0 := by
    rw [pow_succ (q:ℤ) j]
    linear_combination h
  have hqZ : (q:ℤ) ≠ 0 := by omega
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hqZ)

private theorem alphabet_bound (q n j : ℕ) (hq : 2 ≤ q) (he : Even q)
    (h : (q:ℤ)^j * (2*(q:ℤ)^(j+2) - (q:ℤ)^(j+1) - 1) =
      4*((q:ℤ)-1)*(1+(n:ℤ)*(q:ℤ)*((q:ℤ)-1))) :
    (q = 2 ∨ q = 4) ∧ 1 ≤ j := by
  obtain ⟨a, ha⟩ := he
  have hqa : (q:ℤ) = 2*(a:ℤ) := by
    have hh : q = 2*a := by omega
    exact_mod_cast hh
  have hj : 1 ≤ j := by
    by_contra hj
    have hj0 : j = 0 := by omega
    subst j
    simp only [pow_zero, zero_add, one_mul, pow_one] at h
    have hz : 2*((q:ℤ)^2 - (a:ℤ) -
        2*((q:ℤ)-1)*(1+(n:ℤ)*(q:ℤ)*((q:ℤ)-1))) = 1 := by
      linear_combination h + hqa
    omega
  obtain ⟨t, ht⟩ : ∃ t:ℕ, j = t+1 := ⟨j-1, by omega⟩
  subst j
  rw [pow_succ (q:ℤ) t] at h
  let W : ℤ := 4 + 4*(n:ℤ)*((q:ℤ)-1)^2 -
      (q:ℤ)^t*(2*(q:ℤ)^(t+1+2) - (q:ℤ)^(t+1+1) - 1)
  have hp : (q:ℤ)*W = 4 := by
    unfold W
    linear_combination -h
  have hW : 1 ≤ W := by
    by_contra hbad
    have hnW : W ≤ 0 := by omega
    have hn := mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ) ≤ (q:ℤ) by omega) hnW
    omega
  have hle : (q:ℤ) ≤ 4 := calc
    (q:ℤ) = (q:ℤ)*1 := by ring
    _ ≤ (q:ℤ)*W := mul_le_mul_of_nonneg_left hW (by omega)
    _ = 4 := hp
  exact ⟨by omega, by omega⟩

private theorem exponent_bound_two (n j : ℕ)
    (h : (2:ℤ)^j * (2*(2:ℤ)^(j+2) - (2:ℤ)^(j+1) - 1) =
      4*((2:ℤ)-1)*(1+(n:ℤ)*2*((2:ℤ)-1))) : j ≤ 2 := by
  by_contra hbad
  obtain ⟨t, ht⟩ : ∃ t:ℕ, j = t+3 := ⟨j-3, by omega⟩
  subst j
  have hp : (2:ℤ)^(t+3) = 8*(2:ℤ)^t := by
    rw [pow_add]
    ring
  rw [hp] at h
  have hz : 8*((2:ℤ)^t*(2*(2:ℤ)^(t+3+2) - (2:ℤ)^(t+3+1) - 1) - (n:ℤ)) = 4 := by
    linear_combination h
  omega

private theorem exponent_bound_four (n j : ℕ)
    (h : (4:ℤ)^j * (2*(4:ℤ)^(j+2) - (4:ℤ)^(j+1) - 1) =
      4*((4:ℤ)-1)*(1+(n:ℤ)*4*((4:ℤ)-1))) : j ≤ 2 := by
  by_contra hbad
  obtain ⟨t, ht⟩ : ∃ t:ℕ, j = t+3 := ⟨j-3, by omega⟩
  subst j
  have hp : (4:ℤ)^(t+3) = 64*(4:ℤ)^t := by
    rw [pow_add]
    ring
  rw [hp] at h
  have hz : 8*(8*(4:ℤ)^t*(2*(4:ℤ)^(t+3+2) - (4:ℤ)^(t+3+1) - 1) -
      18*(n:ℤ) - 1) = 4 := by
    linear_combination h
  omega

-- Exact classification for central deletion; unbounded natural parameters.
theorem central_classification (q n k : ℕ) (hq : 2 ≤ q) (he : Even q)
    (hk : 1 ≤ k) :
    Closed q n k ↔ (q = 2 ∧ n = 11 ∧ k = 3) ∨
      (q = 4 ∧ n = 3 ∧ k = 2) := by
  constructor
  · intro hc
    obtain ⟨j, hj⟩ : ∃ j:ℕ, k = j+1 := ⟨k-1, by omega⟩
    subst k
    have h := cancel_first_power q n j hq hc
    obtain ⟨hq24, hj1⟩ := alphabet_bound q n j hq he h
    rcases hq24 with h2 | h4
    · subst q
      have hj2 := exponent_bound_two n j h
      have hjcases : j = 1 ∨ j = 2 := by omega
      rcases hjcases with hj | hj
      · subst j
        norm_num at h
        omega
      · subst j
        norm_num at h
        left
        exact ⟨rfl, by omega, rfl⟩
    · subst q
      have hj2 := exponent_bound_four n j h
      have hjcases : j = 1 ∨ j = 2 := by omega
      rcases hjcases with hj | hj
      · subst j
        norm_num at h
        right
        exact ⟨rfl, by omega, rfl⟩
      · subst j
        norm_num at h
        omega
  · rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩) <;> norm_num [Closed]

-- A genuine finite-coordinate embedding implies the numerical compatibility condition.
theorem embedding_bound (n m : ℕ) (f : Fin n → Fin m) (hf : Function.Injective f) :
    n ≤ m := by
  simpa using Fintype.card_le_of_injective f hf

theorem central_compatibility (q n k m : ℕ) (hq : 2 ≤ q) (he : Even q)
    (hk : 1 ≤ k) (hm : m = 2*k+1) (hfit : n ≤ m) :
    residual (q:ℚ) k = geometric (q:ℚ) (n:ℚ) ↔
      q = 4 ∧ n = 3 ∧ k = 2 ∧ m = 5 := by
  constructor
  · intro h
    rcases (central_classification q n k hq he hk).mp ((closed_iff q n k).mpr h) with
      ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
    · omega
    · exact ⟨h1,h2,h3,by omega⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num [residual, geometric]

theorem embedding_compatibility (q n k m : ℕ) (hq : 2 ≤ q) (he : Even q)
    (hk : 1 ≤ k) (hm : m = 2*k+1)
    (f : Fin n → Fin m) (hf : Function.Injective f)
    (h : residual (q:ℚ) k = geometric (q:ℚ) (n:ℚ)) :
    q = 4 ∧ n = 3 ∧ k = 2 ∧ m = 5 :=
  (central_compatibility q n k m hq he hk hm (embedding_bound n m f hf)).mp h

theorem scope_counterexample :
    Closed 2 11 3 ∧ ¬ (11:ℕ) ≤ 7 := by norm_num [Closed]

theorem concrete_recovery :
    residual 4 2 = 888 ∧ geometric 4 3 = 888 ∧
    (4:ℕ)^5 = 1024 ∧ ((4:ℕ)^4 + 4^2)/2 = 136 := by
  norm_num [residual, geometric]

#print axioms closed_iff
#print axioms central_classification
#print axioms embedding_bound
#print axioms central_compatibility
#print axioms embedding_compatibility
#print axioms scope_counterexample
#print axioms concrete_recovery

end ROVGRID.CentralCompatibility
end
