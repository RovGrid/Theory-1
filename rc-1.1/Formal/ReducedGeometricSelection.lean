import Mathlib

namespace ROVGRID.ReducedGeometricSelection

-- These are the two surviving geometric prescriptions and the dynamic complement.
-- The second edge is not prescribed.
def L1 (N : ℚ) : ℚ := N/2
def L3 (N : ℚ) : ℚ := 2*(N+1)-N/2
def S (N : ℚ) : ℚ := (7*N^2-N)/2
def balance (N l : ℚ) : Prop :=
  L1 N*l + L1 N*L3 N + l*L3 N = S N

theorem balance_iff_polynomial (N l : ℚ) :
    balance N l ↔ 8*(N+1)*l = 11*N^2-6*N := by
  unfold balance L1 L3 S
  constructor <;> intro h <;> nlinarith only [h]

theorem reduced_edge (N l : ℚ) (hN : 0 < N) (h : balance N l) :
    8*l = 11*N-17+17/(N+1) := by
  have ht := (balance_iff_polynomial N l).mp h
  have hn : N+1 ≠ 0 := by linarith
  have hh : 8*l - (11*N-17) = 17/(N+1) := by
    apply (eq_div_iff hn).mpr
    nlinarith only [ht]
  linarith

theorem integer_divisor (N l : ℕ) (h : balance (N:ℚ) (l:ℚ)) :
    N+1 ∣ 17 := by
  have ht := (balance_iff_polynomial (N:ℚ) (l:ℚ)).mp h
  have hi : 8*((N:ℤ)+1)*(l:ℤ) = 11*(N:ℤ)^2-6*(N:ℤ) := by exact_mod_cast ht
  have he : ((N:ℤ)+1)*(8*(l:ℤ)-11*(N:ℤ)+17) = 17 := by nlinarith only [hi]
  have hd : ((N:ℤ)+1) ∣ (17:ℤ) := ⟨8*(l:ℤ)-11*(N:ℤ)+17, he.symm⟩
  exact_mod_cast hd

-- In fact the power-of-four assumption is unnecessary for the selection.
theorem selection_all_positive_naturals (N l : ℕ) (hN : 0 < N) :
    balance (N:ℚ) (l:ℚ) ↔ N=16 ∧ l=20 := by
  constructor
  · intro h
    have hd := integer_divisor N l h
    have hn : N+1=17 := (Nat.dvd_prime_two_le (by decide : Nat.Prime 17) (by omega)).mp hd
    have h16 : N=16 := by omega
    subst N
    have ht := (balance_iff_polynomial (16:ℚ) (l:ℚ)).mp h
    norm_num at ht
    exact ⟨rfl,by exact_mod_cast (show (l:ℚ)=20 by linarith)⟩
  · rintro ⟨rfl,rfl⟩
    norm_num [balance,L1,L3,S]

theorem power_selection (m l : ℕ)
    (h : balance ((4^m:ℕ):ℚ) (l:ℚ)) : m=2 ∧ l=20 := by
  have hN : 0 < 4^m := by positivity
  obtain ⟨hn,hl⟩ := (selection_all_positive_naturals (4^m) l hN).mp h
  have hm2 : m=2 := by
    have hinj : Function.Injective (fun n : ℕ => (4:ℕ)^n) :=
      (pow_right_strictMono₀ (by decide : (1:ℕ)<4)).injective
    apply hinj
    simpa using hn
  exact ⟨hm2,hl⟩

theorem exact_container : L1 16=8 ∧ L3 16=26 ∧ S 16=888 ∧
    balance 16 20 ∧ (4*16^2:ℚ)=16*(16+1)/2+S 16 := by
  norm_num [L1,L3,S,balance]

-- Countermodel: if the unknown edge may be rational, stage one is admissible.
theorem nonintegral_countermodel : balance 4 (19/5) ∧ (4:ℚ)≠16 ∧
    0 < (19/5:ℚ) := by norm_num [balance,L1,L3,S]

#print axioms balance_iff_polynomial
#print axioms reduced_edge
#print axioms integer_divisor
#print axioms selection_all_positive_naturals
#print axioms power_selection
#print axioms exact_container
#print axioms nonintegral_countermodel

end ROVGRID.ReducedGeometricSelection
