import Mathlib

/- Source: rovgrid_inputs/DimensionalShellsCandidate.lean -/
section
/- ROVGRID: candidate module, not kernel-checked in the current session.
   No sorry, no new axioms. Do not merge until all existing gates pass. -/
namespace ROVGRID.DimensionalShellsCandidate

def H (a : ℤ) : ℤ := (a+1)^3-a^3

theorem shell_identity (a : ℤ) : H a = 3*a^2+3*a+1 := by
  unfold H
  ring

theorem eisenstein_bridge (a : ℤ) : H a = (a+1)^2+(a+1)*a+a^2 := by
  unfold H
  ring

theorem balance_selects_three (a : ℤ) (ha : 0 < a) :
    3*a*(a-1)=6*a ↔ a=3 := by
  constructor
  · intro h
    have hz : a*(a-3)=0 := by nlinarith
    rcases mul_eq_zero.mp hz with h0 | h3
    · omega
    · omega
  · rintro rfl
    norm_num

theorem star_completion (a : ℤ) :
    2*H a-1 = 1+6*a*(a+1) := by
  unfold H
  ring

theorem triangle_intermediate (a : ℤ) :
    (3*a+1)*(3*a+2) = 2*H a+3*a*(a+1) := by
  unfold H
  ring

theorem l_area_identity (u : ℤ) :
    (3*u+1)^2-u^2=(2*u+1)*(4*u+1) := by ring

theorem triangular_area_identity (u : ℤ) :
    2*((3*u+1)^2-u^2)=(4*u+1)*(4*u+2) := by ring

theorem edge_formula_identity (u : ℤ) :
    (16*u^2+6*u)-(16*u^2+2*u)=4*u ∧
    (16*u^2+4*u)-(16*u^2+2*u)=2*u := by
  constructor <;> ring

theorem power_mono_aux (k : ℕ) : 3^k ≤ 4^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    simp only [pow_succ]
    omega

theorem order_selection (n : ℕ) (hn : 2 ≤ n) :
    4^n+2*2^n+1=3*3^n ↔ n=3 := by
  constructor
  · intro h
    by_cases h4 : 4 ≤ n
    · let k := n-4
      have he : n = 4+k := by dsimp [k]; omega
      have hm := power_mono_aux k
      have hp : 0 < 3^k := by positivity
      have hb : 3*3^n < 4^n := by
        calc
          3*3^n = 243*3^k := by rw [he, pow_add]; ring
          _ < 256*4^k := by omega
          _ = 4^n := by rw [he, pow_add]; norm_num
      omega
    · have hs : n=2 ∨ n=3 := by omega
      rcases hs with h2 | h3
      · subst n
        norm_num at h
      · exact h3
  · rintro rfl
    norm_num

theorem selected_values : H 3=37 ∧ 2*H 3-1=73 ∧
    (55:ℤ)^2-18^2=37*73 ∧ (37:ℤ)*73=2701 := by
  norm_num [H]

theorem cube_skeleton_products :
    (8:ℕ)+12=20 ∧ 8+12+6=26 ∧ 8+12+6+1=27 ∧
    20*26=520 ∧ 8*20=160 ∧ 8*26=208 ∧
    520+160+208=888 ∧ 4*(8+20+26)=216 := by decide

-- Algebraic balance behind the binary entropy maximum, not a formalization of log entropy.
theorem uniform_address_half (a : ℚ) (ha : 0 < a) :
    2 / (a+1) = 1/2 ↔ a=3 := by
  have hden : a+1 ≠ 0 := by linarith
  constructor
  · intro h
    have hh := (div_eq_iff hden).mp h
    linarith
  · rintro rfl
    norm_num

theorem uniform_source_half (a : ℚ) (ha : 0 < a) :
    6 / ((a+1)*(a+2)) = 1/2 ↔ a=2 := by
  have hden : (a+1)*(a+2) ≠ 0 := by positivity
  constructor
  · intro h
    have hh := (div_eq_iff hden).mp h
    have hz : (a-2)*(a+5)=0 := by nlinarith
    rcases mul_eq_zero.mp hz with h2 | h5
    · linarith
    · linarith
  · rintro rfl
    norm_num

#print axioms uniform_address_half
#print axioms uniform_source_half
#print axioms balance_selects_three
#print axioms order_selection
#print axioms selected_values
#print axioms cube_skeleton_products
end ROVGRID.DimensionalShellsCandidate
end
