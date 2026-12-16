import Mathlib

open MeasureTheory Set
open scoped BigOperators Interval

namespace ROVGRID.IntegralCanalization

/-- Each positive exponential decay mode integrates to its multiplicity. -/
theorem mode_integral (d k : ℝ) (hk : 0 < k) :
    (∫ t in Ioi (0 : ℝ), d * k * Real.exp (-k * t)) = d := by
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -k < 0)]
  simp only [mul_zero, Real.exp_zero]
  field_simp

/-- Finite trace in a diagonal spectral representation, with actual integrability. -/
theorem finite_trace_integral {ι : Type*} [Fintype ι]
    (d k : ι → ℝ) (hk : ∀ i, 0 < k i) :
    (∫ t in Ioi (0 : ℝ), ∑ i, d i * k i * Real.exp (-k i * t)) = ∑ i, d i := by
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    exact mode_integral (d i) (k i) (hk i)
  · intro i _
    exact (integrableOn_exp_mul_Ioi (by linarith [hk i] : -k i < 0) 0).const_mul _

def weights : Fin 5 → ℝ := ![9, 60, 216, 360, 243]
def rates : Fin 5 → ℝ := ![4, 8, 12, 16, 20]

theorem selected_trace :
    (∫ t in Ioi (0 : ℝ), ∑ i : Fin 5, weights i * rates i * Real.exp (-rates i * t)) = 888 := by
  rw [finite_trace_integral weights rates]
  · norm_num [weights, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [rates]

theorem geometric_integral (r : ℝ) :
    (∫ x in (2*r-1)..(2*r+1), 2*x^3) = 8*r*(4*r^2+1) := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  ring

theorem geometric_selected :
    (∫ x in (5 : ℝ)..7, 2*x^3) = 888 := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num

def shell2 (r : ℕ) : ℕ := 16*r*(4*r^2+1)

theorem shell_mono : Monotone shell2 := by
  intro a b hab
  unfold shell2
  gcongr

/-- Integral intersection, first in an equivalent integer form without truncated subtraction. -/
theorem intersection_nat (m r : ℕ) (hr : 0 < r) :
    shell2 r + 4^m = 7*(4^m)^2 ↔ m = 2 ∧ r = 3 := by
  constructor
  · intro h
    by_cases hm : m < 5
    · have hn : 4^m ≤ (256 : ℕ) := by
        interval_cases m <;> norm_num
      have hu : 7*(4^m)^2 ≤ 7*(256 : ℕ)^2 := by gcongr
      have hb : r ≤ 20 := by
        by_contra! hlt
        have hlow : 593040 ≤ shell2 r := calc
          593040 = shell2 21 := by decide
          _ ≤ shell2 r := shell_mono (show 21 ≤ r by omega)
        have hhigh : shell2 r ≤ 458752 := calc
          shell2 r ≤ shell2 r + 4^m := Nat.le_add_right _ _
          _ = 7*(4^m)^2 := h
          _ ≤ 7*(256 : ℕ)^2 := hu
          _ = 458752 := by decide
        exact (by decide : ¬ (593040 : ℕ) ≤ 458752) (hlow.trans hhigh)
      interval_cases m <;> interval_cases r <;> norm_num [shell2] at h <;> omega
    · have hm5 : 5 ≤ m := by omega
      obtain ⟨j, hj⟩ : ∃ j : ℕ, m = 5+j := ⟨m-5, by omega⟩
      subst m
      let z : ℕ := 4^j
      have hz : 0 < z := by dsimp [z]; positivity
      rw [pow_add] at h
      change shell2 r + 1024*z = 7*(1024*z)^2 at h
      have he : r*(4*r^2+1) + 64*z = 64*z*(7168*z) := by
        unfold shell2 at h
        nlinarith
      have hd : 64*z ∣ r*(4*r^2+1) := by
        refine ⟨7168*z-1, ?_⟩
        have hs : 7168*z-1+1 = 7168*z := by omega
        have ht : 64*z*(7168*z-1)+64*z = 64*z*(7168*z) := by
          calc
            _ = 64*z*(7168*z-1+1) := by ring
            _ = _ := by rw [hs]
        omega
      have hpow : 64*z = 4^(j+3) := by
        rw [pow_add]
        change 64 * 4^j = 4^j * 64
        ring
      have hc4 : Nat.Coprime 4 (4*r^2+1) :=
        (Nat.coprime_mul_left_add_right 4 1 (r^2)).mpr (by decide)
      have hc : Nat.Coprime (64*z) (4*r^2+1) := by
        rw [hpow]
        exact hc4.pow_left _
      have hrz : 64*z ≤ r := Nat.le_of_dvd hr (hc.dvd_mul_right.mp hd)
      have hl : (64*z)*(4*(64*z)^2+1) ≤ r*(4*r^2+1) := by gcongr
      have hz1 : 1 ≤ z := by omega
      have hz3 : z^2 ≤ z^3 := by
        calc
          z^2 = z^2*1 := by ring
          _ ≤ z^2*z := Nat.mul_le_mul_left _ hz1
          _ = z^3 := by ring
      have hzp : 0 < z^2 := by positivity
      exfalso
      nlinarith [hz3, he, hl, hzp]
  · rintro ⟨rfl, rfl⟩
    norm_num [shell2]

noncomputable def spectralMass (m : ℕ) : ℝ := (4 : ℝ)^m*(7*(4 : ℝ)^m-1)/2

theorem integral_intersection (m r : ℕ) (hr : 0 < r) :
    (∫ x in (2*(r : ℝ)-1)..(2*(r : ℝ)+1), 2*x^3) = spectralMass m ↔
      m=2 ∧ r=3 := by
  rw [geometric_integral, spectralMass]
  constructor
  · intro h
    have h' : (16 : ℝ)*(r : ℝ)*(4*(r : ℝ)^2+1)+(4 : ℝ)^m=7*((4 : ℝ)^m)^2 := by nlinarith
    have hn : shell2 r + 4^m = 7*(4^m)^2 := by
      unfold shell2
      exact_mod_cast h'
    exact (intersection_nat m r hr).mp hn
  · rintro ⟨rfl,rfl⟩
    norm_num

/-- All-depth scalar result, explicitly conditional on the spectral multiplicity sum. -/
theorem unified_integral {ι : Type*} [Fintype ι]
    (m r : ℕ) (hr : 0 < r) (d k : ι → ℝ)
    (hk : ∀ i, 0 < k i) (hmass : ∑ i, d i = spectralMass m) :
    (∫ t in Ioi (0 : ℝ), ∑ i, d i * k i * Real.exp (-k i * t)) =
    (∫ x in (2*(r : ℝ)-1)..(2*(r : ℝ)+1), 2*x^3) ↔ m=2 ∧ r=3 := by
  rw [finite_trace_integral d k hk, hmass]
  exact eq_comm.trans (integral_intersection m r hr)

#print axioms mode_integral
#print axioms finite_trace_integral
#print axioms selected_trace
#print axioms geometric_integral
#print axioms geometric_selected
#print axioms shell_mono
#print axioms intersection_nat
#print axioms integral_intersection
#print axioms unified_integral

end ROVGRID.IntegralCanalization
