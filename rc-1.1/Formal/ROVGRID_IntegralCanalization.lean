import Mathlib

/- ROVGRID_IntegralCanalization | Theory-1 | 8c216eebbd6e45c819a6aa50a083764cad8fd5c2 | ROVGRID_IntegralCanalization.lean | historical check 50680275161 -/
section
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
      interval_cases m <;> interval_cases r <;> norm_num [shell2] at h
      exact ⟨rfl, rfl⟩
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

namespace ROVGRID.PellCyclotomic

noncomputable def source (A : ℝ) : ℝ := 1+(A-1)^3-A^2
noncomputable def cubic (A : ℝ) : ℝ := (A-1)^3
noncomputable def coupling (A : ℝ) : ℝ := A*(A-1)
noncomputable def bridge (A : ℝ) : ℝ :=
  cubic A*(cubic A+1)-2*(coupling A)^2
noncomputable def pellResidual (A : ℝ) : ℝ :=
  (2*cubic A+1)^2-8*(coupling A)^2-1

theorem source_factor (A : ℝ) :
    source A = A*(A-1)*(A-3) := by
  unfold source
  ring

theorem bridge_source (A : ℝ) :
    bridge A = (A-1)*(A^2-A+1)*source A := by
  unfold bridge cubic coupling source
  ring

theorem pell_factor (A : ℝ) :
    pellResidual A = 4*bridge A := by
  unfold pellResidual bridge
  ring

theorem source_roots (A : ℝ) :
    source A = 0 ↔ A=0 ∨ A=1 ∨ A=3 := by
  rw [source_factor]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h01 | h3
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · intro h
    rcases h with h0 | h13
    · rw [h0]
      norm_num
    · rcases h13 with h1 | h3
      · rw [h1]
        norm_num
      · rw [h3]
        norm_num

theorem pell_iff_source (A : ℝ) :
    pellResidual A = 0 ↔ source A = 0 := by
  rw [pell_factor, bridge_source]
  constructor
  · intro h
    have hb : (A-1)*(A^2-A+1)*source A = 0 := by linarith
    rcases mul_eq_zero.mp hb with hf | hs
    · rcases mul_eq_zero.mp hf with h1 | hq
      · have ha : A=1 := by linarith
        rw [ha]
        norm_num [source]
      · have hp : 0 < A^2-A+1 := by nlinarith [sq_nonneg (2*A-1)]
        exact (ne_of_gt hp hq).elim
    · exact hs
  · intro h
    rw [h]
    ring

theorem pell_all_roots (A : ℝ) :
    pellResidual A = 0 ↔ A=0 ∨ A=1 ∨ A=3 :=
  (pell_iff_source A).trans (source_roots A)

theorem pell_unique (A : ℝ) (hA : 1 < A) :
    (2*cubic A+1)^2-8*(coupling A)^2 = 1 ↔ A=3 := by
  have h : ((2*cubic A+1)^2-8*(coupling A)^2 = 1) ↔
      pellResidual A=0 := by
    unfold pellResidual
    constructor
    · intro he
      linarith
    · intro he
      linarith
  rw [h, pell_all_roots]
  constructor
  · intro hr
    rcases hr with h0 | h13
    · linarith
    · rcases h13 with h1 | h3
      · linarith
      · exact h3
  · intro h3
    exact Or.inr (Or.inr h3)

theorem pell_norm_multiplication (x y u v : ℤ) :
    (x*u+8*y*v)^2-8*(x*v+y*u)^2 =
      (x^2-8*y^2)*(u^2-8*v^2) := by ring

theorem pell_selected :
    cubic 3=8 ∧ coupling 3=6 ∧
    (2*cubic 3+1)^2-8*(coupling 3)^2=1 ∧
    (coupling 3)^2+1=37 ∧
    2*(coupling 3)^2+1=73 ∧
    2*(cubic 3)^2+cubic 3+1=137 ∧
    (37 : ℤ)*24+136=1024 := by
  norm_num [cubic, coupling]

theorem second_pell_step :
    (3 : ℤ)^2-8*1^2=1 ∧
    (3 : ℤ)*3+8*1*1=17 ∧
    (3 : ℤ)*1+1*3=6 ∧
    (17 : ℤ)^2-8*6^2=1 := by norm_num

#print axioms source_factor
#print axioms bridge_source
#print axioms pell_factor
#print axioms source_roots
#print axioms pell_iff_source
#print axioms pell_all_roots
#print axioms pell_unique
#print axioms pell_norm_multiplication
#print axioms pell_selected
#print axioms second_pell_step

end ROVGRID.PellCyclotomic

namespace ROVGRID.PyramidalClosure

def mass (a : ℕ) : ℕ := 16*a^3*(2*a+1)

theorem index_product (k : ℤ) :
    2*k^3*(k+1)*2 = (2*k)^2*(k*(k+1)) := by ring

theorem pyramid_factor (a : ℤ) :
    2*(2*a+1)*(2*a)^3 = a*(2*a+1)*(4*a)^2 := by ring

theorem frame_and_index :
    mass 3 = 3024 ∧
    (4 : ℕ)*(8+20+26) = 6^3 ∧
    (14 : ℕ)*216 = 3024 ∧
    (21 : ℕ)*12^2 = 3024 ∧
    (10 : ℕ)+5+6=21 := by decide

theorem square_bridge :
    (55 : ℤ)^2-1=3024 ∧
    (55 : ℤ)^2-18^2=37*73 ∧
    (55 : ℤ)^2-19^2=3*888 ∧
    (19 : ℤ)^2-18^2=37 ∧
    (18 : ℤ)^2-1=17*19 := by norm_num

theorem ancient_design_model :
    (440 : ℤ)=8*55 ∧
    (280 : ℤ)=144+136 ∧
    (880 : ℤ)=16*55 ∧
    (1760 : ℤ)=32*55 ∧
    (888 : ℤ)=880+8 ∧
    (1024 : ℤ)=880+144 ∧
    (136 : ℤ)=144-8 ∧
    (1776 : ℤ)=1760+16 := by norm_num

theorem ballard_triangle :
    (288 : ℕ)^2+840^2=888^2 ∧
    (12 : ℕ)^2+35^2=37^2 ∧
    (24 : ℕ)*12=288 ∧
    (24 : ℕ)*35=840 ∧
    (24 : ℕ)*37=888 := by decide

theorem pell_prime_values :
    (17 : ℕ)^2-8*6^2=1 ∧
    (6 : ℕ)^2+1=37 ∧
    2*(6 : ℕ)^2+1=73 ∧
    2*(8 : ℕ)^2+8+1=137 ∧
    Nat.Prime 37 ∧ Nat.Prime 73 ∧ Nat.Prime 137 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- Zero-based prime counts below the three given primes. -/
theorem prime_indices :
    ((Finset.range 37).filter Nat.Prime).card=11 ∧
    ((Finset.range 73).filter Nat.Prime).card=20 ∧
    ((Finset.range 137).filter Nat.Prime).card=32 := by decide

theorem fibonacci_lucas :
    Nat.fib 12=144 ∧ Nat.fib 8=21 ∧ Nat.fib 10=55 ∧
    Nat.fib 9+Nat.fib 11=123 ∧
    Nat.fib 12*Nat.fib 8=3024 ∧
    (2 : ℕ)*(123-55)=136 := by decide

/-- Polynomial certificate for the induction, avoiding division. -/
theorem growth_certificate (t : ℕ) :
    mass (t+5)+(256*t^4+4096*t^3+24336*t^2+63440*t+60944)
      = 9*mass (t+4) := by
  unfold mass
  ring

theorem tail_bound (t : ℕ) :
    mass (t+4) < 3^(2*(t+4)+1) := by
  induction t with
  | zero => decide
  | succ t ih =>
    have hc := growth_certificate t
    have hg : mass (t+5) ≤ 9*mass (t+4) := by omega
    have hp : 3^(2*(t+5)+1) = 9*3^(2*(t+4)+1) := by
      rw [show 2*(t+5)+1 = (2*(t+4)+1)+2 by omega, pow_add]
      ring
    change mass (t+5) < 3^(2*(t+5)+1)
    rw [hp]
    exact lt_of_le_of_lt hg (by omega)

/-- Exact powered interval equivalent to 3 < the positive root < 7/2. -/
theorem unique_root_interval (a : ℕ) (ha : 0<a) :
    ((3 : ℕ)^(2*a+1) < mass a ∧ 2^(2*a+1)*mass a < 7^(2*a+1)) ↔ a=3 := by
  constructor
  · intro h
    by_cases hh : a<4
    · interval_cases a <;> norm_num [mass] at h
      rfl
    · obtain ⟨t, ht⟩ : ∃ t : ℕ, a=t+4 := ⟨a-4, by omega⟩
      rw [ht] at h
      exact (not_lt_of_ge (Nat.le_of_lt (tail_bound t)) h.1).elim
  · intro h
    subst a
    decide

/-- Tight certified decimal bracket for the seventh root of 3024. -/
theorem seventh_root_bracket :
    (3142143 : ℕ)^7 < 3024*1000000^7 ∧
    3024*1000000^7 < (3142144 : ℕ)^7 := by decide

theorem all_in_one :
    mass 3=3024 ∧
    (55 : ℤ)^2-1=3024 ∧
    (55 : ℤ)^2-18^2=2701 ∧
    (55 : ℤ)^2-19^2=2664 ∧
    (2701 : ℤ)=37+3*888 ∧
    (137 : ℤ)-1=136 ∧
    (888 : ℤ)+136=1024 := by norm_num [mass]

#print axioms index_product
#print axioms pyramid_factor
#print axioms frame_and_index
#print axioms square_bridge
#print axioms ancient_design_model
#print axioms ballard_triangle
#print axioms pell_prime_values
#print axioms prime_indices
#print axioms fibonacci_lucas
#print axioms growth_certificate
#print axioms tail_bound
#print axioms unique_root_interval
#print axioms seventh_root_bracket
#print axioms all_in_one

end ROVGRID.PyramidalClosure
end
