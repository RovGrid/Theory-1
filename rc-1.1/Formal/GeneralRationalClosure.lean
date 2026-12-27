import Mathlib

/- GeneralRationalClosure | Theory-1 | 5216e593c2e8ffcfc50a9fb1745d034479f50908 | research/GeneralRationalClosure.lean | historical check 49751235531 -/
section
namespace ROVGRID.GeneralRationalClosure
def s (a : ℤ) := 2*a
def b (a : ℤ) := s a+1
def c (a : ℤ) := a*b a+1
def f (a : ℤ) := b a*c a-s a
theorem f_expansion (a : ℤ) : f a = a*(b a)^2+1 := by
  unfold f c b s
  ring
theorem determinant (a S J : ℤ) (h : c a*J-f a*S=s a) :
    c a*(b a*J)-b a*(f a*S)=b a*s a := by
  linear_combination b a * h
theorem lattice_identity (a t : ℤ) :
    c a*((b a)^2+t*b a)-b a*(f a+t*c a)=b a*s a := by
  unfold f
  ring
theorem parameter_solution (a n g : ℤ) (hg : g ≠ 0)
    (hc : g ∣ c a) (hf : g ∣ f a) :
    c a*(b a+(f a/g)*n)-f a*(1+(c a/g)*n)=s a := by
  have h1 := Int.ediv_mul_cancel hc
  have h2 := Int.ediv_mul_cancel hf
  have h3 : c a*b a-f a=s a := by unfold f; ring
  apply mul_right_cancel₀ hg
  linear_combination g*h3 + c a*n*h2 - f a*n*h1
theorem full_cutoff_bounds :
    (14888:ℝ)/4739 < Real.pi ∧ Real.pi < (14910:ℝ)/4746 := by
  constructor
  · have h := Real.pi_gt_d20
    linarith
  · have h := Real.pi_lt_d20
    linarith
#print axioms f_expansion
#print axioms determinant
#print axioms lattice_identity
#print axioms parameter_solution
#print axioms full_cutoff_bounds

-- Correct ratio: C/B - s/D, where D = B*J.
theorem ratio_identity (D N : ℝ) (B C S : ℝ)
    (hb : B ≠ 0) (hd : D ≠ 0) (h : C*D-B*N=B*S) :
    N/D=C/B-S/D := by
  apply (div_eq_iff hd).2
  field_simp [hb, hd]
  nlinarith [h]
theorem gcd_determinant (B C D N S : ℤ)
    (h : C*D-B*N=B*S) (g : ℤ) (hd : g ∣ D) (hn : g ∣ N) :
    g ∣ B*S := by
  rw [← h]
  exact dvd_sub (dvd_mul_of_dvd_right hd C) (dvd_mul_of_dvd_right hn B)
theorem base_solution (a : ℤ) : c a*b a-f a=s a := by
  unfold f
  ring
theorem coprime_bridge (a : ℤ) : c a-a*b a=1 := by
  unfold c
  ring
#print axioms ratio_identity
#print axioms gcd_determinant
#print axioms base_solution
#print axioms coprime_bridge
end ROVGRID.GeneralRationalClosure
end
