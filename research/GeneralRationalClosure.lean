import Mathlib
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
end ROVGRID.GeneralRationalClosure
