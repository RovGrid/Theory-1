import Mathlib
namespace ROVGRID.GeneralRationalClosure
def s (a : ℤ) := 2*a
def B (a : ℤ) := s a+1
def C (a : ℤ) := a*B a+1
def F (a : ℤ) := B a*C a-s a

theorem f_identity (a : ℤ) : F a = a*(B a)^2+1 := by
  unfold F C B s
  ring

theorem base_solution (a : ℤ) : C a*B a-F a=s a := by
  unfold F
  ring

theorem lattice_identity (a S J : ℤ) (h : C a*J-F a*S=s a) :
    C a*(B a*J)-B a*(F a*S)=B a*s a := by
  calc
    _ = B a*(C a*J-F a*S) := by ring
    _ = _ := by rw [h]

theorem lattice_step (a t : ℤ) :
    C a*((B a)^2+t*B a)-B a*(F a+t*C a)=B a*s a := by
  unfold F
  ring

theorem gcd_reduction_identity (a : ℤ) : C a-a*(B a)=1 := by
  unfold C
  ring

#print axioms f_identity
#print axioms base_solution
#print axioms lattice_identity
#print axioms lattice_step
#print axioms gcd_reduction_identity
end ROVGRID.GeneralRationalClosure
