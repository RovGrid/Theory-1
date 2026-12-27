import Mathlib

/- ROVGRID_DynamicClosure | Theory-1 | 8c216eebbd6e45c819a6aa50a083764cad8fd5c2 | ROVGRID_DynamicClosure.lean | historical check 50680275161 -/
section
namespace ROVGRID.DynamicClosure

theorem product_projection {R : Type*} [Ring R] (e j : R)
    (he : e*e=e) (hj : j*j=j) (hc : j*e=e*j) : (e*j)*(e*j)=e*j := by
  calc
    (e*j)*(e*j) = e*(j*e)*j := by noncomm_ring
    _ = e*(e*j)*j := by rw [hc]
    _ = (e*e)*(j*j) := by noncomm_ring
    _ = e*j := by rw [he, hj]

theorem product_commutes {R : Type*} [Ring R] (a e j : R)
    (he : a*e=e*a) (hj : a*j=j*a) : a*(e*j)=(e*j)*a := by
  calc
    a*(e*j) = (a*e)*j := by noncomm_ring
    _ = (e*a)*j := by rw [he]
    _ = e*(a*j) := by noncomm_ring
    _ = e*(j*a) := by rw [hj]
    _ = (e*j)*a := by noncomm_ring

def q (n : ℚ) := n*(n+1)/2
def m (n : ℚ) := 4*n^2-q n
def x (n : ℚ) := n+1
def z (n : ℚ) := (7*n-1)/3

theorem ratio_cross (n : ℚ) :
    (m n-3*q n)*(5*n+1) = 2*(n-1)*(m n+3*q n) := by
  unfold m q
  ring

theorem recursion_cross (n : ℚ) :
    (8*n-2)*(5*(2*(n-1))+14*(5*n+1)) =
    (20*n+1)*(6*(2*(n-1))+4*(5*n+1)) := by ring

theorem contraction_numerator (u : ℚ) :
    2*(5*u+14)-5*(6*u+4)=4*(2-5*u) := by ring

theorem contraction_denominator (u : ℚ) :
    (6*u+4)+2*(5*u+14)=16*(u+2) := by ring

def geom (n : ℚ) := (n/2)*(z n-x n) + (n/2)*(2*x n-n/2) +
    (z n-x n)*(2*x n-n/2) - m n

theorem geometric_factor (n : ℚ) :
    geom n = -(n-16)*(n-2)/12 := by
  unfold geom z x m q
  ring

theorem unique_geometry (n : ℚ) (hn : 4 ≤ n) : geom n=0 ↔ n=16 := by
  rw [geometric_factor]
  constructor
  · intro h
    have hprod : (n-16)*(n-2)=0 := by nlinarith
    rcases mul_eq_zero.mp hprod with h1 | h2 <;> linarith
  · intro h
    rw [h]
    norm_num

theorem spectral_polynomial (t : ℚ) :
    ((1+3*t)^4+(1+3*t^2)^2)/2 = 1+6*t+30*t^2+54*t^3+45*t^4 := by ring

theorem selected_values : q 16=136 ∧ m 16=888 ∧ x 16=17 ∧ z 16=37 ∧
    geom 16=0 := by norm_num [q,m,x,z,geom]

#print axioms product_projection
#print axioms product_commutes
#print axioms ratio_cross
#print axioms recursion_cross
#print axioms contraction_numerator
#print axioms contraction_denominator
#print axioms geometric_factor
#print axioms unique_geometry
#print axioms spectral_polynomial
#print axioms selected_values

end ROVGRID.DynamicClosure
end
