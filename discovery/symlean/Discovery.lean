import CAS

#cas [factor] (108*x^3 - 224*x^2 + 16*x)
#cas [derive x] (4*x^3 + 4*x)

example (x : ℝ) : 108*x^3 - 224*x^2 + 16*x = 4*x*(x-2)*(27*x-2) := by ring

-- Sum and product of the two normalized projector traces.
#cas [factor] (25600*x^2 - 11680*x + 1332)
example (x : ℝ) : 25600*x^2 - 11680*x + 1332 = (160*x-36)*(160*x-37) := by ring

-- Centered minimal polynomial: two normalized traces are one unit apart.
#cas [factor] ((320*x-73)^2-1)
example (x : ℝ) :
    (320*x-73)^2-1 = 4*(25600*x^2-11680*x+1332) := by ring

-- Rational unit-circle parametrization in the meridional plane.
example (t : ℝ) :
    (1-t^2)^2+4*t^2 = (1+t^2)^2 := by ring

-- Hopf sphere identity before dividing by the squared norm.
example (a b c d : ℝ) :
    (2*(a*c+b*d))^2+(2*(a*d-b*c))^2+
    (a^2+b^2-c^2-d^2)^2 = (a^2+b^2+c^2+d^2)^2 := by ring


-- A hyperbolic binary pair contributes three zero products and one unit.
-- E and O denote the numbers of even and odd product parities.
#cas [factor] ((3*e+o)+(e+3*o))
#cas [factor] ((3*e+o)-(e+3*o))
example (e o : ℝ) : (3*e+o)+(e+3*o)=4*(e+o) := by ring
example (e o : ℝ) : (3*e+o)-(e+3*o)=2*(e-o) := by ring
-- Consequently E_m+O_m=4^m and E_m-O_m=2^m,
-- with initial (E_0,O_0)=(1,0). The following are the recurrence certificates.
example (u v : ℝ) : 3*((u+v)/2)+(u-v)/2 = (4*u+2*v)/2 := by ring
example (u v : ℝ) : (u+v)/2+3*((u-v)/2) = (4*u-2*v)/2 := by ring
example : ((4:ℝ)^4+2^4)/2=136 := by norm_num
example : ((4:ℝ)^4-2^4)/2=120 := by norm_num
-- Closure factor, independent of its geometric interpretation.
#cas [factor] (-4*k^3+16*k)
example (k : ℝ) : -4*k^3+16*k = -4*k*(k-2)*(k+2) := by ring


-- Alternative selection principles in the existing scale family.
-- No target 136, 888 or 1024 is imposed in these equations.
#cas [factor] (128*k^3-256*k^2)
#cas [factor] ((16*k^3+4*k)-(32*k^2+4*k))
#cas [factor] (4*(3*k)^3+4*(3*k)+16*k^3+4*k-128*k^3)
example (k : ℝ) : 128*k^3-256*k^2=128*k^2*(k-2) := by ring
example (k : ℝ) : (16*k^3+4*k)-(32*k^2+4*k)=16*k^2*(k-2) := by ring
example (k : ℝ) : 4*(3*k)^3+4*(3*k)+16*k^3+4*k-128*k^3 =
    -4*k*(k-2)*(k+2) := by ring
-- All three constraints are equivalent on positive scales. This does
-- not prove any of them from binary distinction.
example (k : ℝ) (hk : 0 < k) :
    128*k^3=256*k^2 ↔ k=2 := by
  constructor
  · intro h
    have hz : 128*k^2*(k-2)=0 := by linarith [show 128*k^3-256*k^2=128*k^2*(k-2) by ring]
    rcases mul_eq_zero.mp hz with h0|h0
    · have hh : 0 < 128*k^2 := by positivity
      linarith
    · linarith
  · rintro rfl
    norm_num


-- One closure chain: derive the pair factor and its cofactor from the
-- original cardinality polynomial. No independent equality is assumed.
#cas [factor] (2*x^5 - x^4 - x^2)

namespace ROVGRID.SingleClosureChain

theorem pair_factor (d : ℝ) :
    d^5 - d^2*(d^2+1)/2 =
      (d*(d-1)/2) * (d*(2*d^2+d+1)) := by
  ring

theorem cofactor_expansion (d : ℝ) :
    d*(2*d^2+d+1) = 2*d^3+d^2+d := by
  ring

theorem derived_counts :
    let d : ℝ := 1+3
    let s := d*(d-1)/2
    let f := d*(2*d^2+d+1)
    s = 6 ∧ f = 148 ∧
    d^5 - d^2*(d^2+1)/2 = s*f ∧
    s*d = 24 ∧ 2*d^2+d+1 = 37 ∧ s*f = 888 := by
  norm_num

-- The following identifies the existing rational parameters at d=4.
-- B=s+1 is a definition. The Source residual condition on arbitrary
-- S,J is NOT deduced from this cardinality identity.
theorem rational_parameters :
    let d : ℝ := 1+3
    let a := d-1
    let s := d*(d-1)/2
    let f := d*(2*d^2+d+1)
    let b := s+1
    let c := a*b+1
    s = 2*a ∧ b = 7 ∧ c = 22 ∧
    f = a*b^2+1 ∧ b*c-f = s := by
  norm_num

#print axioms pair_factor
#print axioms cofactor_expansion
#print axioms derived_counts
#print axioms rational_parameters

end ROVGRID.SingleClosureChain
