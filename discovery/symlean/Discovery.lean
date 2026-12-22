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

-- V1.3 projection and radix factorization
#cas [factor] ((b^2+b+1)-3*(3*n^2+3*n+1))
example (b n : ℝ) : b^2+b+1-3*(3*n^2+3*n+1)=(b-3*n-1)*(b+3*n+2) := by ring
#cas [factor] ((n+1)^3-n^3)
example (n : ℝ) : (n+1)^3-n^3=3*n^2+3*n+1 := by ring

-- General radix triangle and positive-root factors, separately from the matching rule.
#cas [factor] (b^2+6*b-520)
#cas [factor] (2*b^2+8-520)
#cas [factor] (n*(n+1)-272)
example (n : ℝ) : n*(n+1)-272=(n-16)*(n+17) := by ring
example (d : ℝ) : 2*(d*(2*d)+d)=2*d*(2*d+1) := by ring

-- Strict candidate: independently expand the original A=3 shell and volume.
-- These certificates verify the conditional construction, not the origin
-- of the admitted shell family or full-corpus closure.
#cas [factor] (((3*k+1)^4-(3*k-1)^4)/2+((2*k+1)^4-(2*k-1)^4)/4-2*(4*k)^3)
example (k : ℝ) :
    ((3*k+1)^4-(3*k-1)^4)/2+((2*k+1)^4-(2*k-1)^4)/4-2*(4*k)^3 =
      -4*k*(k-2)*(k+2) := by ring

example (k : ℝ) (hk : 1 ≤ k)
    (h : ((3*k+1)^4-(3*k-1)^4)/2+((2*k+1)^4-(2*k-1)^4)/4=2*(4*k)^3) :
    k=2 := by
  have hf : -4*k*(k-2)*(k+2)=0 := by
    calc
      -4*k*(k-2)*(k+2) =
          ((3*k+1)^4-(3*k-1)^4)/2+((2*k+1)^4-(2*k-1)^4)/4-2*(4*k)^3 := by ring
      _ = 0 := sub_eq_zero.mpr h
  rcases mul_eq_zero.mp hf with h0 | h0
  · rcases mul_eq_zero.mp h0 with h1 | h1 <;> linarith
  · linarith

-- Exact constructed n and box, and compatibility of the radix witnesses.
example (k : ℝ) (hk : k=2) :
    let n := 8*k
    let x := n/2
    let y := (7*n-1)/3-(n+1)
    let z := 2*(n+1)-n/2
    n=16 ∧ n*(n+1)/2=136 ∧ x=8 ∧ y=20 ∧ z=26 ∧
    x*y+x*z+y*z=888 ∧ y*y+6*y=y*z ∧ 2*n*n+8=y*z := by
  subst k
  norm_num
example (a : ℝ) : (3*a+1)^2+(3*a+1)+1=3*(3*a^2+3*a+1) := by ring
