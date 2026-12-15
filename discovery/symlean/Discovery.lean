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


-- ICR-SPECTRUM: exact generating-function certificates for a specified
-- Hamming mutation model, not a claim about measured biological rates.
-- The retained subspace is the reverse-complement invariant space on
-- 2m coordinates tensored with the constant mode on the extra coordinate.
-- On each local four-state space the Laplacian eigenvalues are 0,4;
-- multiplicities 1,3. On a reversed pair, the trace of the signed
-- interchange on the graded tensor space is 1+3*x^2.
-- Thus the retained multiplicity polynomial is half the sum of
-- (1+3*x)^(2m) and (1+3*x^2)^m. The matrix-level identification and
-- biological assumptions are separate from these algebraic certificates.
namespace ROVGRID.ICRSpectrum

noncomputable section

def full (x : ℝ) : ℝ := (1+3*x)^5
def retained (x : ℝ) : ℝ := ((1+3*x)^4+(1+3*x^2)^2)/2
def residual (x : ℝ) : ℝ := full x-retained x
def residualFamily (m : ℕ) (x : ℝ) : ℝ :=
  (1+3*x)*((1+3*x)^2)^m -
    (((1+3*x)^2)^m+(1+3*x^2)^m)/2

#cas [factor] (9*x+60*x^2+216*x^3+360*x^4+243*x^5)
#cas [factor] ((1+3*x)^4-(1+3*x^2)^2)

theorem retained_expansion (x : ℝ) :
    retained x = 1+6*x+30*x^2+54*x^3+45*x^4 := by
  unfold retained
  ring

theorem residual_expansion (x : ℝ) :
    residual x = 9*x+60*x^2+216*x^3+360*x^4+243*x^5 := by
  unfold residual full retained
  ring

theorem residual_split (x : ℝ) :
    residual x = 3*x*(1+3*x)^4+6*x*(1+x)*(6*x^2+3*x+1) := by
  unfold residual full retained
  ring

theorem family_at_two (x : ℝ) : residualFamily 2 x = residual x := by
  unfold residualFamily residual full retained
  ring

theorem family_recurrence (m : ℕ) (x : ℝ) :
    residualFamily (m+1) x =
      (1+3*x)^2*residualFamily m x+3*x*(1+x)*(1+3*x^2)^m := by
  simp only [residualFamily, pow_succ]
  ring

theorem dimension_recurrence (m : ℕ) :
    residualFamily (m+1) 1 = 16*residualFamily m 1+6*(4:ℝ)^m := by
  rw [family_recurrence]
  norm_num

theorem family_dimensions :
    residualFamily 1 1 = 54 ∧ residualFamily 2 1 = 888 ∧
    residualFamily 3 1 = 14304 ∧ residualFamily 4 1 = 229248 := by
  norm_num [residualFamily]

theorem seven_base_spectrum (x : ℝ) :
    residualFamily 3 x =
      12*x+117*x^2+675*x^3+2214*x^4+4374*x^5+4725*x^6+2187*x^7 := by
  unfold residualFamily
  ring

theorem nine_base_spectrum (x : ℝ) :
    residualFamily 4 x =
      15*x+192*x^2+1512*x^3+7344*x^4+23814*x^5+50976*x^6+
      69984*x^7+55728*x^8+19683*x^9 := by
  unfold residualFamily
  ring

-- Independent exact integer matrix check: P8=8P, L=15I-Adj.
-- P8^2=8P8, P8^T=P8, P8 L=L P8 (zero nonzero entries in differences).
-- Trace moments from direct sparse integer multiplication agree with
-- the following multiplicity-weighted arithmetic.
theorem residual_moments :
    (9:ℝ)*4+60*8+216*12+360*16+243*20 = 13728 ∧
    (9:ℝ)*4^2+60*8^2+216*12^2+360*16^2+243*20^2 = 224448 ∧
    (9:ℝ)*4^3+60*8^3+216*12^3+360*16^3+243*20^3 = 3823104 ∧
    (9:ℝ)*4^4+60*8^4+216*12^4+360*16^4+243*20^4 = 67200000 := by
  norm_num

theorem trace_partition :
    (15360:ℕ) = 1632+13728 ∧ 245760 = 21312+224448 ∧
    4116480 = 293376+3823104 ∧ 71393280 = 4193280+67200000 := by
  norm_num

theorem rate_statistics :
    (13728:ℚ)/888 = 572/37 ∧
    (224448:ℚ)/888-((13728:ℚ)/888)^2 = 18840/1369 := by
  norm_num

-- Integral of the heat trace for positive eigenvalues: sum m_k/lambda_k.
theorem inverse_moments :
    (9:ℚ)/4+60/8+216/12+360/16+243/20 = 312/5 ∧
    (9:ℚ)/4^2+60/8^2+216/12^2+360/16^2+243/20^2 = 4011/800 := by
  norm_num

-- Anisotropic paired rates: x,y for reversed pairs, z for extra site.
def anisotropic (x y z : ℝ) : ℝ :=
  (1+3*z)*(1+3*x)^2*(1+3*y)^2 -
    ((1+3*x)^2*(1+3*y)^2+(1+3*x^2)*(1+3*y^2))/2

theorem anisotropic_diagonal (x : ℝ) : anisotropic x x x = residual x := by
  unfold anisotropic residual full retained
  ring

theorem anisotropic_split (x y z : ℝ) :
    anisotropic x y z =
      3*z*(1+3*x)^2*(1+3*y)^2+
      3*x*(1+x)*(1+3*y)^2+3*y*(1+y)*(1+3*x^2) := by
  unfold anisotropic
  ring

#print axioms retained_expansion
#print axioms residual_expansion
#print axioms residual_split
#print axioms family_at_two
#print axioms family_recurrence
#print axioms dimension_recurrence
#print axioms family_dimensions
#print axioms seven_base_spectrum
#print axioms nine_base_spectrum
#print axioms residual_moments
#print axioms trace_partition
#print axioms rate_statistics
#print axioms inverse_moments
#print axioms anisotropic_diagonal
#print axioms anisotropic_split

end
end ROVGRID.ICRSpectrum
