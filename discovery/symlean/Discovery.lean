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


-- Primitive-box reconstruction from specified finite-state observables.
-- These are compression traces, NOT ranks of compressed projectors.
-- Fixing a base is uniform over all four symbols. The reverse-complement
-- map pairs positions and uses a fixed-point-free alphabet involution.
namespace ROVGRID.PrimitiveBoxSpectrum

abbrev Base := Fin 4

def comp (b : Base) : Base := ⟨3-b.val, by
  have hb := b.isLt
  omega⟩

theorem comp_involution (b : Base) : comp (comp b) = b := by
  apply Fin.ext
  change 3-(3-b.val) = b.val
  have hb := b.isLt
  omega

theorem pair_fixed (a b : Base) :
    (comp b = a ∧ comp a = b) ↔ b = comp a := by
  constructor
  · intro h
    exact h.2.symm
  · intro h
    subst b
    exact ⟨comp_involution a, rfl⟩

-- The first coordinate of a six-word is fixed to a.
-- The five remaining coordinates satisfy the three pair conditions.
abbrev Fixed6 (a : Base) :=
  {w : Base × Base × Base × Base × Base //
    w.2.2.2.2 = comp a ∧ w.2.2.2.1 = comp w.1 ∧
      w.2.2.1 = comp w.2.1}

def fixed6Equiv (a : Base) : Fixed6 a ≃ Base × Base where
  toFun w := (w.val.1,w.val.2.1)
  invFun p := ⟨(p.1,p.2,comp p.2,comp p.1,comp a),rfl,rfl,rfl⟩
  left_inv := by
    rintro ⟨⟨b,c,d,e,f⟩,hf,he,hd⟩
    apply Subtype.ext
    change (b,c,comp c,comp b,comp a) = (b,c,d,e,f)
    change f = comp a at hf
    change e = comp b at he
    change d = comp c at hd
    rw [hf,he,hd]
  right_inv := by
    rintro ⟨b,c⟩
    rfl

theorem fixed6_count (a : Base) : Fintype.card (Fixed6 a) = 16 := by
  rw [Fintype.card_congr (fixed6Equiv a)]
  norm_num [Fintype.card_prod]

abbrev Fixed4 :=
  {w : Base × Base × Base × Base //
    w.2.2.2 = comp w.1 ∧ w.2.2.1 = comp w.2.1}

def fixed4Equiv : Fixed4 ≃ Base × Base where
  toFun w := (w.val.1,w.val.2.1)
  invFun p := ⟨(p.1,p.2,comp p.2,comp p.1),rfl,rfl⟩
  left_inv := by
    rintro ⟨⟨b,c,d,e⟩,he,hd⟩
    apply Subtype.ext
    change (b,c,comp c,comp b) = (b,c,d,e)
    change e = comp b at he
    change d = comp c at hd
    rw [he,hd]
  right_inv := by
    rintro ⟨b,c⟩
    rfl

theorem fixed4_count : Fintype.card Fixed4 = 16 := by
  rw [Fintype.card_congr fixed4Equiv]
  norm_num [Fintype.card_prod]

-- For P=(I+RC)/2, the diagonal is (1+indicator_fixed)/2.
-- Summing its diagonal on the first-base block gives this expression.
theorem six_block_trace (a : Base) :
    ((Fintype.card (Base × Base × Base × Base × Base) : ℚ) +
      (Fintype.card (Fixed6 a) : ℚ))/2 = 520 := by
  rw [fixed6_count]
  norm_num [Fintype.card_prod]

-- P_retained=P_RC4 tensor P_constant. The constant projector has
-- diagonal 1/4. Complementing the retained projector gives the residual.
theorem five_block_trace :
    (Fintype.card (Base × Base × Base × Base) : ℚ) -
      ((Fintype.card (Base × Base × Base × Base) : ℚ) +
        (Fintype.card Fixed4 : ℚ))/8 = 222 := by
  rw [fixed4_count]
  norm_num [Fintype.card_prod]

-- Three active sites have three independent nonconstant modes each.
theorem triple_active_count :
    Fintype.card (Fin 3 × Fin 3 × Fin 3) = 27 := by
  norm_num [Fintype.card_prod]

#cas [factor] (x^3-27*x^2+222*x-520)

theorem primitive_factor (x : ℝ) :
    x^3-27*x^2+222*x-520 = (x-4)*(x-10)*(x-13) := by
  ring

theorem primitive_roots (x : ℝ) :
    x^3-27*x^2+222*x-520=0 ↔ x=4 ∨ x=10 ∨ x=13 := by
  rw [primitive_factor]
  simp [mul_eq_zero, sub_eq_zero, or_assoc]

theorem primitive_invariants :
    (4:ℕ)+10+13=27 ∧ 4*10+4*13+10*13=222 ∧ 4*10*13=520 := by
  norm_num

#print axioms comp_involution
#print axioms pair_fixed
#print axioms fixed6_count
#print axioms fixed4_count
#print axioms six_block_trace
#print axioms five_block_trace
#print axioms triple_active_count
#print axioms primitive_factor
#print axioms primitive_roots
#print axioms primitive_invariants

end ROVGRID.PrimitiveBoxSpectrum


-- Uniform geometric scaling of the three previously specified observables.
-- q is alphabet cardinality, m the number of reversed pairs (m >= 2).
-- The retained cubic coefficient is binom(2m,3)*(q-1)^3/2:
-- the signed-swap trace polynomial contains only even degrees.
-- e1'/e1 = binom(2m,3)/2 = (2m)(2m-1)(2m-2)/12.
-- e2'/e2 = q by summing the q constant-site compression blocks.
-- e3'/e3 = 2q by summing q fixed-first-site blocks and replacing
-- the normalized symmetrizer P=(I+RC)/2 by I+RC.
-- The last normalization is an explicit modelling choice.
namespace ROVGRID.UniformBoxScaling

noncomputable def cubicRatio (m : ℝ) : ℝ :=
  (2*m)*(2*m-1)*(2*m-2)/12

theorem cubic_ratio_factor (m : ℝ) :
    12*(cubicRatio m-2) = (m-2)*(8*m^2+4*m+12) := by
  unfold cubicRatio
  ring

theorem surface_trace_scaling (q u v : ℝ) (hq : q ≠ 0) :
    q*(u-(u+v)/(2*q)) = q*u-(u+v)/2 := by
  field_simp [hq] <;> ring

theorem volume_trace_scaling (q u v : ℝ) :
    (2*q)*((u+v)/2) = q*(u+v) := by
  ring

-- The same homothety must act in degrees one, two and three.
theorem uniform_scale_forces (m q k : ℝ) (hm : 2 ≤ m) (hk : 0 < k)
    (h1 : k = cubicRatio m) (h2 : k^2 = q) (h3 : k^3 = 2*q) :
    m=2 ∧ q=4 ∧ k=2 := by
  have hz : k^2*(k-2)=0 := by nlinarith only [h2,h3]
  have hn : k^2 ≠ 0 := pow_ne_zero _ (ne_of_gt hk)
  have hk' : k-2=0 := (mul_eq_zero.mp hz).resolve_left hn
  have hk2 : k=2 := by linarith
  have hr : cubicRatio m=2 := by linarith
  have hp := cubic_ratio_factor m
  rw [hr] at hp
  have hp' : (m-2)*(8*m^2+4*m+12)=0 := by linarith only [hp]
  have hpos : 0 < 8*m^2+4*m+12 := by nlinarith [sq_nonneg m]
  have hm' : m-2=0 := (mul_eq_zero.mp hp').resolve_right (ne_of_gt hpos)
  exact ⟨by linarith, by rw [hk2] at h2; norm_num at h2; exact h2.symm, hk2⟩

theorem uniform_scale_iff (m q k : ℝ) (hm : 2 ≤ m) (hk : 0 < k) :
    (k=cubicRatio m ∧ k^2=q ∧ k^3=2*q) ↔ (m=2 ∧ q=4 ∧ k=2) := by
  constructor
  · rintro ⟨h1,h2,h3⟩
    exact uniform_scale_forces m q k hm hk h1 h2 h3
  · rintro ⟨rfl,rfl,rfl⟩
    norm_num [cubicRatio]

-- Control: using a normalized projector for BOTH volume observables
-- gives ratio q, not 2q. Then no nontrivial scaling is possible.
theorem normalized_volume_obstruction (q k : ℝ) (hq : 2 ≤ q) (hk : 0 < k)
    (h2 : k^2=q) (h3 : k^3=q) : False := by
  have hz : k^2*(k-1)=0 := by nlinarith only [h2,h3]
  have hn : k^2 ≠ 0 := pow_ne_zero _ (ne_of_gt hk)
  have h : k-1=0 := (mul_eq_zero.mp hz).resolve_left hn
  have h' : k=1 := by linarith
  rw [h'] at h2
  norm_num at h2
  linarith

theorem full_invariants :
    (2:ℕ)*27=54 ∧ 2^2*222=888 ∧ 2^3*520=4160 ∧
    8+20+26=54 ∧ 8*20+8*26+20*26=888 ∧ 8*20*26=4160 := by
  norm_num

theorem scaled_polynomial (k x : ℝ) :
    x^3-27*k*x^2+222*k^2*x-520*k^3=(x-4*k)*(x-10*k)*(x-13*k) := by
  ring

theorem full_roots (x : ℝ) :
    x^3-54*x^2+888*x-4160=0 ↔ x=8 ∨ x=20 ∨ x=26 := by
  have h : x^3-54*x^2+888*x-4160=(x-8)*(x-20)*(x-26) := by ring
  rw [h]
  simp [mul_eq_zero, sub_eq_zero, or_assoc]

#print axioms cubic_ratio_factor
#print axioms surface_trace_scaling
#print axioms volume_trace_scaling
#print axioms uniform_scale_forces
#print axioms uniform_scale_iff
#print axioms normalized_volume_obstruction
#print axioms full_invariants
#print axioms scaled_polynomial
#print axioms full_roots

end ROVGRID.UniformBoxScaling


-- Eliminate the preselected volume normalization. Retain the previously
-- specified reverse-pair model and require actual geometric realizability.
-- q >= 2 is the alphabet cardinality; m is the number of reversed pairs.
-- The normalized primitive observables are not inferred from 0 != 1.
namespace ROVGRID.GeometricAdmissibility

open ROVGRID.UniformBoxScaling

noncomputable def primitiveSurface (q : ℝ) (m : ℕ) : ℝ :=
  q^(2*m) - (q^(2*m)+q^m)/(2*q)

noncomputable def primitiveVolume (q : ℝ) (m : ℕ) : ℝ :=
  (q^(2*m+1)+q^m)/2

theorem box_inequality (a b c : ℝ) :
    3*(a*b+a*c+b*c) ≤ (a+b+c)^2 := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a)]

theorem powers_at_least_one (q : ℝ) (hq : 1 ≤ q) (n : ℕ) :
    1 ≤ q^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    calc
      (1:ℝ) = 1*1 := by ring
      _ ≤ q^n*q := mul_le_mul ih hq (by norm_num) (by linarith)

theorem power_bound (q : ℝ) (m : ℕ) (hq : 2 ≤ q) (hm : 3 ≤ m) :
    q^6 ≤ q^(2*m) := by
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 ≤ q := by linarith
  rw [show 2*m = 6+2*(m-3) by omega, pow_add]
  calc
    q^6 = q^6*1 := by ring
    _ ≤ q^6*q^(2*(m-3)) :=
      mul_le_mul_of_nonneg_left (powers_at_least_one q hq1 _) (by positivity)

theorem paired_power_bound (q : ℝ) (m : ℕ) (hq : 2 ≤ q) :
    q^m ≤ q^(2*m) := by
  have hq0 : 0 ≤ q := by linarith
  have hq1 : 1 ≤ q := by linarith
  rw [show 2*m = m+m by omega, pow_add]
  calc
    q^m = q^m*1 := by ring
    _ ≤ q^m*q^m :=
      mul_le_mul_of_nonneg_left (powers_at_least_one q hq1 _) (by positivity)

theorem surface_lower_bound (q : ℝ) (m : ℕ) (hq : 2 ≤ q) :
    q^(2*m)/2 ≤ primitiveSurface q m := by
  have hq0 : 0 < q := by linarith
  have hu : 0 ≤ q^(2*m) := by positivity
  have hp := paired_power_bound q m hq
  have hmul : 0 ≤ (q-2)*q^(2*m) := mul_nonneg (by linarith) hu
  have hdiv : (q^(2*m)+q^m)/(2*q) ≤ q^(2*m)/2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*q)).2
    nlinarith only [hp,hmul]
  unfold primitiveSurface
  linarith

-- All m >= 3 are impossible for any real q >= 2, not merely for
-- a finite enumeration or for q=4.
theorem exclude_large_pair_counts (q : ℝ) (m : ℕ)
    (hq : 2 ≤ q) (hm : 3 ≤ m) :
    ((q-1)^3)^2 < 3*primitiveSurface q m := by
  have hq0 : 0 < q := by linarith
  have hqsub : 0 ≤ q-1 := by linarith
  have hp : (q-1)^6 ≤ q^6 := by
    gcongr <;> linarith
  have hp' : ((q-1)^3)^2 = (q-1)^6 := by ring
  have hpos : 0 < q^6 := by positivity
  have hb := power_bound q m hq hm
  have hl := surface_lower_bound q m hq
  rw [hp']
  linarith

-- No volume scaling assumption is used to select m, q, k.
theorem geometric_parameter_selection (m : ℕ) (q k a b c : ℝ)
    (hq : 2 ≤ q) (hk : 0 < k)
    (hs : a+b+c = (q-1)^3)
    (hp : a*b+a*c+b*c = primitiveSurface q m)
    (h1 : k = cubicRatio (m:ℝ)) (h2 : k^2 = q) :
    m=2 ∧ q=4 ∧ k=2 := by
  have hm : 2 ≤ m := by
    by_contra h
    have hm01 : m=0 ∨ m=1 := by omega
    rcases hm01 with h0|h0 <;> subst m <;> norm_num [cubicRatio] at h1 <;> linarith
  have hg := box_inequality a b c
  rw [hs,hp] at hg
  have hm2 : m=2 := by
    by_contra hn
    have hm3 : 3 ≤ m := by omega
    exact (not_lt_of_ge hg) (exclude_large_pair_counts q m hq hm3)
  subst m
  norm_num [cubicRatio] at h1
  exact ⟨rfl, by rw [h1] at h2; norm_num at h2; exact h2.symm, h1⟩

-- Only after geometric selection, require volume homogeneity and solve
-- for the previously free relative normalization alpha.
theorem free_normalization_selection (m : ℕ) (q k alpha a b c : ℝ)
    (hq : 2 ≤ q) (hk : 0 < k)
    (hs : a+b+c = (q-1)^3)
    (hp : a*b+a*c+b*c = primitiveSurface q m)
    (h1 : k = cubicRatio (m:ℝ)) (h2 : k^2 = q)
    (h3 : k^3 = alpha*q) :
    m=2 ∧ q=4 ∧ k=2 ∧ alpha=2 := by
  obtain ⟨hm,hq',hk'⟩ := geometric_parameter_selection m q k a b c hq hk hs hp h1 h2
  rw [hq',hk'] at h3
  norm_num at h3
  exact ⟨hm,hq',hk',by linarith⟩

-- Existence witness, including the previously normalized primitive volume.
theorem admissible_witness :
    (4+10+13:ℝ) = (4-1)^3 ∧
    (4*10+4*13+10*13:ℝ) = primitiveSurface 4 2 ∧
    (4*10*13:ℝ) = primitiveVolume 4 2 ∧
    (2:ℝ) = cubicRatio 2 ∧ (2:ℝ)^2=4 ∧ (2:ℝ)^3=2*4 := by
  norm_num [primitiveSurface,primitiveVolume,cubicRatio]

-- A scalar solution admitted by the old equations but ruled out by geometry.
theorem scalar_counterexample :
    (10:ℝ)=cubicRatio 3 ∧ (10:ℝ)^2=100 ∧ (10:ℝ)^3=10*100 ∧
    ((100-1:ℝ)^3)^2 < 3*primitiveSurface 100 3 := by
  norm_num [cubicRatio,primitiveSurface]

#print axioms box_inequality
#print axioms powers_at_least_one
#print axioms power_bound
#print axioms paired_power_bound
#print axioms surface_lower_bound
#print axioms exclude_large_pair_counts
#print axioms geometric_parameter_selection
#print axioms free_normalization_selection
#print axioms admissible_witness
#print axioms scalar_counterexample

end ROVGRID.GeometricAdmissibility
