import Mathlib

/- ROVGRID_Alpha | Theory-1 | 028ec73c34ca2eca0ab9da0ad9d74df6a12353b8 | ROVGRID_Alpha.lean | historical check 49104890823 -/
section
namespace ROVGRID.Alpha
set_option warningAsError true

def E (d : ℕ) : ℕ := d * 2^(d-1)
def G (d : ℕ) : ℕ := 2*(2^d)^2+d^2

-- A dimension closure criterion, not an empirical spacetime derivation.
theorem dimension_four : 2*G 4 = E 4*(E 4+1) := by decide

theorem dimension_small (d : ℕ) (h : d < 5) :
    (2*G d = E d*(E d+1)) ↔ d = 4 := by
  interval_cases d <;> decide

theorem dimension_large (d : ℕ) (hd : 5 ≤ d) :
    2*G d < E d*(E d+1) := by
  have hpos : 0 < d := by omega
  have hpow : 2^d = 2^(d-1)*2 := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d)]
    rw [pow_succ]
  have hx : 16 ≤ (2 : ℕ)^(d-1) := by
    calc
      16 = (2 : ℕ)^4 := by decide
      _ ≤ 2^(d-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hdq : (5 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hxq : (16 : ℚ) ≤ ((2 : ℕ)^(d-1) : ℕ) := by exact_mod_cast hx
  let x : ℚ := ((2 : ℕ)^(d-1) : ℕ)
  have hx' : 16 ≤ x := hxq
  have h1 : 25 ≤ (d : ℚ)^2 := by nlinarith
  have h2 : 256 ≤ x^2 := by nlinarith
  have h3 : 0 ≤ ((d : ℚ)^2-25)*(x^2-2) :=
    mul_nonneg (by linarith) (by linarith)
  have h4 : 0 ≤ (d : ℚ)*x := mul_nonneg (by linarith) (by linarith)
  have hi : 2*(2*(2*x)^2+(d : ℚ)^2) < ((d : ℚ)*x)*((d : ℚ)*x+1) := by
    nlinarith
  unfold G E
  rw [hpow, mul_comm (2^(d-1)) 2]
  dsimp only [x] at hi
  exact_mod_cast hi

theorem dimension_unique (d : ℕ) :
    (2*G d = E d*(E d+1)) ↔ d = 4 := by
  by_cases h : d < 5
  · exact dimension_small d h
  · have hh := dimension_large d (by omega)
    constructor
    · intro he
      omega
    · intro he
      omega

-- Exact arithmetic of the proposed response.
def base : ℚ := 137 + 36/1000
def response : ℚ := base - 1/(24*37^3)
def excitedResponse : ℚ := base - 1/(888*(37^2-1))
def codata : ℚ := 137035999177/1000000000
def sigma : ℚ := 21/1000000000

theorem response_fraction : response = 20823853399/151959000 := by
  norm_num [response, base]

theorem geometric_counts :
    (8:ℕ)*20+8*26+20*26 = 888 ∧
    (16:ℕ)*17/2 = 136 ∧ (32:ℕ)^2 = 1024 ∧
    (1024:ℕ)-24 = 1000 ∧ (24:ℕ)*37 = 888 := by decide

theorem schur_response : base - (1/37:ℚ)^2/888 = response := by
  norm_num [response, base]

-- Completing the square gives the variational Schur identity.
theorem schur_energy (x y : ℚ) :
    base*x^2+2*(1/37)*x*y+888*y^2 =
      response*x^2+888*(y+x/(37*888))^2 := by
  norm_num [response, base]
  ring

theorem schur_minimum (x y : ℚ) :
    response*x^2 ≤ base*x^2+2*(1/37)*x*y+888*y^2 := by
  rw [schur_energy]
  nlinarith [sq_nonneg (y+x/(37*888))]

theorem schur_attained (x : ℚ) :
    base*x^2+2*(1/37)*x*(-x/(37*888))+888*(-x/(37*888))^2 =
      response*x^2 := by
  norm_num [base, response]
  ring

theorem codata_residual_bound : |response-codata| < sigma/50 := by
  norm_num [response, base, codata, sigma, abs_of_pos, abs_of_neg]

-- The alternative response uses the specified excitation correction.
-- No physical interpretation of that excitation is assumed.
theorem excitation_gap :
    response-excitedResponse = 1/1663039296 := by
  norm_num [response, excitedResponse, base]

theorem excited_residual_bound :
    |excitedResponse-codata| < sigma/100 := by
  norm_num [excitedResponse, base, codata, sigma, abs_of_pos, abs_of_neg]

theorem three_sigma_spacing (s : ℚ) :
    3*s < response-excitedResponse ↔ s < 1/4989117888 := by
  rw [excitation_gap]
  constructor <;> intro h <;> linarith

#print axioms dimension_four
#print axioms dimension_small
#print axioms dimension_large
#print axioms dimension_unique
#print axioms response_fraction
#print axioms geometric_counts
#print axioms schur_response
#print axioms schur_energy
#print axioms schur_minimum
#print axioms schur_attained
#print axioms codata_residual_bound
#print axioms excitation_gap
#print axioms excited_residual_bound
#print axioms three_sigma_spacing
end ROVGRID.Alpha
end
