import Mathlib

/- ROVGRID_GoldenBridge | Theory-1 | 028ec73c34ca2eca0ab9da0ad9d74df6a12353b8 | ROVGRID_GoldenBridge.lean | historical check 49104890823 -/
section
namespace ROVGRID.GoldenBridge

set_option warningAsError true

noncomputable def theta : ℝ := 540 - 180 * Real.sqrt 5
noncomputable def response : ℝ := 137 + 36/1000 - 1/(24*37^3)

-- Golden-angle polynomial: the smaller eigenvalue of
-- [[2,1],[1,1]], multiplied by the modulus 360.
theorem golden_polynomial :
    theta^2 - 1080*theta + 129600 = 0 := by
  unfold theta
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

-- Exact rationalization of the gap from the integer floor 137.
-- This is a comparison identity, not a physical derivation.
theorem gap_certificate :
    (theta - response + (36/1000 - 1/(24*37^3))) *
      (403 + 180*Real.sqrt 5) = 409 := by
  unfold theta response
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

theorem response_below_golden : response < theta := by
  have hs : Real.sqrt 5 < (2237 : ℝ)/1000 := by
    by_contra! h
    have hm := mul_nonneg (sub_nonneg.mpr h)
      (add_nonneg (Real.sqrt_nonneg 5) (by norm_num : (0 : ℝ) ≤ 2237/1000))
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  unfold response theta
  nlinarith

-- Positive semidefinite certificate for the shifted golden operator.
-- The identity proves a lower bound for every Rayleigh quotient.
theorem golden_rayleigh_certificate (x y : ℝ) :
    ((1+Real.sqrt 5)/2) *
      (2*x^2+2*x*y+y^2 - (theta/360)*(x^2+y^2)) =
      (((1+Real.sqrt 5)/2)*x+y)^2 := by
  unfold theta
  calc
    _ = (((1+Real.sqrt 5)/2)*x+y)^2 +
        ((Real.sqrt 5)^2-5)*y^2/4 := by ring
    _ = _ := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; ring

-- No normalized orthogonal compression of the unmodified
-- golden operator can give the lower ROVGRID response.
theorem no_golden_rayleigh_response (x y : ℝ) (h : 0 < x^2+y^2) :
    response*(x^2+y^2) < 360*(2*x^2+2*x*y+y^2) := by
  have hphi : 0 < (1+Real.sqrt 5)/2 := by positivity
  have hq : 0 ≤ 2*x^2+2*x*y+y^2 - (theta/360)*(x^2+y^2) := by
    by_contra! hn
    have hm := mul_neg_of_pos_of_neg hphi hn
    rw [golden_rayleigh_certificate] at hm
    exact (not_lt_of_ge (sq_nonneg _)) hm
  have hp := mul_lt_mul_of_pos_right response_below_golden h
  nlinarith

#print axioms golden_polynomial
#print axioms gap_certificate
#print axioms response_below_golden
#print axioms golden_rayleigh_certificate
#print axioms no_golden_rayleigh_response

end ROVGRID.GoldenBridge
end
