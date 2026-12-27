import Mathlib

/- ROVGRID_DynamicsAudit | Theory-1 | 028ec73c34ca2eca0ab9da0ad9d74df6a12353b8 | ROVGRID_DynamicsAudit.lean | historical check 49104890823 -/
section
namespace ROVGRID.DynamicsAudit
set_option warningAsError true

-- Fourier symbol of the unit-weight 24 by 37 periodic graph Laplacian.
noncomputable def symbol (u v : ℝ) : ℝ := 4 - 2*Real.cos u - 2*Real.cos v

theorem symbol_bounds (u v : ℝ) : 0 ≤ symbol u v ∧ symbol u v ≤ 8 := by
  unfold symbol
  constructor
  · linarith [Real.cos_le_one u, Real.cos_le_one v]
  · linarith [Real.neg_one_le_cos u, Real.neg_one_le_cos v]

-- This is the same shifted operator used for uniform-probe screening.
theorem shifted_bounds (u v : ℝ) :
    1 ≤ 1 + symbol u v ∧ 1 + symbol u v ≤ 9 := by
  have h := symbol_bounds u v
  constructor <;> linarith [h.1, h.2]

theorem shifted_ratio_bound (u v s t : ℝ) :
    (1 + symbol u v) / (1 + symbol s t) ≤ 9 := by
  have h := shifted_bounds u v
  have h' := shifted_bounds s t
  have hp : 0 < 1 + symbol s t := by linarith [h'.1]
  apply (div_le_iff₀ hp).2
  linarith [h.2, h'.1]

theorem shifted_mass_ratio_obstruction (u v s t : ℝ) :
    (1 + symbol u v) / (1 + symbol s t) < 200 := by
  linarith [shifted_ratio_bound u v s t]

-- The uniform response is blind to internal topology when the
-- internal operator fixes the constant mode. Exact scalar arithmetic.
theorem uniform_probe_correction :
    (888 : ℚ)*(1/(37*888))^2 = 1/(37^2*888) := by
  norm_num

theorem uniform_probe_response :
    (137 : ℚ)+36/1000-888*(1/(37*888))^2 = 20823853399/151959000 := by
  norm_num

#print axioms symbol_bounds
#print axioms shifted_bounds
#print axioms shifted_ratio_bound
#print axioms shifted_mass_ratio_obstruction
#print axioms uniform_probe_correction
#print axioms uniform_probe_response
end ROVGRID.DynamicsAudit
end
