import CommonSelectionKernel
import BinduDoubleSelection
import ROVGRID_RadialSelection

namespace ROVGRID.NativeCompression

theorem folding_cancellation_reconstructed (N r : ℚ) :
    2*(ROVGRID.BinduDoubleSelection.f2 N r-N)=N*r*(r-3) := by
  have h := folding_divided N r
  norm_num [pair, source, psi, triple] at h
  simpa [ROVGRID.BinduDoubleSelection.f2, mul_assoc] using h

theorem folding_exact_selection (N r : ℚ) (hN : N ≠ 0) (hr : 0<r) :
    ROVGRID.BinduDoubleSelection.f2 N r=N ↔ r=triple := by
  have h := fold_select N r hN hr
  norm_num [pair,source] at h
  simpa [ROVGRID.BinduDoubleSelection.f2] using h

theorem radial_two_shells_reconstructed (d : ℚ) (hd : 3≤d) :
    ROVGRID.RadialSelection.radialSq d 1=ROVGRID.RadialSelection.radialSq d 2 ↔ d=3 := by
  have hp : 0<d := by linarith
  have h := radial_select d hp
  norm_num [quad,pair,source,triple] at h
  have h2 := h
  rw [eq_comm] at h2
  norm_num [ROVGRID.RadialSelection.radialSq]
  exact h2

theorem radial_uniform_reconstructed (d : ℕ) (hd : 3≤d) :
    (∀ k : ℕ, 0<k → k<d → ROVGRID.RadialSelection.radialSq (d:ℚ) (k:ℚ)=
      ROVGRID.RadialSelection.radialSq (d:ℚ) 1) ↔ d=3 := by
  constructor
  · intro h
    have hq : (3:ℚ)≤(d:ℚ) := by exact_mod_cast hd
    have he : ROVGRID.RadialSelection.radialSq (d:ℚ) 2 =
        ROVGRID.RadialSelection.radialSq (d:ℚ) 1 := by
      simpa using h 2 (by omega) (by omega)
    have hs := (radial_two_shells_reconstructed (d:ℚ) hq).mp he.symm
    exact_mod_cast hs
  · intro h
    subst d
    intro k hk hkd
    interval_cases k <;> norm_num [ROVGRID.RadialSelection.radialSq]

-- The original square exception remains valid, so equal available shell
-- radii do not select dimension 3 without the nontrivial two-shell premise.
theorem radial_lower_domain_control :
    ∀ k : ℕ, 0<k → k<2 →
      ROVGRID.RadialSelection.radialSq 2 (k:ℚ)=ROVGRID.RadialSelection.radialSq 2 1 :=
  ROVGRID.RadialSelection.square_exception

end ROVGRID.NativeCompression
