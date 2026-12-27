import GeometryLab20261224
import LatestGeometry20261225
import BaseInvariance20261225

namespace ROVGRID.Unified20261225
open Lean.Grind

theorem shared_radius (r : Int) (hr : 0 < r) :
    (LatestGeometry.inner r - 1 = LatestGeometry.boundary r) ↔
      (LatestGeometry.codeBudget r - LatestGeometry.star r = 6) :=
  LatestGeometry.same_selection r hr

theorem selected_numeric_chain (r : Int) (hr : 0 < r)
    (h : LatestGeometry.codeBudget r - LatestGeometry.star r = 6) :
    r=3 ∧ LatestGeometry.hex r=37 ∧ LatestGeometry.star r=73 ∧
    LatestGeometry.codeBudget r=79 ∧ (r-1)^3=8 ∧ r*(r-1)=6 ∧
    (r+1)^5=1024 ∧ ((r+1)^5-(2*(r-1)^3)*(2*(r-1)^3+1)/2)=888 :=
  LatestGeometry.selected_outputs r hr h

theorem selected_chain_in_all_bases (B C : Nat) :
    BaseInvariance.val C (BaseInvariance.transfer B C (BaseInvariance.enc B 888))=888 := by
  unfold BaseInvariance.transfer
  rw [BaseInvariance.decode_encode,BaseInvariance.decode_encode]

theorem arithmetic_matches_cube (d : Nat) (hd : 2≤d) :
    Cube.incident d ↔ LatestGeometry.codeBudget (Int.ofNat d) - LatestGeometry.star (Int.ofNat d)=6 := by
  have hd' : 0 < (d:ℤ) := by exact_mod_cast (show 0 < d by omega)
  change Cube.incident d ↔ LatestGeometry.codeBudget (d:ℤ) - LatestGeometry.star (d:ℤ) = 6
  rw [Cube.choice d hd, LatestGeometry.gap_select (d:ℤ) hd']
  norm_cast

#print axioms shared_radius
#print axioms selected_numeric_chain
#print axioms selected_chain_in_all_bases
#print axioms arithmetic_matches_cube
end ROVGRID.Unified20261225
