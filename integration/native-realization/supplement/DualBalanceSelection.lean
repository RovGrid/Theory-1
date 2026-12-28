import VesselCore
namespace ROVGRID.Vessels
theorem dual_balance_selection (A d m I B G : Int)
    (ha : 0 < A) (hd : 0 < d) (hm : 0 < m)
    (hb : B = m*A) (hi : 2*(I-1) = m*A*(A-1))
    (hg : 2*G = d*(d-1)) (hs : I-1 = B) (hr : G = d) : A=3 ∧ d=3 := by
  exact ⟨(sector_balance_unique A m I ha hm hi).mp (hs.trans hb),
    (pair_balance_unique d G hd hg).mp hr⟩
#print axioms dual_balance_selection
end ROVGRID.Vessels
