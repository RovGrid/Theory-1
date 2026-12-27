import ExchangePairDefs
namespace ROVGRID.ExchangeBridge
open ROVGRID.AffineCubeE8 ROVGRID.GlueBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem word_pair_surj : ∀ h : Fin 256, h ∈ cuts → ∀ t : Fin 8, crosses h t →
    (low h).image (wordPair h t)=((low h).image (fword h)).product ((low h).image (fword h)) := by
  intro h hh t ht
  rcases cut_values h hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals fin_cases t
  all_goals revert ht
  all_goals decide +kernel


end ROVGRID.ExchangeBridge
