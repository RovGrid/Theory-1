import ExchangeBridgeBase
namespace ROVGRID.ExchangeBridge
open ROVGRID.AffineCubeE8 ROVGRID.GlueBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem fixed_word_card : ∀ h : Fin 256, h ∈ cuts → ∀ t : Fin 8, crosses h t →
    ((low h).filter (fun c => gword t c=c)).card=2 := by
  intro h hh t ht
  rcases cut_values h hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals fin_cases t
  all_goals revert ht
  all_goals decide +kernel


end ROVGRID.ExchangeBridge
