import ExchangeBridgeBase
namespace ROVGRID.ExchangeBridge
open ROVGRID.AffineCubeE8 ROVGRID.GlueBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem word_closed : ∀ h : Fin 256, h ∈ cuts → ∀ t : Fin 8, crosses h t →
    words.image (gword t)=words := by
  intro h hh t ht
  fin_cases t <;> decide +kernel
end ROVGRID.ExchangeBridge
