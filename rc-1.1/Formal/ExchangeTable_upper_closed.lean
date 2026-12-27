import ExchangeBridgeBase
import ExchangeUpperTables
namespace ROVGRID.ExchangeBridge
open ROVGRID.AffineCubeE8 ROVGRID.GlueBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem upper_closed_15 (t : Fin 8) (ht : crosses (15 : Fin 256) t) :
  (upperLabels (15 : Fin 256)).image (gupper (15 : Fin 256) t)=upperLabels (15 : Fin 256) := by
  rw [upper_table_15]
  fin_cases t
  all_goals revert ht
  all_goals decide +kernel

private theorem upper_closed_51 (t : Fin 8) (ht : crosses (51 : Fin 256) t) :
  (upperLabels (51 : Fin 256)).image (gupper (51 : Fin 256) t)=upperLabels (51 : Fin 256) := by
  rw [upper_table_51]
  fin_cases t
  all_goals revert ht
  all_goals decide +kernel

private theorem upper_closed_60 (t : Fin 8) (ht : crosses (60 : Fin 256) t) :
  (upperLabels (60 : Fin 256)).image (gupper (60 : Fin 256) t)=upperLabels (60 : Fin 256) := by
  rw [upper_table_60]
  fin_cases t
  all_goals revert ht
  all_goals decide +kernel

private theorem upper_closed_85 (t : Fin 8) (ht : crosses (85 : Fin 256) t) :
  (upperLabels (85 : Fin 256)).image (gupper (85 : Fin 256) t)=upperLabels (85 : Fin 256) := by
  rw [upper_table_85]
  fin_cases t
  all_goals revert ht
  all_goals decide +kernel

private theorem upper_closed_90 (t : Fin 8) (ht : crosses (90 : Fin 256) t) :
  (upperLabels (90 : Fin 256)).image (gupper (90 : Fin 256) t)=upperLabels (90 : Fin 256) := by
  rw [upper_table_90]
  fin_cases t
  all_goals revert ht
  all_goals decide +kernel

private theorem upper_closed_102 (t : Fin 8) (ht : crosses (102 : Fin 256) t) :
  (upperLabels (102 : Fin 256)).image (gupper (102 : Fin 256) t)=upperLabels (102 : Fin 256) := by
  rw [upper_table_102]
  fin_cases t
  all_goals revert ht
  all_goals decide +kernel

private theorem upper_closed_105 (t : Fin 8) (ht : crosses (105 : Fin 256) t) :
  (upperLabels (105 : Fin 256)).image (gupper (105 : Fin 256) t)=upperLabels (105 : Fin 256) := by
  rw [upper_table_105]
  fin_cases t
  all_goals revert ht
  all_goals decide +kernel

private theorem upper_closed_150 (t : Fin 8) (ht : crosses (150 : Fin 256) t) :
  (upperLabels (150 : Fin 256)).image (gupper (150 : Fin 256) t)=upperLabels (150 : Fin 256) := by
  rw [upper_table_150]
  fin_cases t
  all_goals revert ht
  all_goals decide +kernel

private theorem upper_closed_153 (t : Fin 8) (ht : crosses (153 : Fin 256) t) :
  (upperLabels (153 : Fin 256)).image (gupper (153 : Fin 256) t)=upperLabels (153 : Fin 256) := by
  rw [upper_table_153]
  fin_cases t
  all_goals revert ht
  all_goals decide +kernel

private theorem upper_closed_165 (t : Fin 8) (ht : crosses (165 : Fin 256) t) :
  (upperLabels (165 : Fin 256)).image (gupper (165 : Fin 256) t)=upperLabels (165 : Fin 256) := by
  rw [upper_table_165]
  fin_cases t
  all_goals revert ht
  all_goals decide +kernel

private theorem upper_closed_170 (t : Fin 8) (ht : crosses (170 : Fin 256) t) :
  (upperLabels (170 : Fin 256)).image (gupper (170 : Fin 256) t)=upperLabels (170 : Fin 256) := by
  rw [upper_table_170]
  fin_cases t
  all_goals revert ht
  all_goals decide +kernel

private theorem upper_closed_195 (t : Fin 8) (ht : crosses (195 : Fin 256) t) :
  (upperLabels (195 : Fin 256)).image (gupper (195 : Fin 256) t)=upperLabels (195 : Fin 256) := by
  rw [upper_table_195]
  fin_cases t
  all_goals revert ht
  all_goals decide +kernel

private theorem upper_closed_204 (t : Fin 8) (ht : crosses (204 : Fin 256) t) :
  (upperLabels (204 : Fin 256)).image (gupper (204 : Fin 256) t)=upperLabels (204 : Fin 256) := by
  rw [upper_table_204]
  fin_cases t
  all_goals revert ht
  all_goals decide +kernel

private theorem upper_closed_240 (t : Fin 8) (ht : crosses (240 : Fin 256) t) :
  (upperLabels (240 : Fin 256)).image (gupper (240 : Fin 256) t)=upperLabels (240 : Fin 256) := by
  rw [upper_table_240]
  fin_cases t
  all_goals revert ht
  all_goals decide +kernel
theorem upper_closed : ∀ h : Fin 256, h ∈ cuts → ∀ t : Fin 8, crosses h t →
    (upperLabels h).image (gupper h t)=upperLabels h := by
  intro h hh t ht
  rcases cut_values h hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact upper_closed_15 t ht
  · exact upper_closed_51 t ht
  · exact upper_closed_60 t ht
  · exact upper_closed_85 t ht
  · exact upper_closed_90 t ht
  · exact upper_closed_102 t ht
  · exact upper_closed_105 t ht
  · exact upper_closed_150 t ht
  · exact upper_closed_153 t ht
  · exact upper_closed_165 t ht
  · exact upper_closed_170 t ht
  · exact upper_closed_195 t ht
  · exact upper_closed_204 t ht
  · exact upper_closed_240 t ht

end ROVGRID.ExchangeBridge
