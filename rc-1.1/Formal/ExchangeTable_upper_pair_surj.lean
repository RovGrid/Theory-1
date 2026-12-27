import ExchangePairDefs
import ExchangeUpperTables
namespace ROVGRID.ExchangeBridge
open ROVGRID.AffineCubeE8 ROVGRID.GlueBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem upper_pair_surj_15 (t : Fin 8) (ht : crosses (15 : Fin 256) t) :
  (upperLabels (15 : Fin 256)).image (upperPair (15 : Fin 256) t)=((upperLabels (15 : Fin 256)).image (fupper (15 : Fin 256))).product ((upperLabels (15 : Fin 256)).image (fupper (15 : Fin 256))) := by
  rw [upper_table_15]
  fin_cases t
  all_goals revert ht
  all_goals decide +kernel

private theorem upper_pair_surj_51 (t : Fin 8) (ht : crosses (51 : Fin 256) t) :
  (upperLabels (51 : Fin 256)).image (upperPair (51 : Fin 256) t)=((upperLabels (51 : Fin 256)).image (fupper (51 : Fin 256))).product ((upperLabels (51 : Fin 256)).image (fupper (51 : Fin 256))) := by
  rw [upper_table_51]
  fin_cases t
  all_goals revert ht
  all_goals decide +kernel

private theorem upper_pair_surj_60 (t : Fin 8) (ht : crosses (60 : Fin 256) t) :
  (upperLabels (60 : Fin 256)).image (upperPair (60 : Fin 256) t)=((upperLabels (60 : Fin 256)).image (fupper (60 : Fin 256))).product ((upperLabels (60 : Fin 256)).image (fupper (60 : Fin 256))) := by
  rw [upper_table_60]
  fin_cases t
  all_goals revert ht
  all_goals decide +kernel

private theorem upper_pair_surj_85 (t : Fin 8) (ht : crosses (85 : Fin 256) t) :
  (upperLabels (85 : Fin 256)).image (upperPair (85 : Fin 256) t)=((upperLabels (85 : Fin 256)).image (fupper (85 : Fin 256))).product ((upperLabels (85 : Fin 256)).image (fupper (85 : Fin 256))) := by
  rw [upper_table_85]
  fin_cases t
  all_goals revert ht
  all_goals decide +kernel

private theorem upper_pair_surj_90 (t : Fin 8) (ht : crosses (90 : Fin 256) t) :
  (upperLabels (90 : Fin 256)).image (upperPair (90 : Fin 256) t)=((upperLabels (90 : Fin 256)).image (fupper (90 : Fin 256))).product ((upperLabels (90 : Fin 256)).image (fupper (90 : Fin 256))) := by
  rw [upper_table_90]
  fin_cases t
  all_goals revert ht
  all_goals decide +kernel

private theorem upper_pair_surj_102 (t : Fin 8) (ht : crosses (102 : Fin 256) t) :
  (upperLabels (102 : Fin 256)).image (upperPair (102 : Fin 256) t)=((upperLabels (102 : Fin 256)).image (fupper (102 : Fin 256))).product ((upperLabels (102 : Fin 256)).image (fupper (102 : Fin 256))) := by
  rw [upper_table_102]
  fin_cases t
  all_goals revert ht
  all_goals decide +kernel

private theorem upper_pair_surj_105 (t : Fin 8) (ht : crosses (105 : Fin 256) t) :
  (upperLabels (105 : Fin 256)).image (upperPair (105 : Fin 256) t)=((upperLabels (105 : Fin 256)).image (fupper (105 : Fin 256))).product ((upperLabels (105 : Fin 256)).image (fupper (105 : Fin 256))) := by
  rw [upper_table_105]
  fin_cases t
  all_goals revert ht
  all_goals decide +kernel

private theorem upper_pair_surj_150 (t : Fin 8) (ht : crosses (150 : Fin 256) t) :
  (upperLabels (150 : Fin 256)).image (upperPair (150 : Fin 256) t)=((upperLabels (150 : Fin 256)).image (fupper (150 : Fin 256))).product ((upperLabels (150 : Fin 256)).image (fupper (150 : Fin 256))) := by
  rw [upper_table_150]
  fin_cases t
  all_goals revert ht
  all_goals decide +kernel

private theorem upper_pair_surj_153 (t : Fin 8) (ht : crosses (153 : Fin 256) t) :
  (upperLabels (153 : Fin 256)).image (upperPair (153 : Fin 256) t)=((upperLabels (153 : Fin 256)).image (fupper (153 : Fin 256))).product ((upperLabels (153 : Fin 256)).image (fupper (153 : Fin 256))) := by
  rw [upper_table_153]
  fin_cases t
  all_goals revert ht
  all_goals decide +kernel

private theorem upper_pair_surj_165 (t : Fin 8) (ht : crosses (165 : Fin 256) t) :
  (upperLabels (165 : Fin 256)).image (upperPair (165 : Fin 256) t)=((upperLabels (165 : Fin 256)).image (fupper (165 : Fin 256))).product ((upperLabels (165 : Fin 256)).image (fupper (165 : Fin 256))) := by
  rw [upper_table_165]
  fin_cases t
  all_goals revert ht
  all_goals decide +kernel

private theorem upper_pair_surj_170 (t : Fin 8) (ht : crosses (170 : Fin 256) t) :
  (upperLabels (170 : Fin 256)).image (upperPair (170 : Fin 256) t)=((upperLabels (170 : Fin 256)).image (fupper (170 : Fin 256))).product ((upperLabels (170 : Fin 256)).image (fupper (170 : Fin 256))) := by
  rw [upper_table_170]
  fin_cases t
  all_goals revert ht
  all_goals decide +kernel

private theorem upper_pair_surj_195 (t : Fin 8) (ht : crosses (195 : Fin 256) t) :
  (upperLabels (195 : Fin 256)).image (upperPair (195 : Fin 256) t)=((upperLabels (195 : Fin 256)).image (fupper (195 : Fin 256))).product ((upperLabels (195 : Fin 256)).image (fupper (195 : Fin 256))) := by
  rw [upper_table_195]
  fin_cases t
  all_goals revert ht
  all_goals decide +kernel

private theorem upper_pair_surj_204 (t : Fin 8) (ht : crosses (204 : Fin 256) t) :
  (upperLabels (204 : Fin 256)).image (upperPair (204 : Fin 256) t)=((upperLabels (204 : Fin 256)).image (fupper (204 : Fin 256))).product ((upperLabels (204 : Fin 256)).image (fupper (204 : Fin 256))) := by
  rw [upper_table_204]
  fin_cases t
  all_goals revert ht
  all_goals decide +kernel

private theorem upper_pair_surj_240 (t : Fin 8) (ht : crosses (240 : Fin 256) t) :
  (upperLabels (240 : Fin 256)).image (upperPair (240 : Fin 256) t)=((upperLabels (240 : Fin 256)).image (fupper (240 : Fin 256))).product ((upperLabels (240 : Fin 256)).image (fupper (240 : Fin 256))) := by
  rw [upper_table_240]
  fin_cases t
  all_goals revert ht
  all_goals decide +kernel
theorem upper_pair_surj : ∀ h : Fin 256, h ∈ cuts → ∀ t : Fin 8, crosses h t →
    (upperLabels h).image (upperPair h t)=((upperLabels h).image (fupper h)).product ((upperLabels h).image (fupper h)) := by
  intro h hh t ht
  rcases cut_values h hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact upper_pair_surj_15 t ht
  · exact upper_pair_surj_51 t ht
  · exact upper_pair_surj_60 t ht
  · exact upper_pair_surj_85 t ht
  · exact upper_pair_surj_90 t ht
  · exact upper_pair_surj_102 t ht
  · exact upper_pair_surj_105 t ht
  · exact upper_pair_surj_150 t ht
  · exact upper_pair_surj_153 t ht
  · exact upper_pair_surj_165 t ht
  · exact upper_pair_surj_170 t ht
  · exact upper_pair_surj_195 t ht
  · exact upper_pair_surj_204 t ht
  · exact upper_pair_surj_240 t ht

end ROVGRID.ExchangeBridge
