import ProjectedEvolution
import HexOverlap
import NativeRealization

namespace ROVGRID.UnifiedThreeLayers
open ROVGRID.OfficialDictionary ROVGRID.ProjectedEvolution
open ROVGRID.GridWordBridge ROVGRID.OrbitReconstruction

-- The original spectral coordinates, the geometric form and its realized
-- projected state follow the same dynamics for every number of iterations.
theorem source_form_all_time (f : Official 2) (t : Nat) :
    officialToGrid 2 (iterate sourceH2 t f) =
      iterate (gridHamming 2) t (officialToGrid 2 f) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [iterate, sourceH2_is_gridHamming, ih]

theorem source_product_all_time (f : Official 2) (t : Nat) :
    gridMean 16 (officialToGrid 2 (iterate sourceH2 t f)) =
      iterate (projectedStep 2) t (gridMean 16 (officialToGrid 2 f)) := by
  rw [source_form_all_time]
  exact projected_evolution_all_time 2 t (officialToGrid 2 f)

-- At each realized time, the mean and residual jointly reconstruct the
-- full integer cell values times eight, not just their visible shape.
theorem product_recovery_all_time (f : Official 2) (t : Nat) (x y : Fin 32) :
    gridRestore 16
      (gridMean 16 (officialToGrid 2 (iterate sourceH2 t f)))
      (gridResidual 16 (officialToGrid 2 (iterate sourceH2 t f))) x y =
      8 * iterate (gridHamming 2) t (officialToGrid 2 f) x y := by
  rw [physical_coordinate_reconstruction, source_form_all_time]

-- The actual lattice overlap, rather than its cardinality alone, supplies
-- the two address factors of the level-two spectral source.
abbrev O := ROVGRID.HexOverlap.Points 3
abbrev Tagged := O × O × Fin 4
abbrev OldTagged := Fin 16 × Fin 16 × Fin 4

def toAddress (p : Tagged) : OldTagged :=
  (ROVGRID.HexOverlap.index 3 p.1, ROVGRID.HexOverlap.index 3 p.2.1, p.2.2)

def fromAddress (p : OldTagged) : Tagged :=
  (ROVGRID.HexOverlap.point 3 p.1, ROVGRID.HexOverlap.point 3 p.2.1, p.2.2)

theorem overlap_source_roundtrip (p : Tagged) : fromAddress (toAddress p) = p := by
  rcases p with ⟨a,b,k⟩
  simp [toAddress, fromAddress, ROVGRID.HexOverlap.point_index]

theorem source_overlap_roundtrip (p : OldTagged) : toAddress (fromAddress p) = p := by
  rcases p with ⟨a,b,k⟩
  simp [toAddress, fromAddress, ROVGRID.HexOverlap.index_point]

def swapOverlap (p : Tagged) : Tagged := (p.2.1,p.1,p.2.2)
def swapSource (p : OldTagged) : OldTagged := (p.2.1,p.1,p.2.2)

theorem overlap_exchange_dictionary (p : Tagged) :
    toAddress (swapOverlap p) = swapSource (toAddress p) := rfl

def overlapReadout (f : Official 2) : O → O → Fin 4 → Int :=
  fun p q k => f (ROVGRID.HexOverlap.index 3 p) (ROVGRID.HexOverlap.index 3 q) k

def overlapClosure (g : O → O → Fin 4 → Int) : O → O → Fin 4 → Int :=
  fun p q k => if k=0 then 4*(g p q k+g q p k) else 0

theorem overlap_closure_dictionary (f : Official 2) :
    overlapReadout (sourceB 2 f) = overlapClosure (overlapReadout f) := rfl

theorem overlap_readout_injective (f g : Official 2)
    (h : overlapReadout f = overlapReadout g) : f=g := by
  funext a b k
  have hh := congrFun (congrFun (congrFun h (ROVGRID.HexOverlap.point 3 a))
    (ROVGRID.HexOverlap.point 3 b)) k
  simpa [overlapReadout, ROVGRID.HexOverlap.index_point] using hh

#print axioms source_form_all_time
#print axioms source_product_all_time
#print axioms product_recovery_all_time
#print axioms overlap_source_roundtrip
#print axioms source_overlap_roundtrip
#print axioms overlap_exchange_dictionary
#print axioms overlap_closure_dictionary
#print axioms overlap_readout_injective
end ROVGRID.UnifiedThreeLayers
