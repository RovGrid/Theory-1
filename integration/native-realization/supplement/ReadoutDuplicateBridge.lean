import HarmonicAuditBridge
import UniversalReconstruction
namespace ROVGRID.NativeCompression
open Finset
-- The two definitions agree on their complete domains, with identical instances.
theorem toggle_dictionary {ι : Type*} [DecidableEq ι] (i : ι) (s : Finset ι) :
    ROVGRID.HarmonicAudit.toggle i s=ROVGRID.Reconstruction.toggle i s := rfl
theorem readout_dictionary {ι G : Type*} [CommGroup G] (X : ι → G) (s : Finset ι) :
    ROVGRID.HarmonicAudit.readout X s=ROVGRID.Reconstruction.readout X s := rfl
theorem toggle_reconstructed {ι : Type*} [DecidableEq ι] (i : ι) :
    Function.Involutive (ROVGRID.HarmonicAudit.toggle i) :=
  ROVGRID.Reconstruction.toggle_involutive i
theorem dense_pair_reconstructed {α : Type*} [Fintype α] [DecidableEq α]
    (T : Finset α) (e : α ≃ α) (h : Fintype.card α < 2*T.card) :
    ∃ a ∈ T, e a ∈ T :=
  ROVGRID.Reconstruction.dense_family_pair T e h
theorem dense_edge_reconstructed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Finset (Finset ι)) (i : ι)
    (h : 2^Fintype.card ι<2*T.card) :
    ∃ s ∈ T, i ∉ s ∧ insert i s ∈ T :=
  ROVGRID.Reconstruction.dense_subset_edge T i h
theorem edge_reconstructed {ι G : Type*} [DecidableEq ι] [CommGroup G]
    (X : ι → G) (s : Finset ι) (i : ι) (h : i ∉ s) :
    ROVGRID.HarmonicAudit.readout X (insert i s)/ROVGRID.HarmonicAudit.readout X s=X i :=
  ROVGRID.Reconstruction.edge_reconstruct X s i h
end ROVGRID.NativeCompression
