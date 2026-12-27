import Mathlib

/- Source: rg_extract/ROVGRID_Universal_Reconstruction/UniversalReconstruction.lean -/
section
namespace ROVGRID.Reconstruction
open Finset

-- A flip pairs every subset with the subset obtained by toggling one source.
def toggle {ι : Type*} [DecidableEq ι] (i : ι) (s : Finset ι) : Finset ι :=
  if i ∈ s then s.erase i else insert i s

theorem toggle_involutive {ι : Type*} [DecidableEq ι] (i : ι) :
    Function.Involutive (toggle i) := by
  intro s
  by_cases h : i ∈ s
  · simp [toggle, h, Finset.insert_erase h]
  · simp [toggle, h]

-- Pure counting, with no algebraic assumptions on the sources.
theorem dense_family_pair {α : Type*} [Fintype α] [DecidableEq α]
    (T : Finset α) (e : α ≃ α)
    (h : Fintype.card α < 2 * T.card) :
    ∃ a ∈ T, e a ∈ T := by
  classical
  by_contra hn
  have hd : Disjoint (T.map e.toEmbedding) T := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨b, hbt, hba⟩ := Finset.mem_map.mp ha
    change e b = a at hba
    exact hn ⟨b, hbt, hba.symm ▸ hb⟩
  have hc : ((T.map e.toEmbedding) ∪ T).card ≤ Fintype.card α := by
    simpa using (Finset.card_le_card
      (show (T.map e.toEmbedding) ∪ T ⊆ Finset.univ from Finset.subset_univ _))
  rw [Finset.card_union_of_disjoint hd, Finset.card_map] at hc
  omega

theorem dense_subset_edge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Finset (Finset ι)) (i : ι)
    (h : 2 ^ Fintype.card ι < 2 * T.card) :
    ∃ s ∈ T, i ∉ s ∧ insert i s ∈ T := by
  classical
  let e : Finset ι ≃ Finset ι :=
    { toFun := toggle i, invFun := toggle i,
      left_inv := toggle_involutive i, right_inv := toggle_involutive i }
  have h' : Fintype.card (Finset ι) < 2 * T.card := by
    simpa [Fintype.card_finset] using h
  obtain ⟨s, hs, ht⟩ := dense_family_pair T e h'
  change toggle i s ∈ T at ht
  by_cases hi : i ∈ s
  · have he : s.erase i ∈ T := by simpa [toggle, hi] using ht
    exact ⟨s.erase i, he, by simp, by simpa [Finset.insert_erase hi] using hs⟩
  · exact ⟨s, hs, hi, by simpa [toggle, hi] using ht⟩

def readout {ι G : Type*} [CommGroup G] (X : ι → G)
    (s : Finset ι) : G := ∏ j ∈ s, X j

theorem edge_reconstruct {ι G : Type*} [DecidableEq ι] [CommGroup G]
    (X : ι → G) (s : Finset ι) (i : ι) (h : i ∉ s) :
    readout X (insert i s) / readout X s = X i := by
  simp [readout, Finset.prod_insert h]

-- The empty subset is free side information: its product equals 1.
-- R contains only surviving nonempty readouts.
theorem universal_reconstruction {ι G : Type*}
    [Fintype ι] [DecidableEq ι] [CommGroup G]
    (X : ι → G) (R : Finset (Finset ι))
    (h0 : (∅ : Finset ι) ∉ R)
    (h : 2 ^ Fintype.card ι ≤ 2 * R.card) :
    ∀ i : ι, ∃ s : Finset ι,
      s ∈ insert ∅ R ∧ i ∉ s ∧ insert i s ∈ insert ∅ R ∧
      readout X (insert i s) / readout X s = X i := by
  classical
  intro i
  have hc : (insert (∅ : Finset ι) R).card = R.card + 1 :=
    Finset.card_insert_of_notMem h0
  have hd : 2 ^ Fintype.card ι < 2 * (insert (∅ : Finset ι) R).card := by
    rw [hc]
    omega
  obtain ⟨s, hs, hi, ht⟩ := dense_subset_edge (insert ∅ R) i hd
  exact ⟨s, hs, hi, ht, edge_reconstruct X s i hi⟩

-- Distinct inputs agreeing away from an erased coordinate produce equal
-- products for every surviving subset that omits that coordinate.
theorem missing_coordinate {ι G : Type*} [CommGroup G]
    (X Y : ι → G) (i : ι) (s : Finset ι) (hi : i ∉ s)
    (h : ∀ j, j ≠ i → X j = Y j) :
    readout X s = readout Y s := by
  unfold readout
  apply Finset.prod_congr rfl
  intro j hj
  apply h
  intro he
  exact hi (he ▸ hj)

-- Improved one-erasure cost for the stated all-positive construction.
theorem improved_cost (n : ℤ) :
    (n^2+n-1) + (n*(n-2)+(n-1)) = 2*n^2-2 := by ring

#print axioms universal_reconstruction
#print axioms missing_coordinate
#print axioms improved_cost
end ROVGRID.Reconstruction
end
