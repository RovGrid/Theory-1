import Mathlib

/- Formal components of harmonic cycles 26–29, 25 December 2026.
   The distance lower bound holds over every commutative group, with no
   assumption that the source positions lie in a finite group.
   Real-lift noise lower bounds below are not the full circular minimax proof. -/
namespace ROVGRID.HarmonicAudit
open Finset

-- Independent proof from the supplied toggle construction.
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



noncomputable def agree {ι G : Type*} [Fintype ι] [DecidableEq ι]
    [CommGroup G] [DecidableEq G] (X Y : ι → G) : Finset (Finset ι) :=
  Finset.univ.filter (fun s => readout X s = readout Y s)

noncomputable def differ {ι G : Type*} [Fintype ι] [DecidableEq ι]
    [CommGroup G] [DecidableEq G] (X Y : ι → G) : Finset (Finset ι) :=
  Finset.univ.filter (fun s => readout X s ≠ readout Y s)

theorem agreement_at_most_half {ι G : Type*} [Fintype ι] [DecidableEq ι]
    [CommGroup G] [DecidableEq G] (X Y : ι → G) (i : ι) (h : X i ≠ Y i) :
    2*(agree X Y).card ≤ 2^Fintype.card ι := by
  classical
  by_contra! hn
  obtain ⟨s, hs, hi, ht⟩ := dense_subset_edge (agree X Y) i hn
  have e0 : readout X s = readout Y s := (Finset.mem_filter.mp hs).2
  have e1 : readout X (insert i s) = readout Y (insert i s) := (Finset.mem_filter.mp ht).2
  apply h
  rw [← edge_reconstruct X s i hi, ← edge_reconstruct Y s i hi, e0, e1]

theorem distance_at_least_half {ι G : Type*} [Fintype ι] [DecidableEq ι]
    [CommGroup G] [DecidableEq G] (X Y : ι → G) (i : ι) (h : X i ≠ Y i) :
    2^Fintype.card ι ≤ 2*(differ X Y).card := by
  classical
  have ha := agreement_at_most_half X Y i h
  have hd : (agree X Y).card + (differ X Y).card = 2^Fintype.card ι := by
    unfold agree differ
    rw [Finset.card_filter_add_card_filter_not]
    simp [Fintype.card_finset]
  omega

-- Exact error/erasure uniqueness from a Hamming lower bound.
-- E and T count erased positions and errors per candidate; any two candidate
-- codewords explaining the same observation can differ in at most E+2*T.
theorem error_erasure_exclusion (D E T actual : Nat)
    (hd : D≤actual) (hc : actual≤E+2*T) (hbudget : 2*T+E<D) : False := by omega

-- Two indistinguishable real-lift sources yield the sharp scalar lower bound.
theorem two_source_bound (eps estimate : ℝ) (_he : 0≤eps) :
    2*eps ≤ max |estimate-(-2*eps)| |estimate-2*eps| := by
  by_contra! h
  have h1 := lt_of_le_of_lt (le_max_left |estimate-(-2*eps)| |estimate-2*eps|) h
  have h2 := lt_of_le_of_lt (le_max_right |estimate-(-2*eps)| |estimate-2*eps|) h
  have h1' := (abs_lt.mp h1).2
  have h2' := (abs_lt.mp h2).1
  linarith

theorem no_erasure_lower_bound (eps estimate : ℝ) (_he : 0≤eps) :
    eps ≤ max |estimate-(-eps)| |estimate-eps| := by
  by_contra! h
  have h1 := lt_of_le_of_lt (le_max_left |estimate-(-eps)| |estimate-eps|) h
  have h2 := lt_of_le_of_lt (le_max_right |estimate-(-eps)| |estimate-eps|) h
  have h1' := (abs_lt.mp h1).2
  have h2' := (abs_lt.mp h2).1
  linarith

#print axioms agreement_at_most_half
#print axioms distance_at_least_half
#print axioms error_erasure_exclusion
#print axioms two_source_bound
#print axioms no_erasure_lower_bound
end ROVGRID.HarmonicAudit
