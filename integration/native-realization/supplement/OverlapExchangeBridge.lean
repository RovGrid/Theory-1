import UnifiedThreeLayers
import ROVGRID_GenesisDNA

/- The original frozen reverse-complement action is transported to the
   actual hexagonal overlap, not just another set with 16 elements. -/
namespace ROVGRID.OverlapExchangeBridge
open ROVGRID.HexOverlap
open ROVGRID.GenesisDNA

abbrev O := Points 3

def wordToOverlap (w : Word4) : O × O :=
  (point 3 (key w).1, point 3 (key w).2)

theorem wordToOverlap_injective : Function.Injective wordToOverlap := by
  intro w v h
  apply key_injective
  apply Prod.ext
  · have h' := congrArg (fun p : O × O => index 3 p.1) h
    simpa only [wordToOverlap, index_point] using h'
  · have h' := congrArg (fun p : O × O => index 3 p.2) h
    simpa only [wordToOverlap, index_point] using h'

theorem wordToOverlap_surjective : Function.Surjective wordToOverlap := by
  rintro ⟨a,b⟩
  obtain ⟨w, hw⟩ := key_surjective (index 3 a, index 3 b)
  refine ⟨w, ?_⟩
  simp only [wordToOverlap, hw, point_index]

theorem reverse_complement_is_exchange (w : Word4) :
    wordToOverlap (rcWord w) =
      ((wordToOverlap w).2, (wordToOverlap w).1) := by
  simp only [wordToOverlap, key_rc]

theorem fixed_iff_diagonal (w : Word4) :
    rcWord w = w ↔ (wordToOverlap w).1 = (wordToOverlap w).2 := by
  constructor
  · intro h
    have e := reverse_complement_is_exchange w
    rw [h] at e
    exact congrArg Prod.fst e
  · intro h
    apply wordToOverlap_injective
    rw [reverse_complement_is_exchange]
    exact Prod.ext h.symm h

def canonicalOverlap (p : O × O) : Fin 16 × Fin 16 :=
  (min (index 3 p.1) (index 3 p.2), max (index 3 p.1) (index 3 p.2))

theorem canonical_dictionary (w : Word4) :
    canonicalOverlap (wordToOverlap w) = canonical w := by
  simp only [canonicalOverlap, wordToOverlap, index_point, canonical]

theorem canonical_overlap_complete (w v : Word4) :
    canonicalOverlap (wordToOverlap w) = canonicalOverlap (wordToOverlap v) ↔
      w = v ∨ w = rcWord v := by
  simpa only [canonical_dictionary] using canonical_complete w v

def taggedWord (w : Word5) : ROVGRID.UnifiedThreeLayers.Tagged :=
  ((wordToOverlap w.1).1, (wordToOverlap w.1).2, w.2)

theorem tagged_dictionary (w : Word5) :
    ROVGRID.UnifiedThreeLayers.toAddress (taggedWord w) =
      ((key w.1).1, (key w.1).2, w.2) := by
  simp only [ROVGRID.UnifiedThreeLayers.toAddress, taggedWord, wordToOverlap,
    index_point]

-- This action exchanges the outer blocks and retains the center tag.
-- It is deliberately NOT the full reverse-complement on five symbols.
theorem tagged_exchange (w : Word5) :
    taggedWord (rcWord w.1, w.2) =
      ROVGRID.UnifiedThreeLayers.swapOverlap (taggedWord w) := by
  simp only [taggedWord, reverse_complement_is_exchange,
    ROVGRID.UnifiedThreeLayers.swapOverlap]

theorem tagged_injective : Function.Injective taggedWord := by
  intro w v h
  apply Prod.ext
  · apply wordToOverlap_injective
    have h1 := congrArg (fun p : ROVGRID.UnifiedThreeLayers.Tagged => p.1) h
    have h2 := congrArg (fun p : ROVGRID.UnifiedThreeLayers.Tagged => p.2.1) h
    exact Prod.ext h1 h2
  · exact congrArg (fun p : ROVGRID.UnifiedThreeLayers.Tagged => p.2.2) h

theorem tagged_surjective : Function.Surjective taggedWord := by
  intro p
  rcases p with ⟨a,b,c⟩
  obtain ⟨w, hw⟩ := wordToOverlap_surjective (a,b)
  exact ⟨(w,c), by simp only [taggedWord, hw]⟩

theorem exact_closure_counts :
    Fintype.card Word5 = 1024 ∧
      ROVGRID.GeometryExtension.representatives.card = 136 ∧
      Fintype.card Word5 - ROVGRID.GeometryExtension.representatives.card = 888 :=
  ⟨word5_card, orbit_representative_card, dna_residual⟩

#print axioms wordToOverlap_injective
#print axioms wordToOverlap_surjective
#print axioms reverse_complement_is_exchange
#print axioms fixed_iff_diagonal
#print axioms canonical_dictionary
#print axioms canonical_overlap_complete
#print axioms tagged_dictionary
#print axioms tagged_exchange
#print axioms tagged_injective
#print axioms tagged_surjective
#print axioms exact_closure_counts
end ROVGRID.OverlapExchangeBridge
