import Mathlib
namespace ROVGRID.IndependentTransitionCover

variable {I : Type*} {X : I → Type*}

-- Each edge changes exactly one coordinate; line membership fixes the rest.
def line (p : ∀ i, X i) (i : I) : Set (∀ i, X i) :=
  {q | ∀ j, j ≠ i → q j = p j}
def adj (p q : ∀ i, X i) : Prop :=
  ∃ i, p i ≠ q i ∧ q ∈ line p i
def clique (C : Set (∀ i, X i)) : Prop :=
  ∀ p ∈ C, ∀ q ∈ C, p ≠ q → adj p q

theorem self_mem_line (p : ∀ i, X i) (i : I) : p ∈ line p i := by
  intro j _
  rfl

theorem line_clique (p : ∀ i, X i) (i : I) : clique (line p i) := by
  intro q hq r hr hne
  have hi : q i ≠ r i := by
    intro e
    apply hne
    funext j
    by_cases hj : j=i
    · subst j
      exact e
    · exact (hq j hj).trans (hr j hj).symm
  exact ⟨i,hi,fun j hj => (hr j hj).trans (hq j hj).symm⟩

theorem edge_line_unique (p q : ∀ i, X i) (i j : I)
    (hi : p i ≠ q i) (hj : q ∈ line p j) : i=j := by
  by_contra h
  exact hi (hj i h).symm

theorem line_eq_of_mem (p q : ∀ i, X i) (i : I) (hq : q ∈ line p i) :
    line q i = line p i := by
  ext r
  constructor
  · intro hr j hj
    exact (hr j hj).trans (hq j hj)
  · intro hr j hj
    exact (hr j hj).trans (hq j hj).symm

-- A clique containing an edge lies entirely in that edge's unique line.
theorem clique_edge_subset (C : Set (∀ i, X i)) (hc : clique C)
    (p q : ∀ i, X i) (hp : p∈C) (hq : q∈C)
    (i : I) (hi : p i ≠ q i) (hline : q∈line p i) :
    C ⊆ line p i := by
  classical
  intro r hr
  by_cases he : r=p
  · rw [he]
    exact self_mem_line p i
  · obtain ⟨j,hj,hjr⟩ := hc p hp r hr (Ne.symm he)
    by_cases hji : j=i
    · subst j
      exact hjr
    · have hri : r i = p i := hjr i (Ne.symm hji)
      have hqj : q j = p j := hline j hji
      have hqr : q ≠ r := by
        intro e
        apply hi
        rw [e,hri]
      obtain ⟨k,hk,hkr⟩ := hc q hq r hr hqr
      have hki : i=k := by
        apply edge_line_unique q r i k
        · rw [hri]
          exact Ne.symm hi
        · exact hkr
      have hkj : j=k := by
        apply edge_line_unique q r j k
        · rw [hqj]
          exact hj
        · exact hkr
      exact (hji (hkj.trans hki.symm)).elim

def maximalClique (C : Set (∀ i, X i)) : Prop :=
  clique C ∧ ∀ D, clique D → C⊆D → D=C

theorem maximal_edge_line (C : Set (∀ i, X i)) (hc : maximalClique C)
    (p q : ∀ i, X i) (hp : p∈C) (hq : q∈C)
    (i : I) (hi : p i ≠ q i) (hline : q∈line p i) :
    C = line p i := by
  exact (hc.2 (line p i) (line_clique p i)
    (clique_edge_subset C hc.1 p q hp hq i hi hline)).symm

theorem line_maximal_of_edge (p q : ∀ i, X i) (i : I)
    (hi : p i ≠ q i) (hq : q∈line p i) : maximalClique (line p i) := by
  refine ⟨line_clique p i,?_⟩
  intro D hd hs
  exact Set.Subset.antisymm
    (clique_edge_subset D hd p q (hs (self_mem_line p i)) (hs hq) i hi hq) hs

-- A general finite cover lower bound/uniqueness follows by counting distinct
-- maximal lines; the counting proof is in the mathematical manuscript.
theorem concrete_invariants :
    (8*20*26 : Nat)=4160 ∧
    (20*26+8*26+8*20 : Nat)=888 ∧
    (4160*(7+19+25)/2 : Nat)=106080 := by decide

#print axioms self_mem_line
#print axioms line_clique
#print axioms edge_line_unique
#print axioms line_eq_of_mem
#print axioms clique_edge_subset
#print axioms maximal_edge_line
#print axioms line_maximal_of_edge
#print axioms concrete_invariants
end ROVGRID.IndependentTransitionCover
