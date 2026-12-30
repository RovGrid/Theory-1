import Lean
/-! Finite A3 relation reconstruction. The source alphabet has four labels
    for the representation; the compatibility test consumes only vectors.
    No claim that four labels follow from an unstructured unit. -/
namespace ROVGRID.WholeFromRelations
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 0

abbrev I := Fin 4
def unit (i k : I) : Int := if i = k then 1 else 0
def root (i j k : I) : Int := unit i k - unit j k

/-- Distinct nonzero directed roots sharing one endpoint. -/
def adjacent (i j a b : I) : Prop :=
  i ≠ j ∧ a ≠ b ∧ (i ≠ a ∨ j ≠ b) ∧ (i = a ∨ j = b)

/-- The input is two difference vectors, not their endpoint-incidence data. -/
def differenceIsRoot (i j a b : I) : Prop :=
  i ≠ j ∧ a ≠ b ∧
    ∃ p q : I, p ≠ q ∧ ∀ k : I,
      root i j k - root a b k = root p q k

theorem vector_endpoint_criterion :
    ∀ i j a b : I, differenceIsRoot i j a b ↔ adjacent i j a b := by
  unfold differenceIsRoot adjacent root unit
  decide +kernel

theorem clique_three_endpoint :
    ∀ i j a b c d : I,
      adjacent i j a b → adjacent i j c d → adjacent a b c d →
      (i = a ∧ a = c) ∨ (j = b ∧ b = d) := by
  unfold adjacent
  decide +kernel

theorem no_clique_four :
    ∀ i j a b c d e f : I,
      ¬ (adjacent i j a b ∧ adjacent i j c d ∧ adjacent i j e f ∧
         adjacent a b c d ∧ adjacent a b e f ∧ adjacent c d e f) := by
  unfold adjacent
  decide +kernel

theorem star_difference (i j anchor k : I) :
    root i anchor k - root j anchor k = root i j k := by
  unfold root
  omega

theorem reversed_star_difference (i j anchor k : I) :
    root anchor i k - root anchor j k = root j i k := by
  unfold root
  omega

theorem root_coordinates_unique :
    ∀ i j a b : I, i ≠ j → a ≠ b →
      (∀ k : I, root i j k = root a b k) → i = a ∧ j = b := by
  unfold root unit
  decide +kernel

theorem recover_anchor_difference (i anchor k : I) :
    root i anchor k = - root anchor i k := by
  unfold root
  omega

theorem source_size_from_count (n : Nat) (hn : 1 ≤ n)
    (h : n*(n-1)=12) : n=4 := by
  have hle : n ≤ 4 := by
    by_cases hh : n ≤ 4
    · exact hh
    · have h5 : 5 ≤ n := by omega
      have h4 : 4 ≤ n-1 := by omega
      have h20 : 5*4 ≤ n*(n-1) := Nat.mul_le_mul h5 h4
      omega
  have hcases : n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
  rcases hcases with h1|h2|h3|h4 <;> subst n <;> omega

#print axioms vector_endpoint_criterion
#print axioms clique_three_endpoint
#print axioms no_clique_four
#print axioms star_difference
#print axioms reversed_star_difference
#print axioms root_coordinates_unique
#print axioms recover_anchor_difference
#print axioms source_size_from_count
end ROVGRID.WholeFromRelations
