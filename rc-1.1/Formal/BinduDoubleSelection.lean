import Mathlib

/- Source: rovgrid_inputs/BinduDoubleSelection.lean -/
section
namespace ROVGRID.BinduDoubleSelection

-- Normalized coordinates relative to two consecutive radial vectors.
def fold (u v : ℝ) : ℝ × ℝ := (1 - v, 1 - u)

theorem reflection_coordinate (u v x y : ℝ) :
    (1-u-v)*(x+y)+u*x+v*y = (1-v)*x+(1-u)*y := by
  ring

theorem fold_involution (u v : ℝ) :
    fold (fold u v).1 (fold u v).2 = (u,v) := by
  apply Prod.ext
  · simp only [fold]
    ring
  · simp only [fold]
    ring

theorem reflected_strict_interior (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u+v < 1) :
    0 < (fold u v).1 ∧ 0 < (fold u v).2 ∧
      1 < (fold u v).1 + (fold u v).2 := by
  simp only [fold]
  exact ⟨by linarith, by linarith, by linarith⟩

-- Counting formulas derived by the geometric sector partition.
-- This file verifies their algebraic consequences, not the planar
-- embedding or the finite-set cardinality lemmas themselves.
def f1 (N r : ℚ) := N*r
def f2 (N r : ℚ) := N*(r-1)*(r-2)/2
def f3 (N r : ℚ) := N*(r-1)
def H (N r : ℚ) := 1+N*r*(r+1)/2
def S (N r : ℚ) := 2*H N r-1

theorem target_count (N r : ℚ) :
    f1 N r+f2 N r+f3 N r+1 = H N r := by
  unfold f1 f2 f3 H
  ring

theorem source_count (N r : ℚ) :
    f1 N r+2*f2 N r+3*f3 N r+(N+1) = S N r := by
  unfold f1 f2 f3 S H
  ring

theorem folding_cancellation (N r : ℚ) :
    2*(f2 N r-N) = N*r*(r-3) := by
  unfold f2
  ring

theorem equal_areas_iff (N t : ℝ) (ht : 0 < t) :
    (N/2-1)*t = 2*t ↔ N=6 := by
  constructor
  · intro h
    have hz : (N-6)*t=0 := by nlinarith only [h]
    rcases mul_eq_zero.mp hz with hz | hz
    · linarith
    · exact False.elim ((ne_of_gt ht) hz)
  · intro h
    subst N
    ring

-- Four nonempty multiplicity classes and equality with the complete
-- layer-size multiset imply equality of the numbers of classes.
-- The finite-set/multiset bridge is a separate formalization obligation.
theorem joint_selection (N r : ℤ) :
    ((∃ m : ℤ, N=2*m ∧ m-1=2) ∧ r+1=4) ↔
      (N=6 ∧ r=3) := by
  constructor
  · rintro ⟨⟨m,hm,ha⟩,hr⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨hN,hr⟩
    exact ⟨⟨3,by omega,by norm_num⟩,by omega⟩

theorem depth_three (N : ℚ) :
    f1 N 3 = 3*N ∧ f2 N 3 = N ∧ f3 N 3 = 2*N := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [f1,f2,f3] <;> ring

theorem reconstruction : H 6 3 = 37 ∧ S 6 3 = 73 := by
  norm_num [H,S]

#print axioms reflection_coordinate
#print axioms fold_involution
#print axioms reflected_strict_interior
#print axioms target_count
#print axioms source_count
#print axioms folding_cancellation
#print axioms equal_areas_iff
#print axioms joint_selection
#print axioms depth_three
#print axioms reconstruction

end ROVGRID.BinduDoubleSelection
end
