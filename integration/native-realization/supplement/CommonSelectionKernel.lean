import NativeScalarKernel
import SourceFirst
import Proofs

namespace ROVGRID.NativeCompression
open Lean.Grind

section Algebra
variable {K : Type} [CommRing K]
theorem old_gap_factor (a : K) :
    ROVGRID.Review.gap a=psi a*ROVGRID.Review.f a := by
  rw [ROVGRID.Review.factor]
  unfold psi triple pair source
  grind

theorem old_star_factor (a : K) :
    ROVGRID.Review.C (a+1)-2*(a+1)^3-2*(ROVGRID.Review.S a-1)
      = psi a*((a+1)*(a+4)) := by
  rw [ROVGRID.Review.starFactor]
  unfold psi triple pair source
  grind
end Algebra

section Ordered
variable {F : Type} [Field F] [IsCharP F 0] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

-- Alternate proofs of the original two generic selection statements.
theorem review_selected_reconstructed (a : F) (h : 0<a) :
    ROVGRID.Review.gap a=0 ↔ a=3 := by
  have q := ROVGRID.Review.boundIdentity a
  have u : 0 ≤ (10*a-1)^2 := OrderedRing.sq_nonneg
  have v : 0 < a^3 := by
    rw [show a^3=a*a*a by grind]
    exact OrderedRing.mul_pos (OrderedRing.mul_pos h h) h
  have nf : ROVGRID.Review.f a ≠ 0 := by grind
  have aux := select a h
  unfold triple pair source at aux
  rw [old_gap_factor]
  grind

theorem review_star_reconstructed (a : F) (h : 0<a) :
    ROVGRID.Review.C (a+1)=2*(a+1)^3+2*(ROVGRID.Review.S a-1) ↔ a=3 := by
  have hz := old_star_factor a
  have aux := select a h
  unfold triple pair source at aux
  have n1 : a+1 ≠ 0 := by grind
  have n4 : a+4 ≠ 0 := by grind
  grind

end Ordered

theorem original_unit_eq : (source : Int)=ROVGRID.SourceFirst.oneI := by decide
theorem original_pair_eq : (pair : Int)=ROVGRID.SourceFirst.twoI := by decide
theorem original_triple_eq : (triple : Int)=ROVGRID.SourceFirst.threeI := by decide
theorem original_psi_eq (x : Int) : psi x=ROVGRID.SourceFirst.psi x := by
  unfold psi ROVGRID.SourceFirst.psi
  rw [original_triple_eq]

theorem source_first_selection_reconstructed (x : Int) (hx : 0<x) :
    ROVGRID.SourceFirst.psi x=0 ↔ x=ROVGRID.SourceFirst.threeI := by
  rw [← original_psi_eq, ← original_triple_eq]
  exact select_of_cancellation x (by omega) (fun a b h => Int.mul_eq_zero.mp h)

theorem source_first_pair_reconstructed (x R : Int)
    (h : ROVGRID.SourceFirst.twoI*R=x*(x-ROVGRID.SourceFirst.oneI)) :
    ROVGRID.SourceFirst.twoI*(R-x)=ROVGRID.SourceFirst.psi x := by
  rw [← original_pair_eq, ← original_unit_eq] at h
  rw [← original_pair_eq, ← original_psi_eq]
  have hh := unit_pair x
  grind

theorem source_first_stabilizer_reconstructed (d : Int) :
    (d-ROVGRID.SourceFirst.oneI)*(d-ROVGRID.SourceFirst.twoI)-ROVGRID.SourceFirst.twoI
      = ROVGRID.SourceFirst.psi d := by
  rw [← original_pair_eq, ← original_unit_eq, ← original_psi_eq]
  exact stabilizer_gap d

theorem source_first_shell_reconstructed (A : Int) :
    ROVGRID.SourceFirst.squarePlus A-ROVGRID.SourceFirst.shell A=ROVGRID.SourceFirst.psi A := by
  unfold ROVGRID.SourceFirst.squarePlus ROVGRID.SourceFirst.shell
  rw [← original_psi_eq, ← original_pair_eq, ← original_unit_eq]
  have h := shell_square A
  unfold quad at h
  grind

theorem source_first_shell_select_reconstructed (A : Int) (hA : A>0) :
    ROVGRID.SourceFirst.shell A=ROVGRID.SourceFirst.squarePlus A ↔ A=ROVGRID.SourceFirst.threeI := by
  have h := source_first_shell_reconstructed A
  have hs := source_first_selection_reconstructed A hA
  omega

theorem source_first_joint_reconstructed (A d : Int) (ha : 0<A) (hd : 0<d)
    (hA : ROVGRID.SourceFirst.psi A=0) (hD : ROVGRID.SourceFirst.psi d=0) :
    A=ROVGRID.SourceFirst.threeI ∧ d=ROVGRID.SourceFirst.threeI :=
  ⟨(source_first_selection_reconstructed A ha).mp hA,
    (source_first_selection_reconstructed d hd).mp hD⟩

theorem zero_countermodel : psi (0 : Int)=0 ∧ (0:Int)≠triple := by decide
theorem coefficient_countermodel :
    (0:Int)*psi 4=0 ∧ (4:Int)≠triple := by decide
theorem unbalanced_countermodel : psi (4:Int)≠0 := by decide

end ROVGRID.NativeCompression
