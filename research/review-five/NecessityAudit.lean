import Mathlib
import FiveLaws
import SourceFirst
import HexOverlap

/-! Audit only. No source definition, original theorem, or release scope changed.
SourceFirst names are the unit-derived vocabulary; arithmetic identities below
are explicit translations, not additional source axioms. -/
namespace ROVGRID.NecessityAudit

theorem source_radius_realized : Orbit.one (SourceFirst.AAA : Int) :=
  (Orbit.singleOrbit _).mpr (by decide)

theorem source_radius_unique (r : Nat) (h : Orbit.one (r : Int)) :
    r = SourceFirst.AAA := by
  have e := (Orbit.singleOrbit _).mp h
  have u := SourceFirst.unit_values.2.2
  omega

-- Uniform translation, not just agreement at the selected radius.
theorem review_H_all (r : Nat) :
    Review.H (r : Int) = (Five.H r : Int) := by
  rw [(Five.layers r).1]
  push_cast
  unfold Review.H
  ring

theorem review_S_all (r : Nat) :
    Review.S (r : Int) = (Five.S r : Int) := by
  unfold Review.S
  rw [review_H_all]
  have h := (Five.growth r).2.1
  omega

theorem five_hex_rows_all (r : Nat) :
    Five.H r = 2 * HexOverlap.sideRows r r + (2*r+1) := by
  rw [HexOverlap.hex_rows_count, (Five.layers r).1]
  unfold HexOverlap.hexCount
  omega

-- Same defect in Review and the unit-derived SourceFirst namespace.
theorem gap_source_factor (a : Int) :
    Review.gap a = SourceFirst.psi a * Review.f a := by
  simpa [SourceFirst.psi, SourceFirst.threeI, SourceFirst.AAA,
    SourceFirst.pair, SourceFirst.unit] using (Review.factor a)

-- Stronger sign information on the entire nonnegative integer domain.
theorem review_factor_positive (r : Nat) : 0 < Review.f (r : Int) := by
  have h := Review.boundIdentity (r : Int)
  have hcube : 0 ≤ (r : Int)^3 := by positivity
  have hsq : 0 ≤ (10*(r : Int)-1)^2 := sq_nonneg _
  nlinarith

theorem gap_zero_iff_defect (r : Nat) :
    Review.gap (r : Int) = 0 ↔ SourceFirst.psi (r : Int) = 0 := by
  rw [gap_source_factor]
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with hpsi | hf
    · exact hpsi
    · exact False.elim ((ne_of_gt (review_factor_positive r)) hf)
  · intro h
    rw [h, zero_mul]

theorem gap_orbit_positive (r : Nat) (hr : 0 < r) :
    Review.gap (r : Int) = 0 ↔ Orbit.one (r : Int) := by
  rw [gap_zero_iff_defect, SourceFirst.source_selection (r : Int) (by omega),
    Orbit.singleOrbit] <;> rfl

-- No hidden positivity premise: characterize the excluded boundary as well.
theorem gap_orbit_all (r : Nat) :
    Review.gap (r : Int) = 0 ↔ r = 0 ∨ Orbit.one (r : Int) := by
  by_cases h : r = 0
  · subst r
    have e : Review.gap (0 : Int) = 0 := by decide
    simp [e]
  · have hp : 0 < r := by omega
    rw [gap_orbit_positive r hp]
    simp [h]

theorem review_shell_all (r : Nat) :
    Review.H (r : Int) = SourceFirst.shell (r : Int) := by
  unfold Review.H SourceFirst.shell SourceFirst.oneI SourceFirst.unit
  rfl

theorem gap_iff_shell_balance (r : Nat) :
    Review.gap (r : Int) = 0 ↔
      SourceFirst.squarePlus (r : Int) = (Five.H r : Int) := by
  rw [gap_zero_iff_defect, ← review_H_all, review_shell_all]
  have h := SourceFirst.shell_square_difference (r : Int)
  omega

theorem orbit_iff_shell_balance (r : Nat) (hr : 0 < r) :
    Orbit.one (r : Int) ↔
      SourceFirst.squarePlus (r : Int) = (Five.H r : Int) :=
  (gap_orbit_positive r hr).symm.trans (gap_iff_shell_balance r)

-- The same source radius gives both readouts. No assumption a = 3.
theorem source_readout (r : Nat) (h : Orbit.one (r : Int)) :
    Five.H r = 37 ∧ Five.S r = 73 ∧ Five.H r * Five.S r = 2701 ∧
    Review.H (r : Int) = 37 ∧ Review.S (r : Int) = 73 := by
  have t := ((Five.growth r).2.2 h).2.2
  refine ⟨t.1, t.2.1, t.2.2, ?_, ?_⟩
  · rw [review_H_all, t.1] <;> rfl
  · rw [review_S_all, t.2.1] <;> rfl

theorem five_definitional_readout :
    Five.H SourceFirst.AAA = 37 ∧ Five.S SourceFirst.AAA = 73 := by
  decide +kernel

theorem zero_boundary :
    Review.gap (0 : Int) = 0 ∧ ¬ Orbit.one 0 := by
  refine ⟨by decide, ?_⟩
  intro h
  have e := (Orbit.singleOrbit 0).mp h
  omega

-- Exact original ordered-field statements, independently replayed.
section
open Lean.Grind
variable {F : Type} [Lean.Grind.Field F] [Lean.Grind.IsCharP F 0] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
theorem selected_exact (a : F) (h : 0 < a) :
    Review.gap a = 0 ↔ a = 3 := Review.selected a h

theorem reconstruction_exact (a : F) (ha : 0 < a) (h : Review.gap a = 0) :
    Review.H a=37 ∧ Review.S a=73 ∧ Review.H a*Review.S a=2701 ∧
    Review.P (a+1)=1024 ∧ Review.C (a+1)=2*136 ∧ Review.D a=2*888 ∧
    Review.D a=2*24*Review.H a := Review.reconstruction a ha h
end

#print axioms ROVGRID.Review.factor
#print axioms ROVGRID.Review.boundIdentity
#print axioms ROVGRID.Review.selected
#print axioms ROVGRID.Review.reconstruction
#print axioms ROVGRID.Orbit.singleOrbit
#print axioms ROVGRID.Five.layers
#print axioms ROVGRID.Five.growth
#print axioms ROVGRID.Laws.selection
#print axioms ROVGRID.Laws.compatibility
#print axioms ROVGRID.Laws.closure
#print axioms source_radius_realized
#print axioms source_radius_unique
#print axioms review_H_all
#print axioms review_S_all
#print axioms five_hex_rows_all
#print axioms gap_source_factor
#print axioms review_factor_positive
#print axioms gap_zero_iff_defect
#print axioms gap_orbit_positive
#print axioms gap_orbit_all
#print axioms review_shell_all
#print axioms gap_iff_shell_balance
#print axioms orbit_iff_shell_balance
#print axioms source_readout
#print axioms five_definitional_readout
#print axioms zero_boundary
#print axioms selected_exact
#print axioms reconstruction_exact
end ROVGRID.NecessityAudit
