import NecessityAudit

/-! Source capacity selection. The register uses the existing geometric
addresses and the existing Boolean alphabet. Numeric polynomial estimates
are a proof/readout layer, not the source state definition. -/
namespace ROVGRID.SourceCapacity
open NecessityAudit

abbrev Register (r : Nat) := Fin (Axis.indices r).length → Bool

theorem address_length_source (r : Nat) :
    (Axis.indices r).length = SourceFirst.AAA*r+SourceFirst.unit := by
  simp [Axis.indices, SourceFirst.AAA, SourceFirst.pair, SourceFirst.unit]

theorem capacity_source (r : Nat) :
    Axis.capacity r = SourceFirst.pair ^ (Axis.indices r).length := rfl

theorem register_count (r : Nat) :
    Fintype.card (Register r) = Axis.capacity r := by
  simp [Register, Axis.capacity, Fintype.card_fun]

-- Arithmetic translation of the address extension, valid at every radius.
theorem capacity_step (r : Nat) :
    Axis.capacity (r+1) = 8 * Axis.capacity r := by
  simp only [Axis.capacity, Axis.indices, List.length_range]
  rw [show 3*(r+1)+1 = (3*r+1)+3 by omega, pow_add]
  ring

theorem polynomial_step (r : Nat) (hr : 1 ≤ r) :
    (r+2)^5 < 8*(r+1)^5 := by
  have hb : 2*(r+2) ≤ 3*(r+1) := by omega
  have hp : (2*(r+2))^5 ≤ (3*(r+1))^5 := by gcongr
  have hpos : 0 < (r+1)^5 := by positivity
  have h : 32*(r+2)^5 < 32*(8*(r+1)^5) := by
    calc
      32*(r+2)^5 = (2*(r+2))^5 := by ring
      _ ≤ (3*(r+1))^5 := hp
      _ = 243*(r+1)^5 := by ring
      _ < 32*(8*(r+1)^5) := by omega
  omega

theorem strict_tail (n : Nat) :
    (n+4+1)^5 < Axis.capacity (n+4) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hstep := polynomial_step (n+4) (by omega)
    have hmul : 8*(n+4+1)^5 < 8*Axis.capacity (n+4) := by omega
    have h := lt_trans hstep hmul
    rw [← capacity_step] at h
    change (n+1+4+1)^5 < Axis.capacity (n+1+4)
    rw [show n+1+4 = (n+4)+1 by omega]
    exact h

-- No positivity assumption is needed in this independent balance test.
theorem capacity_balance_nat (r : Nat) :
    (r+1)^5 = Axis.capacity r ↔ Orbit.one (r : Int) := by
  rw [Orbit.singleOrbit, show (r : Int) = 3 ↔ r = 3 by omega]
  constructor
  · intro h
    by_cases h4 : 4 ≤ r
    · have ht := strict_tail (r-4)
      rw [show r-4+4 = r by omega] at ht
      omega
    · have he : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
      rcases he with e|e|e|e <;> subst r <;> revert h <;> decide
  · rintro rfl
    decide

-- Back to the actual original Review definition; no new polynomial is named
-- as a physical primitive.
theorem capacity_review_iff (r : Nat) :
    Review.P ((r : Int)+SourceFirst.oneI) = (Axis.capacity r : Int) ↔
      Orbit.one (r : Int) := by
  change ((r : Int)+1)^5 = (Axis.capacity r : Int) ↔ _
  constructor
  · intro h
    apply (capacity_balance_nat r).mp
    exact_mod_cast h
  · intro h
    have hn := (capacity_balance_nat r).mpr h
    exact_mod_cast hn

-- The actual cardinality of the source register gives the same criterion.
theorem register_review_iff (r : Nat) :
    Review.P ((r : Int)+SourceFirst.oneI) = (Fintype.card (Register r) : Int) ↔
      Orbit.one (r : Int) := by
  rw [register_count]
  exact capacity_review_iff r

-- Combining the balances removes the exceptional zero-radius solution.
theorem joint_necessity (r : Nat) :
    (Review.gap (r : Int) = 0 ∧
      Review.P ((r : Int)+SourceFirst.oneI) = (Axis.capacity r : Int)) ↔
      Orbit.one (r : Int) := by
  rw [capacity_review_iff]
  exact ⟨fun h => h.2, fun h => ⟨(gap_orbit_all r).2 (Or.inr h),h⟩⟩

-- The unique source radius is realized by the unit-built name, not choose.
theorem radius_unique (r : Nat) :
    Orbit.one (r : Int) ↔ r = SourceFirst.AAA := by
  constructor
  · exact source_radius_unique r
  · rintro rfl
    exact source_radius_realized

theorem register_balance_unique (r : Nat) :
    Review.P ((r : Int)+SourceFirst.oneI) = (Fintype.card (Register r) : Int) ↔
      r = SourceFirst.AAA :=
  (register_review_iff r).trans (radius_unique r)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem selected_readout (r : Nat) (h : Orbit.one (r : Int)) :
    Review.P ((r : Int)+SourceFirst.oneI) = (Axis.capacity r : Int) ∧
    Review.C ((r : Int)+SourceFirst.oneI) = SourceFirst.twoI * (Axis.Q : Int) ∧
    Review.D (r : Int) = SourceFirst.twoI * (Axis.R r : Int) := by
  refine ⟨(capacity_review_iff r).2 h, ?_⟩
  rw [source_radius_unique r h]
  decide +kernel

theorem zero_rejected :
    Review.gap (0 : Int) = 0 ∧
    Review.P SourceFirst.oneI ≠ (Axis.capacity 0 : Int) := by
  decide +kernel

#print axioms address_length_source
#print axioms capacity_source
#print axioms register_count
#print axioms capacity_step
#print axioms polynomial_step
#print axioms strict_tail
#print axioms capacity_balance_nat
#print axioms capacity_review_iff
#print axioms register_review_iff
#print axioms joint_necessity
#print axioms radius_unique
#print axioms register_balance_unique
#print axioms selected_readout
#print axioms zero_rejected
end ROVGRID.SourceCapacity
