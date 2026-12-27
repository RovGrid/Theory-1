import Mathlib

/-! Dated candidate: finite distance closure, not a physical claim.
   Fin 3 encodes -1,0,+1 by 0,1,2. The budget is at most k
   for each of the two successive transitions, not exactly k. -/
namespace ROVGRID.DynamicCuboidClosure
set_option maxHeartbeats 0
set_option maxRecDepth 10000

abbrev Point := Fin 3 × Fin 3 × Fin 3

def active (p : Point) : Nat :=
  (if p.1 = 1 then 0 else 1) +
  (if p.2.1 = 1 then 0 else 1) +
  (if p.2.2 = 1 then 0 else 1)

def gap (u v : Fin 3) : Nat := (u.val - v.val) + (v.val - u.val)

def distance (p q : Point) : Nat :=
  gap p.1 q.1 + gap p.2.1 q.2.1 + gap p.2.2 q.2.2

def skeleton (r : Nat) : Finset Point :=
  Finset.univ.filter (fun p => 3-r ≤ active p)

def complete (k : Nat) : Prop :=
  ∀ p q r : Point, p ∈ skeleton 0 → q ∈ skeleton 1 → r ∈ skeleton 2 →
    distance p q ≤ k ∧ distance q r ≤ k

theorem skeleton_counts :
    (skeleton 0).card = 8 ∧ (skeleton 1).card = 20 ∧
    (skeleton 2).card = 26 := by decide +kernel

theorem diameter_bound : ∀ p q : Point, distance p q ≤ 6 := by
  decide +kernel

theorem opposite_witness :
    (0,0,0) ∈ skeleton 0 ∧ (2,2,2) ∈ skeleton 1 ∧
    (2,2,2) ∈ skeleton 2 ∧ distance (0,0,0) (2,2,2) = 6 := by
  decide +kernel

theorem full_distance_budget (k : Nat) : complete k ↔ 6 ≤ k := by
  constructor
  · intro h
    obtain ⟨hp,hq,hr,hd⟩ := opposite_witness
    have e := (h (0,0,0) (2,2,2) (2,2,2) hp hq hr).1
    rw [hd] at e
    exact e
  · intro hk p q r _ _ _
    exact ⟨le_trans (diameter_bound p q) hk, le_trans (diameter_bound q r) hk⟩

theorem complete_address_counts :
    (skeleton 0).card * (skeleton 1).card * (skeleton 2).card = 4160 ∧
    (skeleton 0).card * (skeleton 1).card +
      (skeleton 0).card * (skeleton 2).card +
      (skeleton 1).card * (skeleton 2).card = 888 := by
  obtain ⟨h0,h1,h2⟩ := skeleton_counts
  rw [h0,h1,h2]
  decide

#print axioms skeleton_counts
#print axioms diameter_bound
#print axioms opposite_witness
#print axioms full_distance_budget
#print axioms complete_address_counts
end ROVGRID.DynamicCuboidClosure
