import Mathlib

/- ROVGRID_GeneticSelection | Theory-1 | 8c216eebbd6e45c819a6aa50a083764cad8fd5c2 | ROVGRID_GeneticSelection.lean | historical check 50680275161 -/
section
/-!
# ROVGRID — finite chemical-class selection audit

A reconstructed five-position combinatorial model. For a fixed reference
word, each position has one identity, one transition and two transversion
options. This is a mathematical model, not a biological mechanism.
The following counterexample excludes uniqueness under the stated
constraints alone. It does not exclude an additional, independently
derived selection rule.
-/

namespace ROVGRID.GeneticSelection

def orbits : List (Nat × Nat × Nat) :=
  (List.range 6).flatMap fun i =>
    (List.range (6-i)).map fun t => (i, t, 5-i-t)

def orbitWeight (o : Nat × Nat × Nat) : Nat :=
  Nat.choose 5 o.1 * Nat.choose (5-o.1) o.2.1 * 2^o.2.2

def weights : List Nat :=
  [32,80,80,40,10,1,80,160,120,40,5,80,120,60,10,40,40,10,10,5,1]

def weight (s : List Nat) : Nat := (s.map (fun i => weights[i]!)).sum

def valid (p : List (List Nat)) : Prop :=
  p.flatten.Nodup ∧ p.flatten.length = 21 ∧
  p.flatten.all (fun i => decide (i < 21)) = true ∧
  20 ∈ p.head! ∧ p.map weight = [136,160,208,520]

def partitionA : List (List Nat) :=
  [[10,12,14,20], [1,2], [0,4,5,7,19], [3,6,8,9,11,13,15,16,17,18]]

def partitionB : List (List Nat) :=
  [[10,12,17,20], [1,2], [0,4,5,7,19], [3,6,8,9,11,13,15,16,14,18]]

theorem weights_derived : orbits.map orbitWeight = weights := by decide

theorem total_weight : weights.sum = 1024 := by decide

theorem validA : valid partitionA := by
  unfold valid partitionA weight weights
  decide

theorem validB : valid partitionB := by
  unfold valid partitionB weight weights
  decide

theorem distinct_selection : partitionA.head!.toFinset ≠ partitionB.head!.toFinset := by decide

theorem orbit14_distinguishes :
    14 ∈ partitionA.head! ∧ 14 ∉ partitionB.head! := by decide

-- Actual sets of orbit indices, not list order, distinguish the witnesses.
theorem no_unique_selection :
    ¬ (∃! s : Finset Nat, ∃ p : List (List Nat), valid p ∧ p.head!.toFinset = s) := by
  rintro ⟨s, _, h⟩
  have ha : partitionA.head!.toFinset = s := h _ ⟨partitionA, validA, rfl⟩
  have hb : partitionB.head!.toFinset = s := h _ ⟨partitionB, validB, rfl⟩
  exact distinct_selection (ha.trans hb.symm)

-- In contrast, the three prescribed face areas determine positive edges.
theorem positive_box_unique (x y z : ℚ)
    (hx : 0 < x) (hxy : x*y = 160) (hxz : x*z = 208)
    (hyz : y*z = 520) : x = 8 ∧ y = 20 ∧ z = 26 := by
  have h : x*x*520 = 160*208 := by
    calc
      x*x*520 = (x*y)*(x*z) := by rw [← hyz]; ring
      _ = 160*208 := by rw [hxy, hxz]
  have hf : (x-8)*(x+8) = 0 := by nlinarith
  have hx8 : x = 8 := by
    rcases mul_eq_zero.mp hf with h1 | h2 <;> linarith
  rw [hx8] at hxy hxz
  exact ⟨hx8, by linarith, by linarith⟩

#print axioms weights_derived
#print axioms total_weight
#print axioms validA
#print axioms validB
#print axioms distinct_selection
#print axioms orbit14_distinguishes
#print axioms no_unique_selection
#print axioms positive_box_unique

end ROVGRID.GeneticSelection
end
