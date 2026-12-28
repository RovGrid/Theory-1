import ReversibleCreationSelection
namespace Lite
open RovGrid.ReversibleCreationSelection
def MinCost (k t : Nat) :=
  (∃ p q, Walk 0 k p ∧ Walk k 0 q ∧ p+q=t) ∧
  ∀ s, (∃ p q, Walk 0 k p ∧ Walk k 0 q ∧ p+q=s) → t≤s
theorem forced (k t : Nat) (h : MinCost k t) : t = cost k := by
  apply Nat.le_antisymm
  · apply h.2
    exact ⟨k,k,create_walk k,restore_walk k,by unfold cost; omega⟩
  · exact min_cycle_cost k t h.1
theorem existsMin (k : Nat) : MinCost k (cost k) := by
  exact ⟨⟨k,k,create_walk k,restore_walk k,by unfold cost; omega⟩,min_cycle_cost k⟩
theorem fromWalks (a b : Nat) (ha : MinCost 1 a) (hb : MinCost (1+1) b) :
    UniquePeak (weighted a b) 2 := by
  rw [forced _ _ ha,forced _ _ hb]
  exact reversible_creation_selects_three
theorem commonOverhead (a b t : Nat) (ha : MinCost 1 a) (hb : MinCost 2 b) :
    UniquePeak (weighted (a+t) (b+t)) 2 := by
  rw [forced _ _ ha,forced _ _ hb,unit_cost,pair_cost]
  exact weighted_peak_three _ _ (by omega) (by omega)
theorem shortcut (a b : Nat) (ha : 0<a) (hb : b≤a) :
    ¬ UniquePeak (weighted a b) 2 := by
  rw [peak_three_iff a b ha]; omega
#print axioms forced
#print axioms existsMin
#print axioms fromWalks
#print axioms commonOverhead
#print axioms shortcut
end Lite

namespace Lite
open RovGrid.ReversibleCreationSelection
def score : Nat → Nat → Nat
  | 0, _ => 0
  | r+1,n => score r n + 2*(cost (r+1)*rankCount (n+1) (r+1))
theorem vanishes (d k : Nat) (h : d < k) : rankCount d k = 0 := by
  induction d generalizing k with
  | zero => cases k with
    | zero => omega
    | succ => rfl
  | succ d ih =>
    cases k with
    | zero => omega
    | succ j => rw [rankCount, ih (j+1) (by omega), ih j (by omega)]
theorem stable (n r : Nat) (h : n+1 ≤ r) : score r n = score (n+1) n := by
  induction r with
  | zero => omega
  | succ k ih =>
    by_cases he : n+1 = k+1
    · rw [he]
    rw [score, vanishes (n+1) (k+1) (by omega), ih (by omega)]
    simp
theorem rank_selection (r : Nat) : UniquePeak (score r) 2 ↔ r = 2 := by
  constructor
  · intro h
    have h1 := h 1 (by decide)
    have h3 := h 3 (by decide)
    match r with
    | 0 => exact False.elim ((by decide : ¬ Better (score 0) 2 1) h1)
    | 1 => exact False.elim ((by decide : ¬ Better (score 1) 2 1) h1)
    | 2 => rfl
    | 3 => exact False.elim ((by decide : ¬ Better (score 3) 2 3) h3)
    | k+4 =>
      unfold Better at h3
      rw [stable 2 (k+4) (by omega), stable 3 (k+4) (by omega)] at h3
      exact False.elim ((by decide : ¬ (score 4 3 * 2^2 < score 3 2 * 2^3)) h3)
  · rintro rfl
    have eq : score 2 = weighted 2 4 := by
      funext n
      rw [weighted_from_counts, Nat.mul_add 2]
      simp [score, cost]
    rw [eq]
    exact reversible_creation_selects_three
#print axioms rank_selection
end Lite

namespace Lite
open RovGrid.ReversibleCreationSelection
-- n = d - 1. Count for a single closed tour through ranks 1 and 2.
def tour (n : Nat) := (n+1)*n+2
theorem tour_bound (n : Nat) :
    tour n ≤ 2^(n+1) ∧ (tour n = 2^(n+1) ↔ n ≤ 2) := by
  have aux : ∀ k : Nat, tour (k+3) < 2^(k+3+1) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.pow_succ 2 (k+3+1)]
      unfold tour at *
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at *
      omega
  match n with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | k+3 => have := aux k; omega
#print axioms tour_bound
end Lite

namespace Lite
open RovGrid.ReversibleCreationSelection
def blend (a b n : Nat) := a * weighted 2 4 n + b * tour n
theorem policy (a b : Nat) : UniquePeak (blend a b) 2 ↔ 0 < a := by
  constructor
  · intro h
    have ht := h 1 (by decide)
    apply Nat.pos_of_ne_zero
    intro hz
    have : a = 0 := by omega
    subst a
    change (0 * 16 + b * 4) * 4 < (0 * 36 + b * 8) * 2 at ht
    omega
  · intro ha y hy
    have hw := reversible_creation_selects_three y hy
    have ht : tour y * 2^2 ≤ tour 2 * 2^y := by
      have g := (tour_bound y).1
      rw [Nat.pow_succ] at g
      change tour y * 4 ≤ 8 * 2^y
      omega
    unfold Better blend
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hw ha) (Nat.mul_le_mul_left b ht)
#print axioms policy
end Lite
