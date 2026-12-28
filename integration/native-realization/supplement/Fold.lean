import Lean
namespace Circle
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000
def proper (n : Nat) :=
  ((List.range n).filter (fun d => decide (d>0 ∧ n%d=0))).sum
theorem perfect : proper 496 = 496 := by decide +kernel
theorem neighboring : proper 120 ≠ 120 ∧ proper 528 ≠ 528 := by decide +kernel
def fold (i : Nat) := i % 16
def key (i j : Nat) := (min (fold i) (fold j), max (fold i) (fold j))
theorem diameter (i j : Nat) (h : i<j) (b : j<32) :
    (key i j).1 = (key i j).2 ↔ j=i+16 := by
  simp only [key,fold,Nat.min_def,Nat.max_def]
  split <;> omega
theorem account (m : Int) :
    (2*m)*(2*m-1) = 2*m + 4*m*(m-1) ∧
    (2*m)^2 - (m + m*(m-1)/2) = 3*m + 7*(m*(m-1)/2) := by
  have h : m*(m-1)%2=0 := by
    rw [Int.mul_emod,Int.sub_emod]
    have t : m%2=0 ∨ m%2=1 := by omega
    rcases t with t|t <;> rw [t] <;> decide
  have e : (2*m)^2 = 4*(m*(m-1))+4*m := by grind
  constructor
  · grind
  · omega
#print axioms perfect
#print axioms neighboring
#print axioms diameter
#print axioms account
end Circle
