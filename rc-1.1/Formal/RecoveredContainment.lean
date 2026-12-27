import Std
/- Previously uncollected ROVGRID results recovered from mixed conversations.
   The four-corner expression is a stipulated discrete count, not a theorem
   about arbitrary physical cut shapes. -/
namespace ROVGRID.RecoveredContainment
open Lean.Grind

def full (n : Int) := (2*n)^2
def grown (n : Int) := (2*n+1)^2
def cut (n : Int) := 4*(n-1)

theorem growth_difference (n : Int) : grown n-cut n=full n+5 := by
  unfold grown cut full
  grind

theorem unique_retained_remainder (n t t' : Int) :
    grown n-cut n-t'=full n-t ↔ t'=t+5 := by
  rw [growth_difference]
  omega

theorem values : grown 16=1089 ∧ cut 16=60 ∧ full 16=1024 ∧
    grown 16-cut 16-141=full 16-136 ∧ full 16-136=888 := by decide

-- The factor 6 clears the denominators in the sum-of-squares formula.
theorem relative_growth (n : Int) (hn : 0<n) :
    6*n*(2*n+1)=n*(n+1)*(2*n+1) ↔ n=5 := by
  constructor
  · intro h
    have hz : n*(2*n+1)*(n-5)=0 := by grind
    rcases Int.mul_eq_zero.mp hz with hz | hz
    · rcases Int.mul_eq_zero.mp hz with hz | hz <;> omega
    · omega
  · intro h
    subst n
    decide

#print axioms unique_retained_remainder
#print axioms values
#print axioms relative_growth
end ROVGRID.RecoveredContainment
