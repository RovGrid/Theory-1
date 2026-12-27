import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic

namespace ROVGRID.FiniteDynamics

-- A finite reversible update is a permutation; all states return.
theorem globalPeriod {α : Type*} [Finite α] (f : Equiv.Perm α) :
    ∃ n : Nat, 0 < n ∧ ∀ x : α, (f^n) x = x := by
  classical
  exact ⟨orderOf f, orderOf_pos f, fun x => by rw [pow_orderOf_eq_one]; rfl⟩

-- Infinite reversible and computable update, not periodic.
theorem translationIterate (n : Nat) (x : Int) :
    (fun t : Int => t+1)^[n] x = x + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp [ih, Nat.cast_succ]
    omega

theorem translationNeverReturns (n : Nat) (hn : 0 < n) (x : Int) :
    (fun t : Int => t+1)^[n] x ≠ x := by
  rw [translationIterate]
  omega

end ROVGRID.FiniteDynamics
