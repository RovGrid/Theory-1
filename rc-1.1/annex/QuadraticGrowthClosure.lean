import Mathlib.Tactic
import GeneralTorus

namespace ROVGRID.QuadraticGrowthClosure

def unit : Nat := 1
def pair : Nat := unit + unit
def triple : Nat := pair + unit

def growth : Nat → Nat
  | 0 => unit - unit
  | 1 => unit
  | n+2 => growth (n+1) + growth n

theorem growth_step (n : Nat) :
    growth (n+2) = growth (n+1) + growth n := rfl

theorem growth_nondecreasing (n : Nat) : growth n ≤ growth (n+1) := by
  cases n with
  | zero => decide
  | succ n =>
    change growth (n+1) ≤ growth (n+2)
    rw [growth_step]
    omega

theorem growth_double (n : Nat) : 2 * growth n ≤ growth (n+2) := by
  rw [growth_step]
  have h := growth_nondecreasing n
  omega

theorem square_step (k : Nat) (hk : 6 ≤ k) :
    (2*(k+1))^2 < 2*(2*k)^2 := by
  have h := Nat.mul_le_mul_right k hk
  nlinarith

theorem strict_after (j : Nat) :
    (2*(7+j))^2 < growth (2*(7+j)) := by
  induction j with
  | zero => decide
  | succ j ih =>
    change (2*(7+j+1))^2 < growth (2*(7+j+1))
    have hs := square_step (7+j) (by omega)
    have hd := growth_double (2*(7+j))
    have e : 2*(7+j+1) = 2*(7+j)+2 := by omega
    rw [← e] at hd
    have hm : 2*(2*(7+j))^2 < 2*growth (2*(7+j)) := by omega
    exact lt_of_lt_of_le (lt_trans hs hm) hd

theorem small_control :
    ∀ k : Fin 7, 0 < k.val →
      growth (2*k.val) = (2*k.val)^2 → k.val = 6 := by decide +kernel

theorem unique_positive_selection (k : Nat) (hk : 0 < k) :
    growth (2*k) = (2*k)^2 ↔ k = 6 := by
  constructor
  · intro he
    by_cases hb : k ≤ 6
    · exact small_control ⟨k, by omega⟩ hk he
    · let j := k-7
      have e : k=7+j := by dsimp [j]; omega
      rw [e] at he
      have hs := strict_after j
      omega
  · rintro rfl
    decide

-- Zero is excluded from positive uniqueness, not silently removed.
theorem zero_control : growth 0 = (0:Nat)^2 := by decide

def ratio (k : Nat) : Nat := growth (2*k) / growth k
def p (h : Nat) : Nat := pair*h+unit
def qt (h : Nat) : Nat := pair^2*h+unit
def period (h : Nat) : Nat := p h * qt h

theorem selected_parameters (k : Nat) (hk : 0 < k)
    (hs : growth (2*k) = (2*k)^2) :
    k=pair*triple ∧ growth k=8 ∧ growth (2*k)=144 ∧
    growth (2*k)=growth k * ratio k ∧ ratio k=18 ∧
    p (ratio k)=37 ∧ qt (ratio k)=73 ∧ period (ratio k)=2701 := by
  have e := (unique_positive_selection k hk).mp hs
  subst k
  decide

-- Reuse the already formalized torus inverse and return laws; no duplicate dynamics.
theorem selected_inverse (k : Nat) (hk : 0 < k)
    (hs : growth (2*k) = (2*k)^2) (n : Int) :
    ROVGRID.GeneralTorus.recover (Int.ofNat (ratio k))
      (ROVGRID.GeneralTorus.phase (Int.ofNat (ratio k)) n).1
      (ROVGRID.GeneralTorus.phase (Int.ofNat (ratio k)) n).2 = n % 2701 := by
  have e := (unique_positive_selection k hk).mp hs
  subst k
  change ROVGRID.GeneralTorus.recover 18
    (ROVGRID.GeneralTorus.phase 18 n).1
    (ROVGRID.GeneralTorus.phase 18 n).2 = n % 2701
  exact ROVGRID.GeneralTorus.general_forward_inverse 18 n

theorem selected_return (k : Nat) (hk : 0 < k)
    (hs : growth (2*k) = (2*k)^2) (n : Int) :
    ROVGRID.GeneralTorus.phase (Int.ofNat (ratio k)) n = (0,0) ↔
      n % 2701 = 0 := by
  have e := (unique_positive_selection k hk).mp hs
  subst k
  change ROVGRID.GeneralTorus.phase 18 n = (0,0) ↔ n % 2701 = 0
  exact ROVGRID.GeneralTorus.general_first_return 18 n (by decide)

#print axioms selected_inverse
#print axioms selected_return
#print axioms growth_step
#print axioms growth_nondecreasing
#print axioms growth_double
#print axioms square_step
#print axioms strict_after
#print axioms small_control
#print axioms unique_positive_selection
#print axioms zero_control
#print axioms selected_parameters
end ROVGRID.QuadraticGrowthClosure
