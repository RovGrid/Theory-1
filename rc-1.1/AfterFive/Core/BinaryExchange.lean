import AtlasExcerpt
namespace ROVGRID.BinaryExchange
open ProofAtlas30
-- The exponential stays strictly above the square from nine onwards.
theorem tailBound (n : Nat) : (2*(n+9))^2 < 2^(n+9) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n+1+9=n+9+1 by omega, Nat.pow_succ 2 (n+9)]
    have b : (2*(n+9+1))^2 + 4*n*n + 64*n + 248 =
        (2*(n+9))^2 * 2 := by grind
    omega

theorem compatibility (a : Nat) (ha : 0 < a) :
    2^a = (2*a)^2 ↔ a = 8 := by
  by_cases h : 9 ≤ a
  · have b := tailBound (a-9)
    rw [Nat.sub_add_cancel h] at b
    omega
  · have t : ∀ x : Fin 9, 0 < x.val → (2^x.val = (2*x.val)^2 ↔ x.val=8) := by
      decide +kernel
    exact t ⟨a,by omega⟩ ha

-- Two independent extra bits are part of the container definition.
def M (a : Nat) := 2^(a+2)
def Q (a : Nat) := ((2*a)^2+2*a)/2
def R (a : Nat) := M a-Q a
theorem exchange (a : Nat) (ha : 0<a) (hc : 2^a=(2*a)^2) :
    a=8 ∧ 2*a=16 ∧ 2^a=256 ∧
    (matrixCells.filter fun p => p.1 == p.2).length = 2*a ∧
    Q a=swapReps.length ∧ M a=1024 ∧ Q a=136 ∧ R a=888 ∧ M a=Q a+R a := by
  have e := (compatibility a ha).mp hc
  subst a
  rw [c10.1,c10.2]
  decide
#print axioms tailBound
#print axioms compatibility
#print axioms exchange
end ROVGRID.BinaryExchange
