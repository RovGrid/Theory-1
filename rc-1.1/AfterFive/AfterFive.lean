import FiveLaws
namespace ROVGRID.AfterFive
open Lean.Grind
def hits : Nat → Nat
 | 0 => 0
 | n+1 => hits n + n^3 + (n+1)^3

theorem triangle (n : Nat) : 2 * hits n = n^2 * (n^2+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hits]
    grind

theorem residualStep (n : Nat) :
    (n+1)^5 + hits n = n^5 + hits (n+1) + 5*n^4 + 8*n^3 + 7*n^2 + 2*n := by
  rw [hits]
  grind

theorem compatible (n : Nat) (hn : 0<n) :
    n^5 = 2^2 * (n^2)^2 ↔ n = 4 := by
  rw [show n^5 = n*(n^2)^2 by grind]
  exact ⟨fun h => Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (Nat.pow_pos hn)) h,
    by intro h; rw [h] <;> decide⟩

theorem joint (n a : Nat) (hn : 0<n) (ha : 0<a) :
    (2^a = (2*a)^2 ∧ n^2 = 2*a ∧ n^5 = 2^(a+2)) ↔ (n=4 ∧ a=8) := by
  constructor
  · rintro ⟨u,v,w⟩
    refine ⟨(compatible n hn).mp ?_, (BinaryExchange.compatibility a ha).mp u⟩
    rw [v, ← u, w, Nat.pow_add, Nat.mul_comm]
  · rintro ⟨rfl,rfl⟩
    decide

theorem connect (r n a : Nat) (hn : 0<n) (ha : 0<a)
    (h : 2^a = (2*a)^2 ∧ n^2 = 2*a ∧ n^5 = 2^(a+2)) (hr : r+1=n) :
    Orbit.one (r:Int) ∧ n^5 = Axis.capacity r ∧ hits n = Axis.Q ∧
    n^5 - hits n = Axis.R r ∧ Five.H r * Five.S r = 2701 := by
  obtain ⟨e,_⟩ := (joint n a hn ha).mp h
  have t : r=3 := by omega
  have o := (Laws.selection r (by omega)).1.mpr t
  have c := Laws.closure r o
  refine ⟨o, ?_, ?_, ?_, c.1⟩
  · rw [c.2.1,e] <;> decide
  · rw [c.2.2.2.2.2.1,e] <;> decide
  · rw [c.2.2.2.2.2.2.2.1,e] <;> decide

theorem variableContact (n t : Nat) (hn : 0<n) :
    n^5 = 2^t * (n^2)^2 ↔ n=2^t := by
  rw [show n^5 = n*(n^2)^2 by grind]
  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (Nat.pow_pos hn)), by intro h; rw [h]⟩
#print axioms triangle
#print axioms residualStep
#print axioms compatible
#print axioms joint
#print axioms connect
#print axioms variableContact
end ROVGRID.AfterFive

namespace ROVGRID.AfterFive
open Lean.Grind
theorem forceSide (n a : Nat) (h : hits n = BinaryExchange.Q a) :
    n^2 = 2*a := by
  have p := triangle n
  unfold BinaryExchange.Q at h
  have t : 2*hits n = (2*a)^2 + 2*a := by
    rw [h, show (2*a)^2 + 2*a = 2*(2*a*a+a) by grind]
    omega
  have u : n^2*(n^2+1)=(2*a)*(2*a+1) := by grind
  rcases Nat.lt_trichotomy (n^2) (2*a) with l|l|l
  · have k := Nat.mul_lt_mul_of_lt_of_lt l (Nat.succ_lt_succ l)
    exact False.elim ((Nat.ne_of_lt k) u)
  · exact l
  · have k := Nat.mul_lt_mul_of_lt_of_lt l (Nat.succ_lt_succ l)
    exact False.elim ((Nat.ne_of_lt k) u.symm)

#print axioms forceSide
end ROVGRID.AfterFive

namespace ROVGRID.AfterFive
open Lean.Grind
theorem cutoff (k : Nat) : (k+5)^5 < 2^(5*k+14) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 5*(k+1)+14=5+(5*k+14) by omega, Nat.pow_add]
    have h := Nat.pow_lt_pow_left (show k+1+5 < 2*(k+5) by omega) (show 5≠0 by decide)
    rw [Nat.mul_pow] at h
    exact Nat.lt_trans h (Nat.mul_lt_mul_of_pos_left ih (by decide))

theorem twoCounts (n a : Nat) (hn : 0<n) (_ha : 0<a) :
    (hits n = BinaryExchange.Q a ∧ n^5 = BinaryExchange.M a) ↔ n=4 ∧ a=8 := by
  constructor
  · rintro ⟨h,g⟩
    have u := forceSide n a h
    unfold BinaryExchange.M at g
    by_cases l : 5≤n
    · let k := n-5
      have e : n=k+5 := by omega
      rw [e] at u g
      have x : 5*k+14 ≤ a+2 := by
        rw [show (k+5)^2=k^2+10*k+25 by grind] at u
        omega
      have b := Nat.lt_of_lt_of_le (cutoff k) (Nat.pow_le_pow_right (by decide : 0<2) x)
      omega
    · have s : n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
      rcases s with e|e|e|e <;> subst n
      · change 1 = 2*a at u; omega
      · change 4 = 2*a at u
        have q : a=2 := by omega
        subst a; exact False.elim ((by decide : (2:Nat)^5 ≠ 2^(2+2)) g)
      · change 9 = 2*a at u; omega
      · change 16 = 2*a at u; omega
  · rintro ⟨rfl,rfl⟩; decide
#print axioms cutoff
#print axioms twoCounts
end ROVGRID.AfterFive
namespace ROVGRID.AfterFive
theorem fromCounts (n a : Nat) (hn : 0<n) (ha : 0<a)
    (h : hits n = BinaryExchange.Q a ∧ n^5 = BinaryExchange.M a) :
    Orbit.one ((n-1:Nat):Int) ∧ n^5 = Axis.capacity (n-1) ∧ hits n = Axis.Q ∧
    n^5 - hits n = Axis.R (n-1) ∧ Five.H (n-1) * Five.S (n-1) = 2701 := by
  have s := (twoCounts n a hn ha).mp h
  exact connect (n-1) n a hn ha ((joint n a hn ha).mpr s) (by omega)

theorem independence :
    (hits 2 = BinaryExchange.Q 2 ∧ 2^5 ≠ BinaryExchange.M 2) ∧
    (2^5 = BinaryExchange.M 3 ∧ hits 2 ≠ BinaryExchange.Q 3) := by decide
#print axioms fromCounts
#print axioms independence
end ROVGRID.AfterFive
