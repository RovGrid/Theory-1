import Link
import BinaryExchange
namespace ROVGRID.Laws
open Lean.Grind Review Link AxisReverseComplement

theorem selection (r : Nat) (hr : 0 < r) :
    (Orbit.one (r:Int) ↔ r = 3) ∧
    (Orbit.one (r:Int) ↔ Five.H (r-1)-1 = 6*r) := by
  have t := Orbit.singleOrbit (r:Int)
  have q := (Five.layers (r-1)).1
  have e : r-1+1 = r := by omega
  rw [e] at q
  have m : 0 < 3*r := by omega
  have b : Five.H (r-1)-1 = 6*r ↔ r=3 := by
    rw [q,Nat.add_sub_cancel_left]
    have z : 3*(r-1)*r = (3*r)*(r-1) := by grind
    rw [z,show 6*r=3*r*2 by omega]
    constructor
    · intro hx; have := Nat.eq_of_mul_eq_mul_left m hx; omega
    · intro hx; rw [show r-1=2 by omega]
  rw [b,t]
  simp; omega

theorem compatibility {F : Type} [Lean.Grind.Field F] [Lean.Grind.IsCharP F 0] [LE F] [LT F]
    [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (a : F) (ha : 0 < a) :
    (gap a=0 ↔ a=3) ∧ (gap a=0 ↔ C (a+1)=2*(a+1)^3+2*(S a-1)) ∧
    (gap a=0 → H a=37 ∧ S a=73 ∧ H a*S a=2701 ∧ P (a+1)=1024 ∧
      C (a+1)=2*136 ∧ D a=2*888 ∧ D a=2*24*H a) :=
  ⟨selected a ha,(selected a ha).trans (starSelected a ha).symm,reconstruction a ha⟩

theorem conjugate :
    (∀ w, back (send w) = w) ∧ (∀ v, send (back v) = v) ∧
    (∀ w, send (rc w) = Five.whole (send w)) :=
  ⟨inverse.1,inverse.2,intertwine⟩

theorem extension :
    (∀ w, lower5 (lift5 w) = w) ∧ (∀ s, lift5 (lower5 s) = s) ∧
    (∀ g, (∀ w, lift5 (rc5 w) = action g (lift5 w)) ↔ g = comp) ∧
    (∀ f : State → Word5, (∀ s, f (action swap s) = rc5 (f s)) → False) :=
  ⟨undo,redo,forced,obstruction⟩

theorem closure (r : Nat) (h : Orbit.one (r:Int)) :
    Five.H r * Five.S r = 2701 ∧ Axis.capacity r = 1024 ∧
    Axis.capacity r = total periodicPair ∧ Axis.Q = total exactPair ∧
    Axis.Q = (words4.filter (fun w => decide (wordVal w ≤ wordVal (rc w)))).length ∧
    Axis.Q = 136 ∧ Axis.L = Axis.Q+8 ∧ Axis.R r = 888 ∧
    Axis.R r = (Axis.free r).length*r*Five.H r ∧
    (∀ a : Nat, 0 < a → (2^a = (2*a)^2 ↔ a = 8)) ∧
    (∀ a : Nat, 0 < a → 2^a = (2*a)^2 →
      a = (Axis.free r).length ∧ BinaryExchange.M a = Axis.capacity r ∧
      BinaryExchange.Q a = Axis.Q ∧ BinaryExchange.R a = Axis.R r) := by
  obtain ⟨_,_,_,p,_,bits,m,q,_⟩ := Axis.synthesis r h 2 (by decide)
  obtain ⟨x,y,z,w⟩ := counts r h
  refine ⟨p,m,x,y,z,q,w.1,w.2.1,w.2.2,BinaryExchange.compatibility,?_⟩
  intro a ha hc
  obtain ⟨e,_,_,_,_,ma,qa,ra,_⟩ := BinaryExchange.exchange a ha hc
  exact ⟨e.trans bits.symm,ma.trans m.symm,qa.trans q.symm,ra.trans w.2.1.symm⟩

#print axioms selection
#print axioms compatibility
#print axioms conjugate
#print axioms extension
#print axioms closure
end ROVGRID.Laws
