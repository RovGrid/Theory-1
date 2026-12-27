import Proofs
namespace ROVGRID.Review
open Lean.Grind
variable {F : Type} [Field F] [IsCharP F 0] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

theorem shellSelection (a : F) (ha : 0 < a) :
    2*P (a+1)-C (a+1)=D a ↔ a=3 := by
  have := selected a ha
  unfold gap at this
  grind

theorem starSelection (a : F) (ha : 0 < a) :
    C (a+1)=2*(a+1)^3+2*(S a-1) ↔ a=3 := starSelected a ha

theorem equivalence (a : F) (ha : 0 < a) :
    2*P (a+1)-C (a+1)=D a ↔ C (a+1)=2*(a+1)^3+2*(S a-1) :=
  (shellSelection a ha).trans (starSelection a ha).symm

theorem reconstruction (a : F) (ha : 0 < a) (h : gap a=0) :
    H a=37 ∧ S a=73 ∧ H a*S a=2701 ∧ P (a+1)=1024 ∧
    C (a+1)=2*136 ∧ D a=2*888 ∧ D a=2*24*H a := by
  rw [(selected a ha).mp h]
  unfold H S P C D
  unfold H
  grind

theorem finiteCounts :
    (∀ p q, exactPair p q = true → periodicPair p q = true) ∧
    (cube 4).Nodup ∧ (cube 4).length = 64 ∧ total exactPair = 136 ∧
    total periodicPair = 1024 ∧ total periodicPair - total exactPair = 888 :=
  ⟨sub,audit.1,audit.2.1,audit.2.2.1,audit.2.2.2,by rw [audit.2.2.1,audit.2.2.2]⟩

#print axioms shellSelection
#print axioms starSelection
#print axioms equivalence
#print axioms reconstruction
#print axioms finiteCounts
end ROVGRID.Review
