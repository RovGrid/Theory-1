import Std
/- Independent reconstruction of two components of the Codex Five report.
   This is not a copy of the inaccessible Main.lean or Support.lean. -/
namespace ROVGRID.RecoveredSymmetry

def Rep (r : Nat) (p : Nat×Nat) : Prop := 1≤p.1 ∧ p.1<p.2 ∧ p.1+p.2≤r

theorem fullRep_exists (r : Nat) : (∃ p, Rep r p) ↔ 3≤r := by
  constructor
  · rintro ⟨p,h⟩
    unfold Rep at h
    omega
  · intro h
    exact ⟨(1,2),by unfold Rep; omega⟩

theorem oneRep_iff (r : Nat) :
    (Rep r (1,2) ∧ ∀ p : Nat×Nat, Rep r p → p=(1,2)) ↔ r=3 := by
  constructor
  · rintro ⟨he,hu⟩
    have hr : 3≤r := (fullRep_exists r).mp ⟨(1,2),he⟩
    by_cases hn : r=3
    · exact hn
    · have h13 : Rep r (1,3) := by unfold Rep; omega
      have hbad := hu (1,3) h13
      simp at hbad
  · intro h
    subst r
    constructor
    · unfold Rep; omega
    · rintro ⟨a,b⟩ h
      unfold Rep at h
      simp only [Prod.mk.injEq]
      omega

-- Eight bits; reversal within blocks 3,3,2 and reversal of all 8.
def words : List (List Bool) := (List.range 256).map (fun x => (List.range 8).map (fun j => Nat.testBit x j))
def blockReverse (w : List Bool) := (w.take 3).reverse ++ (w.drop 3 |>.take 3).reverse ++ (w.drop 6).reverse

def fixedCount (f : List Bool → List Bool) := (words.filter (fun w => decide (f w=w))).length

theorem fixed_counts : words.length=256 ∧ fixedCount blockReverse=32 ∧ fixedCount List.reverse=16 := by decide +kernel

theorem orbit_budget : (256+32)/2=144 ∧ (256+16)/2=136 ∧
    1024-144=880 ∧ 1024-136=888 ∧ 144-136=8 ∧ 888-880=8 := by decide

#print axioms fullRep_exists
#print axioms oneRep_iff
#print axioms fixed_counts
#print axioms orbit_budget
end ROVGRID.RecoveredSymmetry
