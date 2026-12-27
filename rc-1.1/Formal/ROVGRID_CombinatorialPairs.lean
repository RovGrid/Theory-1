import ROVGRID_LatticeGap

/- ROVGRID_CombinatorialPairs | Theory-1 | 0069dcf796026b29b54115be67eb3cbdb5ef85bf | ROVGRID_CombinatorialPairs.lean | historical check 49104890823 -/
section
namespace ROVGRID.CombinatorialPairs
open ROVGRID.LatticeGap
set_option warningAsError true

def g (a : ℕ) : ℕ := Nat.gcd (F a) (C a)

theorem gcd_odd (a : ℕ) (ha : Odd a) : g a = 2 := by
  unfold g
  rw [gcd_period]
  apply Nat.gcd_eq_right_iff_dvd.mpr
  obtain ⟨j, hj⟩ := ha
  exact ⟨j+1, by omega⟩

theorem pair_numerator_identity (a : ℕ) :
    C a * (B a * (2*a)) = 2 * (C a * (C a - 1)) := by
  have h : C a - 1 = a * B a := by simp [C]
  rw [h]
  ring

theorem pair_identity_odd (a : ℕ) (ha : Odd a) :
    Nat.choose (C a) 2 = C a * (B a * (2*a)) / (g a)^2 := by
  rw [Nat.choose_two_right, gcd_odd a ha]
  change C a * (C a - 1) / 2 = C a * (B a * (2*a)) / 4
  have h := pair_numerator_identity a
  omega

theorem selected_231 :
    C 3 = 22 ∧ B 3 * (2*3) = 42 ∧ g 3 = 2 ∧
    Nat.choose (C 3) 2 = 231 ∧
    C 3 * (B 3 * (2*3)) / (g 3)^2 = 231 := by decide

#print axioms gcd_odd
#print axioms pair_numerator_identity
#print axioms pair_identity_odd
#print axioms selected_231
end ROVGRID.CombinatorialPairs
end
