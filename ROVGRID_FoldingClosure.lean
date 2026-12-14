import Mathlib

namespace ROVGRID.FoldingClosure

/-- The four-dimensional centered shell (equivalently, the integral of 4x³
    between n-1 and n+1). The algebraic identity is verified below. -/
def D (n : ℚ) : ℚ := (n+1)^4 - (n-1)^4

theorem shell_expansion (n : ℚ) : D n = 8*n^3 + 8*n := by
  unfold D
  ring

private theorem no_prime_den_square (r k : ℚ) (d : ℕ)
    (hd : r.den = d) (hp : Nat.Prime d) : k^2 ≠ r := by
  intro h
  have hs : IsSquare r := ⟨k, by simpa [pow_two] using h.symm⟩
  have hsden := (Rat.isSquare_iff.mp hs).2
  rw [hd] at hsden
  exact hp.not_isSquare hsden

/-- Theorem 2: in the fixed four-dimensional shell family, the outer and inner
    C4 subgroup orders and the positive rational scale are selected jointly. -/
theorem unique_folding (p q k : ℚ)
    (hp : p=1 ∨ p=2 ∨ p=4) (hq : q=1 ∨ q=2 ∨ q=4) (hk : 0 < k) :
    (D (3*k)/p + D (2*k)/q = 128*k^3) ↔ p=2 ∧ q=4 ∧ k=2 := by
  constructor
  · intro h
    have hf : k*((128-216/p-64/q)*k^2-(24/p+16/q))=0 := by
      calc
        _ = 128*k^3-(D (3*k)/p+D (2*k)/q) := by
          rw [shell_expansion, shell_expansion]
          ring
        _ = 0 := by rw [h]; ring
    have he := (mul_eq_zero.mp hf).resolve_left (ne_of_gt hk)
    rcases hp with rfl | rfl | rfl <;>
      rcases hq with rfl | rfl | rfl <;> norm_num at he
    · exfalso
      nlinarith [sq_nonneg k]
    · exfalso
      nlinarith [sq_nonneg k]
    · exfalso
      nlinarith [sq_nonneg k]
    · exfalso
      nlinarith [sq_nonneg k]
    · exfalso
      nlinarith [sq_nonneg k]
    · have hs : k^2=4 := by linarith
      have hz : (k-2)*(k+2)=0 := by nlinarith only [hs]
      rcases mul_eq_zero.mp hz with h1 | h2
      · exact ⟨rfl,rfl,by linarith⟩
      · exfalso
        linarith
    · exfalso
      exact no_prime_den_square (11/5) k 5 (by decide) (by decide) (by linarith)
    · exfalso
      exact no_prime_den_square (1/3) k 3 (by decide) (by decide) (by linarith)
    · exfalso
      exact no_prime_den_square (5/29) k 29 (by decide) (by decide) (by linarith)
  · rintro ⟨rfl,rfl,rfl⟩
    norm_num [D]

theorem closure_values (p q k : ℚ)
    (hp : p=1 ∨ p=2 ∨ p=4) (hq : q=1 ∨ q=2 ∨ q=4) (hk : 0 < k)
    (h : D (3*k)/p + D (2*k)/q = 128*k^3) :
    D (3*k)/p=888 ∧ D (2*k)/q=136 ∧ 128*k^3=1024 ∧
      D (3*k)+D (2*k)=2320 := by
  obtain ⟨rfl,rfl,rfl⟩ := (unique_folding p q k hp hq hk).mp h
  norm_num [D]

#print axioms shell_expansion
#print axioms unique_folding
#print axioms closure_values

end ROVGRID.FoldingClosure
