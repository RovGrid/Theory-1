import Mathlib

/- ROVGRID_FoldingClosure | Theory-1 | a27013abac96a487c3a4701fa67bc06518ed2108 | ROVGRID_FoldingClosure.lean | historical check 49537788753 -/
section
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
      exact no_prime_den_square (11/5) k 5 (by rw [Rat.div_def']; decide) (by decide) (by linarith)
    · exfalso
      exact no_prime_den_square (1/3) k 3 (by rw [Rat.div_def']; decide) (by decide) (by linarith)
    · exfalso
      exact no_prime_den_square (5/29) k 29 (by rw [Rat.div_def']; decide) (by decide) (by linarith)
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

/-- Exhaustion of all positive integer fold orders at A=3.
    The scale lower bound follows for the centered integral lattice
    from positive even scale. No maximum fold order is imposed. -/
theorem all_integer_folds (p q : ℕ) (k : ℚ)
    (hp : 0 < p) (hq : 0 < q) (hk : 2 ≤ k) :
    (D (3*k)/(p:ℚ) + D (2*k)/(q:ℚ) = 128*k^3) ↔
      p=2 ∧ q=4 ∧ k=2 := by
  constructor
  · intro h
    have hkpos : 0 < k := by linarith
    have hs : 4 ≤ k^2 := by nlinarith [sq_nonneg (k-2)]
    let X : ℚ := 216*k^2+24
    let Y : ℚ := 64*k^2+16
    have hx : 0 < X := by dsimp [X]; positivity
    have hy : 0 < Y := by dsimp [Y]; positivity
    have hp' : 0 < (p:ℚ) := by exact_mod_cast hp
    have hq' : 0 < (q:ℚ) := by exact_mod_cast hq
    have hn : X/(p:ℚ)+Y/(q:ℚ)=128*k^2 := by
      have hf : k*(X/(p:ℚ)+Y/(q:ℚ)-128*k^2)=0 := by
        calc
          _ = D (3*k)/(p:ℚ)+D (2*k)/(q:ℚ)-128*k^3 := by
            rw [shell_expansion, shell_expansion]
            dsimp [X,Y]
            ring
          _ = 0 := sub_eq_zero.mpr h
      exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left (ne_of_gt hkpos))
    have upper (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
        (hap : a ≤ p) (hbq : b ≤ q) :
        128*k^2 ≤ X/(a:ℚ)+Y/(b:ℚ) := by
      rw [← hn]
      have ha' : 0 < (a:ℚ) := by exact_mod_cast ha
      have hb' : 0 < (b:ℚ) := by exact_mod_cast hb
      have hap' : (a:ℚ) ≤ (p:ℚ) := by exact_mod_cast hap
      have hbq' : (b:ℚ) ≤ (q:ℚ) := by exact_mod_cast hbq
      exact add_le_add (div_le_div_of_nonneg_left hx.le ha' hap')
        (div_le_div_of_nonneg_left hy.le hb' hbq')
    have lower (a b : ℕ) (hap : p ≤ a) (hbq : q ≤ b) :
        X/(a:ℚ)+Y/(b:ℚ) ≤ 128*k^2 := by
      rw [← hn]
      have hap' : (p:ℚ) ≤ (a:ℚ) := by exact_mod_cast hap
      have hbq' : (q:ℚ) ≤ (b:ℚ) := by exact_mod_cast hbq
      exact add_le_add (div_le_div_of_nonneg_left hx.le hp' hap')
        (div_le_div_of_nonneg_left hy.le hq' hbq')
    have hp2 : 2 ≤ p := by
      by_contra hh
      have hp1 : p=1 := by omega
      subst p
      have hyq : 0 < Y/(q:ℚ) := div_pos hy hq'
      norm_num at hn
      dsimp [X] at hn
      linarith
    have hp3 : p ≤ 3 := by
      by_contra hh
      have hbad := upper 4 1 (by decide) (by decide) (by omega) (by omega)
      norm_num [X,Y] at hbad
      linarith
    have hpEq : p=2 := by
      by_contra hh
      have he : p=3 := by omega
      subst p
      by_cases hq1 : q=1
      · subst q
        norm_num [X,Y] at hn
        linarith
      · have hbad := upper 3 2 (by decide) (by decide) (by decide) (by omega)
        norm_num [X,Y] at hbad
        linarith
    subst p
    have hq4 : 4 ≤ q := by
      by_contra hh
      have hbad := lower 2 3 (by decide) (by omega)
      norm_num [X,Y] at hbad
      linarith
    have hqEq : q=4 := by
      by_contra hh
      have hbad := upper 2 5 (by decide) (by decide) (by decide) (by omega)
      norm_num [X,Y] at hbad
      linarith
    subst q
    norm_num [X,Y] at hn
    have hsq : k^2=4 := by linarith
    have hz : (k-2)*(k+2)=0 := by nlinarith only [hsq]
    rcases mul_eq_zero.mp hz with h1 | h2
    · exact ⟨rfl,rfl,by linarith⟩
    · exfalso
      linarith
  · rintro ⟨rfl,rfl,rfl⟩
    norm_num [D]

#print axioms all_integer_folds

end ROVGRID.FoldingClosure
end
