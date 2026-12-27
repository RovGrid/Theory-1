import Mathlib

/- ROVGRID_GenesisContainerUniqueness | Lab | a3be82be248b937b1d915fc4948cf07b28b7a508 | ROVGRID_GenesisContainerUniqueness.lean | historical check 50660816358 -/
section
namespace ROVGRID.GenesisContainer

/-- The model assumes q alphabet symbols and q - 1 positions. -/
def U (q : ℚ) : ℚ := 1 + (q - 1) * (q * (q - 1) / 2)
def D (q : ℚ) : ℚ := 2 * U q - 1
def E (q : ℚ) : ℚ := 2 * D q - 1
def G (q : ℚ) : ℚ := D q * (E q - 1) / (q - 1)
def R (q : ℚ) : ℚ := q^5 - q^2 * (q^2 + 1) / 2

theorem directed_count (q : ℚ) :
    D q = 1 + q * (q - 1)^2 := by
  unfold D U
  ring

theorem geometric_polynomial (q : ℚ) (hq : q ≠ 1) :
    G q = 2 * q * (q - 1) * D q := by
  have hn : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  unfold G E
  apply (div_eq_iff hn).2
  rw [directed_count]
  ring

theorem residual_factorization (q : ℚ) (hq : q ≠ 1) :
    R q - G q = -(q * (q - 4) * (q - 1)^2 * (2*q + 1)) / 2 := by
  rw [geometric_polynomial q hq, directed_count]
  unfold R
  ring

/-- Unique closure, even over rational q ≥ 2; this is conditional on the model. -/
theorem unique_closure (q : ℚ) (hq : 2 ≤ q) :
    R q = G q ↔ q = 4 := by
  constructor
  · intro h
    have h1 : q ≠ 1 := by intro he; linarith
    have h0 : q ≠ 0 := by intro he; linarith
    have hp : 2*q + 1 ≠ 0 := by intro he; linarith
    have hs : (q - 1)^2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr h1)
    have hf := residual_factorization q h1
    rw [h, sub_self] at hf
    have hz : q * (q - 4) * (q - 1)^2 * (2*q + 1) = 0 := by linarith
    have ha := (mul_eq_zero.mp hz).resolve_right hp
    have hb := (mul_eq_zero.mp ha).resolve_right hs
    have hc := (mul_eq_zero.mp hb).resolve_left h0
    linarith
  · intro h
    subst q
    norm_num [R, G, E, D, U]

theorem numerical_closure :
    U 4 = 19 ∧ D 4 = 37 ∧ E 4 = 73 ∧
    R 4 = 888 ∧ G 4 = 888 ∧
    D 4 * E 4 = 2701 ∧ D 4 + 3 * R 4 = 2701 := by
  norm_num [U, D, E, R, G]

/-- Natural-number counts for the concrete four-symbol model. -/
theorem concrete_counts :
    (1 + 3 * (4 * 3 / 2) : ℕ) = 19 ∧
    (1 + 3 * 4 * 3 : ℕ) = 37 ∧
    (2 * 37 - 1 : ℕ) = 73 ∧
    (4^5 - (4^2 * (4^2 + 1) / 2) : ℕ) = 888 ∧
    (37 * 73 : ℕ) = 2701 ∧
    (37 + 3 * 888 : ℕ) = 2701 ∧
    (3^3 - 2^3 : ℕ) = 19 := by decide

#print axioms unique_closure
#print axioms numerical_closure
#print axioms concrete_counts

end ROVGRID.GenesisContainer
end
