import Mathlib

namespace ROVGRID.Phase

set_option warningAsError true

-- Algebraic operator identities, valid in any ring (including endomorphism rings).
theorem eighth_power {A : Type*} [Ring A] (L : A)
    (h : L^4 = -1) : L^8 = 1 := by
  calc
    L^8 = (L^4)^2 := by rw [← pow_mul]
    _ = 1 := by rw [h]; simp

theorem folded_square {A : Type*} [Ring A] (L : A)
    (h : L^4 = -1) : (L^2)^2 = -1 := by
  rw [← pow_mul]
  exact h

theorem folded_fourth {A : Type*} [Ring A] (L : A)
    (h : L^4 = -1) : (L^2)^4 = 1 := by
  rw [← pow_mul]
  exact eighth_power L h

theorem folded_not_order_two {A : Type*} [Ring A] (L : A)
    (h : L^4 = -1) (hn : (-1 : A) ≠ 1) :
    (L^2)^2 ≠ 1 := by
  rw [folded_square L h]
  exact hn

-- An eigenvalue satisfying the original fourth-power constraint
-- has eighth power one. Squaring folds its phase to fourth order.
theorem folded_eigenvalue (z : ℂ) (h : z^4 = -1) :
    (z^2)^2 = -1 ∧ (z^2)^4 = 1 := by
  exact ⟨folded_square z h, folded_fourth z h⟩

-- Under the stronger constraint L^4=-I, only two folded eigenvalues
-- are possible over the complex numbers, not four.
theorem folded_eigenvalue_classification (z : ℂ) (h : z^4 = -1) :
    z^2 = Complex.I ∨ z^2 = -Complex.I := by
  have hs : (z^2)^2 = -1 := folded_square z h
  have hp : (z^2 - Complex.I) * (z^2 + Complex.I) = 0 := by
    linear_combination hs - Complex.I_sq
  rcases mul_eq_zero.mp hp with h1 | h2
  · left
    exact sub_eq_zero.mp h1
  · right
    linear_combination h2

-- General fourth roots, with no stronger negative-square constraint.
theorem fourth_root_classification (z : ℂ) (h : z^4 = 1) :
    z = 1 ∨ z = -1 ∨ z = Complex.I ∨ z = -Complex.I := by
  have hp : (z-1)*(z+1)*(z-Complex.I)*(z+Complex.I) = 0 := by
    linear_combination h - (z^2-1)*Complex.I_sq
  rcases mul_eq_zero.mp hp with h123 | h4
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · left
        exact sub_eq_zero.mp h1
      · right; left
        linear_combination h2
    · right; right; left
      exact sub_eq_zero.mp h3
  · right; right; right
    linear_combination h4

-- A concrete finite-state model, not a derivation from E8.
abbrev Vacuum := Fin 136
abbrev Dynamic := Fin 222 × Fin 4
abbrev Cell := Vacuum ⊕ Dynamic

theorem dynamic_card : Fintype.card Dynamic = 888 := by
  simp [Dynamic]

theorem cell_card : Fintype.card Cell = 1024 := by
  simp [Cell, Vacuum, Dynamic]

-- A four-phase cycle on each of 222 independent labels.
def phaseStep (x : Dynamic) : Dynamic := (x.1, x.2 + 1)

theorem phaseStep_four (x : Dynamic) :
    phaseStep (phaseStep (phaseStep (phaseStep x))) = x := by
  rcases x with ⟨j, i⟩
  apply Prod.ext
  · rfl
  · change (((i + 1) + 1) + 1) + 1 = i
    fin_cases i <;> decide

theorem phaseStep_two_ne (x : Dynamic) :
    phaseStep (phaseStep x) ≠ x := by
  rcases x with ⟨j, i⟩
  fin_cases i <;> simp [phaseStep, Fin.ext_iff]

-- Conditional dispersion result: evenness removes odd polynomial coefficients.
theorem odd_coefficients_zero (a b c d : ℚ)
    (h : ∀ p : ℚ, a + b*p + c*p^2 + d*p^3 =
      a + b*(-p) + c*(-p)^2 + d*(-p)^3) :
    b = 0 ∧ d = 0 := by
  have h1 := h 1
  have h2 := h 2
  norm_num at h1 h2
  constructor <;> linarith

-- Evenness alone does not exclude a linear dependence on |p|.
theorem even_linear_magnitude :
    (∀ p : ℚ, |(-p)| = |p|) ∧ (∀ p : ℚ, 0 ≤ p → |p| = p) := by
  exact ⟨abs_neg, fun p hp => abs_of_nonneg hp⟩

-- A geometric area fraction gives the same energy fraction only
-- under a condition on the mean densities (here with positive total).
theorem area_energy_bridge (a b : ℚ) (h : 2*a+b ≠ 0) :
    2*a/(2*a+b) = 2/3 ↔ a = b := by
  constructor
  · intro he
    have hx : 2*a = (2/3)*(2*a+b) := (div_eq_iff h).mp he
    linarith
  · intro he
    apply (div_eq_iff h).mpr
    rw [he]
    ring

#print axioms eighth_power
#print axioms folded_square
#print axioms folded_fourth
#print axioms folded_not_order_two
#print axioms folded_eigenvalue
#print axioms folded_eigenvalue_classification
#print axioms fourth_root_classification
#print axioms dynamic_card
#print axioms cell_card
#print axioms phaseStep_four
#print axioms phaseStep_two_ne
#print axioms odd_coefficients_zero
#print axioms even_linear_magnitude
#print axioms area_energy_bridge

end ROVGRID.Phase
