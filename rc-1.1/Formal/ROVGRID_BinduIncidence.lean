import Mathlib

/- ROVGRID_BinduIncidence | Theory-1 | 8c216eebbd6e45c819a6aa50a083764cad8fd5c2 | ROVGRID_BinduIncidence.lean | historical check 50680275161 -/
section
/-!
Angle-free incidence obstruction. The assumptions are explicit:
a closed regular cell structure with two incidences per edge,
at least four incidences per face and per vertex, and
nonnegative Euler characteristic. The conclusion is combinatorial,
not a metric square or a derivation of spacetime.
-/
namespace ROVGRID.BinduIncidence

theorem euler_nonpositive (v e f : ℚ)
    (hv : 4*v ≤ 2*e) (hf : 4*f ≤ 2*e) :
    v-e+f ≤ 0 := by linarith

theorem balanced_incidence (v e f : ℚ)
    (hv : 4*v ≤ 2*e) (hf : 4*f ≤ 2*e)
    (hchi : 0 ≤ v-e+f) :
    v=e/2 ∧ f=e/2 ∧ v-e+f=0 := by
  constructor
  · linarith
  · constructor <;> linarith

theorem regular_four_unique (p q v e f : ℚ)
    (hp : 4 ≤ p) (hq : 4 ≤ q)
    (hv : 0 < v) (hf : 0 < f)
    (hprimal : p*f=2*e) (hdual : q*v=2*e)
    (hchi : 0 ≤ v-e+f) :
    p=4 ∧ q=4 ∧ v=e/2 ∧ f=e/2 := by
  have h1 : 4*v ≤ 2*e := by nlinarith [mul_nonneg (sub_nonneg.mpr hq) (le_of_lt hv)]
  have h2 : 4*f ≤ 2*e := by nlinarith [mul_nonneg (sub_nonneg.mpr hp) (le_of_lt hf)]
  obtain ⟨hv', hf', _⟩ := balanced_incidence v e f h1 h2 hchi
  have hp0 : (p-4)*f=0 := by nlinarith
  have hq0 : (q-4)*v=0 := by nlinarith
  have hp4 : p=4 := by
    rcases mul_eq_zero.mp hp0 with h | h
    · linarith
    · exact False.elim ((ne_of_gt hf) h)
  have hq4 : q=4 := by
    rcases mul_eq_zero.mp hq0 with h | h
    · linarith
    · exact False.elim ((ne_of_gt hv) h)
  exact ⟨hp4,hq4,hv',hf'⟩

theorem positive_euler_impossible (v e f : ℚ)
    (hv : 4*v ≤ 2*e) (hf : 4*f ≤ 2*e) :
    ¬ 0 < v-e+f := by linarith

/-- Numerical incidence constraints alone admit a negative-Euler
alternative; this witness does not assert existence of a cellulation. -/
theorem negative_euler_countermodel :
    ∃ p q v e f : ℚ, 4 ≤ p ∧ 4 ≤ q ∧ 0 < v ∧ 0 < f ∧
      p*f=2*e ∧ q*v=2*e ∧ v-e+f<0 ∧ p≠4 := by
  refine ⟨5,4,10,20,8,?_⟩
  norm_num

#print axioms euler_nonpositive
#print axioms balanced_incidence
#print axioms regular_four_unique
#print axioms positive_euler_impossible
#print axioms negative_euler_countermodel

end ROVGRID.BinduIncidence
end
