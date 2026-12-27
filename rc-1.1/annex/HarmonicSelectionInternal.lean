import Mathlib
namespace ROVGRID.HarmonicSelectionInternal

-- First and second moment obstruction; no physical law is imported.
theorem one_impossible (u : ℂ) (hu : u≠0) : u≠0 := hu
theorem two_impossible (u v : ℂ) (hu : u≠0) :
    ¬ (u+v=0 ∧ u^2+v^2=0) := by
  rintro ⟨h1,h2⟩
  have hv : v = -u := by linear_combination h1
  rw [hv] at h2
  have h : u*u=0 := by linear_combination h2/2
  exact hu ((mul_eq_zero.mp h).elim id id)

theorem three_equal_cubes (u v w : ℂ)
    (h1 : u+v+w=0) (h2 : u^2+v^2+w^2=0) :
    u^3=v^3 ∧ v^3=w^3 := by
  have hp : u*v+u*w+v*w=0 := by
    linear_combination ((u+v+w)*h1-h2)/2
  constructor
  · linear_combination (u-v)*((u+v+w)*h1-hp) - (u-v)*w*h1
  · linear_combination (v-w)*((u+v+w)*h1-hp) - (v-w)*u*h1

#print axioms one_impossible
#print axioms two_impossible
#print axioms three_equal_cubes
end ROVGRID.HarmonicSelectionInternal
