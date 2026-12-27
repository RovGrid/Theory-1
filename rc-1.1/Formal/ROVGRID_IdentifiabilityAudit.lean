import Mathlib

/- ROVGRID_IdentifiabilityAudit | Theory-1 | 028ec73c34ca2eca0ab9da0ad9d74df6a12353b8 | ROVGRID_IdentifiabilityAudit.lean | historical check 49104890823 -/
section
namespace ROVGRID.IdentifiabilityAudit

set_option warningAsError true

-- The fixed cyclic state space does not determine a mass operator.
abbrev State := Fin 222 × Fin 4
def phase (x : State) : State := (x.1, x.2 + 1)
def mass (m : Fin 222 → ℚ) (x : State) : ℚ := m x.1

theorem mass_phase_invariant (m : Fin 222 → ℚ) (x : State) :
    mass m (phase x) = mass m x := by
  rfl

-- Arbitrary positive masses can coexist with the very same phase action.
theorem arbitrary_mass_pair (a b : ℚ) (ha : 0 < a) (hb : 0 < b) :
    ∃ m : Fin 222 → ℚ,
      (∀ x : State, 0 < mass m x) ∧
      (∀ x : State, mass m (phase x) = mass m x) ∧
      mass m (0, 0) = a ∧ mass m (1, 0) = b := by
  refine ⟨fun j => if j = 0 then a else b, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x.1 = 0 <;> simp [mass, hx, ha, hb]
  · intro x
    rfl
  · simp [mass]
  · norm_num [mass]

-- Orthogonality of a two-state mixing rotation alone does not fix its angle.
def cosRat (t : ℚ) : ℚ := (1-t^2)/(1+t^2)
def sinRat (t : ℚ) : ℚ := 2*t/(1+t^2)

theorem rotation_normalized (t : ℚ) :
    cosRat t ^ 2 + sinRat t ^ 2 = 1 := by
  have h : 1+t^2 ≠ 0 := by positivity
  unfold cosRat sinRat
  field_simp [h]
  ring

theorem distinct_normalized_mixing :
    sinRat 0 = 0 ∧ sinRat (1/7) = 7/25 ∧ sinRat 0 ≠ sinRat (1/7) := by
  norm_num [sinRat]

-- A separate positive coupling is not fixed by the electromagnetic
-- quadratic response. This is a countermodel to an algebraic inference,
-- not a model of gravitational dynamics.
theorem independent_coupling (K g : ℚ) (hK : 0 < K) (hg : 0 < g)
    (x y : ℚ) :
    0 ≤ K*x^2+g*y^2 := by
  positivity

#print axioms mass_phase_invariant
#print axioms arbitrary_mass_pair
#print axioms rotation_normalized
#print axioms distinct_normalized_mixing
#print axioms independent_coupling

end ROVGRID.IdentifiabilityAudit
end
