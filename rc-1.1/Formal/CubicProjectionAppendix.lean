import Mathlib

/- CubicProjectionAppendix | Lab | 4954a22e0bd700368d45ddd3fb056221180494ff | ROVGRID_GeometryExtension.lean | historical check 50582750550 -/
section
/- Cubic projection closure.
   Source geometry: cubic-to-hexagonal projection P(x,y,z)=(x-z,y-z),
   as presented in Kehua Atea's "The Cubic Architecture of 37–73".
   Pair counts and polynomial bridge are a separate ROVGRID extension.
   The general algebraic theorem is distinct from the finite counting audit. -/
namespace ROVGRID.CubicProjectionClosure

set_option maxRecDepth 10000
set_option maxHeartbeats 0

noncomputable def collision (n : ℝ) : ℝ := n^2 * (n^2 + 1) / 2
def periodic (n : ℝ) : ℝ := n^5
noncomputable def residual (n : ℝ) : ℝ := periodic n - collision n
noncomputable def halfShell (a : ℝ) : ℝ := ((2*a+1)^4 - (2*a-1)^4)/2
def hexCount (a : ℝ) : ℝ := (a+1)^3-a^3
def starCount (a : ℝ) : ℝ := 2*hexCount a-1

theorem half_shell_expansion (a : ℝ) :
    halfShell a = 32*a^3 + 8*a := by
  unfold halfShell
  ring

theorem bridge_factorization (a : ℝ) :
    2*(residual (a+1)-halfShell a) =
      a*(a-3)*(2*a^3+15*a^2-3*a+4) := by
  unfold residual periodic collision halfShell
  ring

theorem bridge_factor_positive (a : ℝ) (ha : 0 < a) :
    0 < 2*a^3+15*a^2-3*a+4 := by
  have hcube : 0 ≤ 2*a^3 := by positivity
  nlinarith [sq_nonneg (a-1/10)]

theorem bridge_unique_positive (a : ℝ) (ha : 0 < a) :
    residual (a+1) = halfShell a ↔ a = 3 := by
  constructor
  · intro h
    have hf := bridge_factorization a
    rw [h, sub_self, mul_zero] at hf
    have hp := bridge_factor_positive a ha
    rcases mul_eq_zero.mp hf.symm with hz | hz
    · rcases mul_eq_zero.mp hz with hz' | hz'
      · exact (ne_of_gt ha hz').elim
      · linarith
    · exact (ne_of_gt hp hz).elim
  · intro h
    subst a
    norm_num [residual, periodic, collision, halfShell]

theorem cyclotomic_bridge (a : ℝ) :
    (3*a+1)^2+(3*a+1)+1 = 3*hexCount a := by
  unfold hexCount
  ring

theorem collision_star_factor (a : ℝ) :
    2*(collision (a+1)-(a+1)^3-(starCount a-1)) =
      a*(a+1)*(a-3)*(a+4) := by
  unfold collision starCount hexCount
  ring

theorem closure_values :
    hexCount 3 = 37 ∧ starCount 3 = 73 ∧ collision 4 = 136 ∧
    periodic 4 = 1024 ∧ residual 4 = 888 ∧ halfShell 3 = 888 := by
  norm_num [hexCount, starCount, collision, periodic, residual, halfShell]

-- Explicit geometric finite audit, including ordered diagonal/self pairs.
abbrev CubePoint := Fin 4 × Fin 4 × Fin 4
abbrev CubePair := CubePoint × CubePoint

def project (p : CubePoint) : ℤ × ℤ :=
  ((p.1.val : ℤ) - (p.2.2.val : ℤ),
   (p.2.1.val : ℤ) - (p.2.2.val : ℤ))

def exactPairs : Finset CubePair :=
  Finset.univ.filter (fun p => project p.1 = project p.2)

def periodicPairs : Finset CubePair :=
  Finset.univ.filter (fun p => (project p.1).1 % 4 = (project p.2).1 % 4)

theorem exact_subset_periodic : exactPairs ⊆ periodicPairs := by
  intro p hp
  have he : project p.1 = project p.2 := (Finset.mem_filter.mp hp).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he]⟩

-- Native finite evaluation is an additional computational audit;
-- the real polynomial theorems above do not depend on it.
theorem exact_pairs_count : exactPairs.card = 136 := by decide +kernel
theorem periodic_pairs_count : periodicPairs.card = 1024 := by decide +kernel
theorem geometric_residual_count : (periodicPairs \ exactPairs).card = 888 := by
  rw [Finset.card_sdiff_of_subset exact_subset_periodic, periodic_pairs_count,
    exact_pairs_count]

#print axioms bridge_factorization
#print axioms bridge_unique_positive
#print axioms closure_values
#print axioms geometric_residual_count

end ROVGRID.CubicProjectionClosure
end
