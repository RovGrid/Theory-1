import Mathlib
import ROVGRID_Foundation2

/- ROVGRID_NecessitySearch | Theory-1 | 0069dcf796026b29b54115be67eb3cbdb5ef85bf | ROVGRID_NecessitySearch.lean | historical check 49104890823 -/
section
namespace ROVGRID.NecessitySearch
set_option maxHeartbeats 0

-- The overlap of two distinct coordinate generators in A binary
-- coordinates has 2^(A-2) points when A >= 2.
-- This numeric condition is the overlap parity test, not yet a
-- formal general proof of all generator inner products.
def overlapEven (A : ℕ) : Prop := 2 ≤ A ∧ Even (2^(A-2) : ℕ)

theorem overlap_even_iff (A : ℕ) : overlapEven A ↔ 3 ≤ A := by
  unfold overlapEven
  constructor
  · rintro ⟨hA,hE⟩
    by_contra h
    have he : A=2 := by omega
    subst A
    norm_num at hE
  · intro h
    refine ⟨by omega,?_⟩
    have he : A-2=(A-3)+1 := by omega
    rw [he,pow_succ]
    exact ⟨2^(A-3),by ring⟩

theorem least_even_overlap :
    overlapEven 3 ∧ ∀ A : ℕ, overlapEven A → 3 ≤ A :=
  ⟨(overlap_even_iff 3).mpr (by decide),fun A h => (overlap_even_iff A).mp h⟩

theorem square_scale (k : ℚ) (hk : 0 < k) :
    128*k^3=256*k^2 ↔ k=2 := by
  constructor
  · intro h
    have hz : (128*k^2)*(k-2)=0 := by nlinarith [h]
    rcases mul_eq_zero.mp hz with h0|h0
    · have hp : 0 < 128*k^2 := by positivity
      linarith
    · linarith
  · rintro rfl
    norm_num

theorem triangle_scale (k : ℚ) (hk : 0 < k) :
    16*k^3+4*k=32*k^2+4*k ↔ k=2 := by
  constructor
  · intro h
    have hz : (16*k^2)*(k-2)=0 := by nlinarith [h]
    rcases mul_eq_zero.mp hz with h0|h0
    · have hp : 0 < 16*k^2 := by positivity
      linarith
    · linarith
  · rintro rfl
    norm_num

theorem equivalent_scale_rules (k : ℚ) (hk : 0 < k) :
    (128*k^3=256*k^2 ↔ 16*k^3+4*k=32*k^2+4*k) ∧
    (128*k^3=256*k^2 ↔
      ROVGRID.MinimalKernel.shell (3*k)+ROVGRID.MinimalKernel.halfShell k=
      ROVGRID.MinimalKernel.volume k) := by
  have hs := ROVGRID.MinimalKernel.positive_closure k hk
  have hs' : ROVGRID.MinimalKernel.shell (3*k)+ROVGRID.MinimalKernel.halfShell k=
      ROVGRID.MinimalKernel.volume k ↔ k=2 := by
    simpa [ROVGRID.MinimalKernel.arity,ROVGRID.MinimalKernel.binary,ROVGRID.MinimalKernel.source] using hs
  exact ⟨(square_scale k hk).trans (triangle_scale k hk).symm,
    (square_scale k hk).trans hs'.symm⟩

#print axioms overlap_even_iff
#print axioms least_even_overlap
#print axioms square_scale
#print axioms triangle_scale
#print axioms equivalent_scale_rules
end ROVGRID.NecessitySearch
end
