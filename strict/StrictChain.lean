import ROVGRID_GeometricAtlas
import ROVGRID_V13_ClosureAudit

namespace ROVGRID.StrictCandidate
open ROVGRID

/-- Canonical choice from the existing dyadic generator. No independent
triangular matching hypothesis is needed for this constructed parameter. -/
def canonicalN (A : ℕ) (k : ℚ) : ℚ := (2 : ℚ)^A * k

theorem derived_triangular (A : ℕ) (k : ℚ)
    (h : SingleClosure.SingleAdmissible A k) :
    canonicalN A k = 16 ∧
    DynamicClosure.q (canonicalN A k) = FoundationAudit.halfA A k := by
  obtain ⟨ha,hk,hbal⟩ := h
  obtain ⟨hA,hK⟩ := (SingleClosure.single_closure A k ha hk).mp hbal
  subst A
  subst k
  norm_num [canonicalN, DynamicClosure.q, FoundationAudit.halfA, FoundationAudit.shellA]

/-- The cyclotomic matching holds for the explicitly constructed radix. -/
theorem derived_cyclotomic (A : ℤ) :
    (3*A+1)^2+(3*A+1)+1=3*(3*A^2+3*A+1) := by
  have h : (3 : ℤ) = 1+1+1 := rfl
  rw [h]
  simp only [pow_two, add_mul, mul_add, mul_one, one_mul]
  simp only [add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm]

/-- Compatibility, not a derivation of the common-reading selection rule:
the canonical box supplies the witnesses of both radix equations. -/
theorem derived_face_compatibility (A : ℕ) (k : ℚ)
    (h : SingleClosure.SingleAdmissible A k) :
    let n := canonicalN A k
    let y := GeometricAtlas.boxY n
    let z := GeometricAtlas.boxZ n
    y^2+6*y=y*z ∧ 2*n^2+8=y*z := by
  have hn := (derived_triangular A k h).1
  dsimp
  rw [hn]
  norm_num [GeometricAtlas.boxY, GeometricAtlas.boxZ, DynamicClosure.x, DynamicClosure.z]

/-- From the admitted shell alone, the constructed parameter and box close.
This does not assert that the shell family follows from bare distinction. -/
theorem constructed_chain (A : ℕ) (k : ℚ)
    (h : SingleClosure.SingleAdmissible A k) :
    A=3 ∧ k=2 ∧ canonicalN A k=16 ∧
    GeometricAtlas.boxX (canonicalN A k)=8 ∧
    GeometricAtlas.boxY (canonicalN A k)=20 ∧
    GeometricAtlas.boxZ (canonicalN A k)=26 ∧
    GeometricAtlas.boxArea (canonicalN A k)=888 := by
  have hn := (derived_triangular A k h).1
  obtain ⟨ha,hk,hbal⟩ := h
  obtain ⟨hA,hK⟩ := (SingleClosure.single_closure A k ha hk).mp hbal
  rw [hn]
  exact ⟨hA,hK,rfl,GeometricAtlas.box_dimensions.1,
    GeometricAtlas.box_dimensions.2.1,
    GeometricAtlas.box_dimensions.2.2.1,
    GeometricAtlas.box_dimensions.2.2.2.1⟩

#print axioms derived_triangular
#print axioms derived_cyclotomic
#print axioms derived_face_compatibility
#print axioms constructed_chain
end ROVGRID.StrictCandidate
