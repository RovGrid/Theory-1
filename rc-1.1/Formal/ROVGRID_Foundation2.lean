import Mathlib
import ROVGRID_AffineCubeE8
import ROVGRID_FoundationAudit
import ROVGRID_ParityLock
import ROVGRID_BooleanLowerBound
import ROVGRID_HopfEnumeration

/- ROVGRID_Foundation2 | Theory-1 | 0069dcf796026b29b54115be67eb3cbdb5ef85bf | ROVGRID_Foundation2.lean | historical check 49104890823 -/
section
/-! ROVGRID Foundation 2.0 release candidate.
    Self-duality of the actual affine evaluation space implies the
    dimension equation, rather than assuming that equation separately.
    The shell selection rule and affine family remain explicit assumptions. -/
namespace ROVGRID.Foundation2
open BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
noncomputable section

abbrev K := ZMod 2
abbrev Cube (A : ℕ) := Fin A → K
abbrev Coeff (A : ℕ) := Option (Fin A) → K
abbrev Ambient (A : ℕ) := Cube A → K

def eval (A : ℕ) (c : Coeff A) (x : Cube A) : K :=
  c none + ∑ i : Fin A, c (some i) * x i

def affineEval (A : ℕ) : Coeff A →ₗ[K] Ambient A where
  toFun := eval A
  map_add' := by
    intro c d
    funext x
    simp [eval,Pi.add_apply,add_mul,Finset.sum_add_distrib]; abel
  map_smul' := by
    intro r c
    funext x
    simp [eval,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_add,
      Finset.mul_sum,mul_assoc]

theorem affine_eval_injective (A : ℕ) : Function.Injective (affineEval A) := by
  intro c d h
  have h0 : c none = d none := by
    have hz := congrFun h (0 : Cube A)
    change eval A c 0 = eval A d 0 at hz
    simpa [eval] using hz
  funext j
  cases j with
  | none => exact h0
  | some i =>
    let x : Cube A := fun j => if j=i then 1 else 0
    have hi := congrFun h x
    change eval A c x = eval A d x at hi
    simp [eval,x,mul_ite,h0] at hi
    exact hi

def affineCode (A : ℕ) : Submodule K (Ambient A) := (affineEval A).range

theorem affine_dimension (A : ℕ) :
    Module.finrank K (affineCode A) = A+1 := by
  rw [affineCode,LinearMap.finrank_range_of_inj (affine_eval_injective A)]
  simp [Module.finrank_pi]

theorem ambient_dimension (A : ℕ) :
    Module.finrank K (Ambient A) = 2^A := by
  simp [Ambient,Cube,Module.finrank_pi,Fintype.card_fun,ZMod.card]

def dotForm (A : ℕ) : LinearMap.BilinForm K (Ambient A) :=
  Matrix.toBilin' (1 : Matrix (Cube A) (Cube A) K)

theorem dot_nondegenerate (A : ℕ) : (dotForm A).Nondegenerate := by
  unfold dotForm
  apply LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr
  simp

def SelfDualAffine (A : ℕ) : Prop :=
  affineCode A = (dotForm A).orthogonal (affineCode A)

theorem self_duality_dimension_equation (A : ℕ) (h : SelfDualAffine A) :
    2*(A+1)=2^A := by
  have hd := LinearMap.BilinForm.finrank_orthogonal (dot_nondegenerate A) (affineCode A)
  unfold SelfDualAffine at h
  rw [← h,affine_dimension,ambient_dimension] at hd
  omega

theorem self_duality_selects_three (A : ℕ) (h : SelfDualAffine A) : A=3 :=
  (ROVGRID.AffineCubeE8.affine_dimension_lock A).mp
    (self_duality_dimension_equation A h)

theorem self_dual_shell_closure (A : ℕ) (k : ℚ) (h : SelfDualAffine A)
    (hk : 0 < k)
    (hc : ROVGRID.FoundationAudit.shellA A ((A:ℚ)*k)+
      ROVGRID.FoundationAudit.halfA A k=ROVGRID.FoundationAudit.volumeA A k) :
    A=3 ∧ k=2 ∧ ROVGRID.FoundationAudit.volumeA A k=1024 ∧
      ROVGRID.FoundationAudit.halfA A k=136 ∧
      ROVGRID.FoundationAudit.shellA A ((A:ℚ)*k)=888 :=
  ROVGRID.FoundationAudit.conditional_closure A k
    (self_duality_dimension_equation A h) hk hc

theorem gram_euler_bridge :
    (ROVGRID.ParityLock.points.filter (fun x => ROVGRID.ParityLock.gramQ x == 0)).length=136 ∧
    ((List.range 1024).filter (ROVGRID.ParityLock.gated ROVGRID.ParityLock.gramQ)).length=136 ∧
    ((List.range 1024).filter (fun x => !(ROVGRID.ParityLock.gated ROVGRID.ParityLock.gramQ x))).length=888 ∧
    Nat.totient 136=Fintype.card ROVGRID.EulerTotient.Codon ∧
    Nat.totient 888=ROVGRID.EulerTotient.mutationEdges.card ∧
    Nat.totient 1024-Nat.totient 136-Nat.totient 888=ROVGRID.HopfEnumeration.rows.length := by
  refine ⟨ROVGRID.ParityLock.parity_lock.1,ROVGRID.ParityLock.parity_lock.2.1,
    ROVGRID.ParityLock.parity_lock.2.2,ROVGRID.EulerTotient.codon_totient_bridge,
    ROVGRID.EulerTotient.mutation_totient_bridge,?_⟩
  rw [ROVGRID.EulerTotient.euler_deficit,ROVGRID.HopfEnumeration.row_count]

theorem rank_polynomial (x : ℚ) :
    (160*x-(ROVGRID.Hopf160Concrete.P.rank:ℚ))*
      (160*x-(ROVGRID.Hopf160Concrete.Q.rank:ℚ))=0 ↔ (320*x-73)^2=1 := by
  rw [ROVGRID.Hopf160Concrete.rank_P,ROVGRID.Hopf160Concrete.rank_Q]
  push_cast
  constructor <;> intro h <;> nlinarith

-- Joint certificate: the mathematical selection assumptions are displayed,
-- not hidden as axioms. This is not a claim of physical completeness.
theorem foundation2 (A : ℕ) (k : ℚ) (h : SelfDualAffine A)
    (hk : 0 < k)
    (hc : ROVGRID.FoundationAudit.shellA A ((A:ℚ)*k)+
      ROVGRID.FoundationAudit.halfA A k=ROVGRID.FoundationAudit.volumeA A k) :
    A=3 ∧ k=2 ∧ ROVGRID.FoundationAudit.volumeA A k=1024 ∧
    ROVGRID.FoundationAudit.halfA A k=136 ∧
    ROVGRID.FoundationAudit.shellA A ((A:ℚ)*k)=888 ∧
    ((List.range 1024).filter (ROVGRID.ParityLock.gated ROVGRID.ParityLock.gramQ)).length=136 ∧
    ((List.range 1024).filter (fun x => !(ROVGRID.ParityLock.gated ROVGRID.ParityLock.gramQ x))).length=888 ∧
    (∀ c : ROVGRID.BooleanLowerBound.Term → ZMod 2,
       ROVGRID.BooleanLowerBound.weight (ROVGRID.BooleanLowerBound.cubicPoly c) ≠ 136) ∧
    Nat.totient 136=Fintype.card ROVGRID.EulerTotient.Codon ∧
    Nat.totient 888=ROVGRID.EulerTotient.mutationEdges.card ∧
    Nat.totient 1024-Nat.totient 136-Nat.totient 888=ROVGRID.HopfEnumeration.rows.length ∧
    ROVGRID.Hopf160Concrete.P.rank=36 ∧ ROVGRID.Hopf160Concrete.Q.rank=37 ∧
    (∀ x : ℚ, (160*x-(ROVGRID.Hopf160Concrete.P.rank:ℚ))*
      (160*x-(ROVGRID.Hopf160Concrete.Q.rank:ℚ))=0 ↔ (320*x-73)^2=1) := by
  obtain ⟨ha,hk2,hv,hh,hs⟩ := self_dual_shell_closure A k h hk hc
  obtain ⟨_,hp,hq,hcod,hmut,hsector⟩ := gram_euler_bridge
  exact ⟨ha,hk2,hv,hh,hs,hp,hq,ROVGRID.BooleanLowerBound.no_degree_three_polynomial,
    hcod,hmut,hsector,ROVGRID.Hopf160Concrete.rank_P,
    ROVGRID.Hopf160Concrete.rank_Q,rank_polynomial⟩

-- Verify existence as well as necessity, in the same evaluation family.
theorem affine_three_orthogonal :
    ∀ c d : Coeff 3, (∑ x : Cube 3, eval 3 c x * eval 3 d x) = 0 := by
  decide +kernel

theorem self_dual_three : SelfDualAffine 3 := by
  unfold SelfDualAffine
  have hle : affineCode 3 ≤ (dotForm 3).orthogonal (affineCode 3) := by
    intro x hx
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro y hy
    obtain ⟨c,rfl⟩ := hx
    obtain ⟨d,rfl⟩ := hy
    change dotForm 3 (eval 3 d) (eval 3 c) = 0
    rw [dotForm,Matrix.toBilin'_apply',Matrix.one_mulVec]
    exact affine_three_orthogonal d c
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [LinearMap.BilinForm.finrank_orthogonal (dot_nondegenerate 3),
    ambient_dimension,affine_dimension]
  norm_num

theorem self_dual_iff_three (A : ℕ) : SelfDualAffine A ↔ A=3 := by
  constructor
  · exact self_duality_selects_three A
  · rintro rfl
    exact self_dual_three

def Admissible (A : ℕ) (k : ℚ) : Prop :=
  SelfDualAffine A ∧ 0 < k ∧
    ROVGRID.FoundationAudit.shellA A ((A:ℚ)*k)+
      ROVGRID.FoundationAudit.halfA A k=ROVGRID.FoundationAudit.volumeA A k

theorem admissible_iff (A : ℕ) (k : ℚ) :
    Admissible A k ↔ A=3 ∧ k=2 := by
  constructor
  · rintro ⟨hd,hk,hc⟩
    exact ⟨(self_dual_shell_closure A k hd hk hc).1,
      (self_dual_shell_closure A k hd hk hc).2.1⟩
  · rintro ⟨rfl,rfl⟩
    refine ⟨self_dual_three,by norm_num,?_⟩
    norm_num [ROVGRID.FoundationAudit.shellA,ROVGRID.FoundationAudit.halfA,
      ROVGRID.FoundationAudit.volumeA]

theorem unique_admissible : ∃! p : ℕ × ℚ, Admissible p.1 p.2 := by
  refine ⟨(3,2),(admissible_iff 3 2).mpr ⟨rfl,rfl⟩,?_⟩
  intro p hp
  obtain ⟨ha,hk⟩ := (admissible_iff p.1 p.2).mp hp
  exact Prod.ext ha hk

-- A precise obstruction to deriving uniqueness of all binary structures
-- merely from a distinguished zero and one.
theorem distinction_not_unique :
    (false ≠ true) ∧ ((0 : K) ≠ 1) ∧
    Fintype.card Bool ≠ Fintype.card (Bool × Bool) := by
  decide

-- A physical identification is a hypothesis, not an output of a
-- purely arithmetic proof. No empirical parameter is built into Lean.
theorem conditional_gap (weak cabibbo : ℚ)
    (hw : weak=(ROVGRID.Hopf160Concrete.Q.rank:ℚ)/160)
    (hc : cabibbo=(ROVGRID.Hopf160Concrete.P.rank:ℚ)/160) :
    weak-cabibbo=1/160 := by
  rw [hw,hc,ROVGRID.Hopf160Concrete.rank_Q,ROVGRID.Hopf160Concrete.rank_P]
  norm_num

#print axioms affine_three_orthogonal
#print axioms self_dual_three
#print axioms self_dual_iff_three
#print axioms admissible_iff
#print axioms unique_admissible
#print axioms distinction_not_unique
#print axioms conditional_gap

#print axioms affine_eval_injective
#print axioms affine_dimension
#print axioms ambient_dimension
#print axioms dot_nondegenerate
#print axioms self_duality_dimension_equation
#print axioms self_duality_selects_three
#print axioms self_dual_shell_closure
#print axioms gram_euler_bridge
#print axioms rank_polynomial
#print axioms foundation2
end
end ROVGRID.Foundation2
end
