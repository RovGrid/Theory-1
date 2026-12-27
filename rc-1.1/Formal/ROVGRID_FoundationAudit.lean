import Mathlib
import ROVGRID_MinimalKernel
import ROVGRID_AffineCubeE8
import ROVGRID_BooleanDistinction
import ROVGRID_Euler_Totient

/- ROVGRID_FoundationAudit | Theory-1 | 0069dcf796026b29b54115be67eb3cbdb5ef85bf | ROVGRID_FoundationAudit.lean | historical check 49104890823 -/
section
/-! A conditional unification, with explicit assumptions and countermodels
to selection from binary distinction alone. -/
namespace ROVGRID.FoundationAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open ROVGRID.BooleanDistinction

-- Family, before fixing its arity.
def shellA (A : ℕ) (n : ℚ) : ℚ :=
  ((n+1)^(A+1)-(n-1)^(A+1))/(↑(A-1) : ℚ)
def halfA (A : ℕ) (k : ℚ) : ℚ :=
  shellA A ((↑(A-1) : ℚ)*k)/(↑(A-1) : ℚ)
def volumeA (A : ℕ) (k : ℚ) : ℚ :=
  (↑(A-1) : ℚ)*((↑(A+1) : ℚ)*k)^A

-- The dimension equation and the shell-balance rule are hypotheses,
-- not consequences of 0 ≠ 1.
theorem conditional_closure (A : ℕ) (k : ℚ)
    (hA : 2*(A+1)=2^A) (hk : 0 < k)
    (hc : shellA A ((A:ℚ)*k)+halfA A k=volumeA A k) :
    A=3 ∧ k=2 ∧ volumeA A k=1024 ∧ halfA A k=136 ∧
      shellA A ((A:ℚ)*k)=888 := by
  have ha := (ROVGRID.AffineCubeE8.affine_dimension_lock A).mp hA
  subst A
  have hc' : ROVGRID.MinimalKernel.shell ((ROVGRID.MinimalKernel.arity:ℚ)*k)+
      ROVGRID.MinimalKernel.halfShell k=ROVGRID.MinimalKernel.volume k := by
    simpa [shellA,halfA,volumeA,ROVGRID.MinimalKernel.shell,
      ROVGRID.MinimalKernel.halfShell,ROVGRID.MinimalKernel.volume,
      ROVGRID.MinimalKernel.source,ROVGRID.MinimalKernel.arity,
      ROVGRID.MinimalKernel.dimension,ROVGRID.MinimalKernel.binary] using hc
  have h2 := (ROVGRID.MinimalKernel.positive_closure k hk).mp hc'
  have hk2 : k=2 := by
    simpa [ROVGRID.MinimalKernel.binary,ROVGRID.MinimalKernel.arity,
      ROVGRID.MinimalKernel.source] using h2
  rw [hk2]
  norm_num [shellA,halfA,volumeA]

-- The same binary alphabet permits arbitrary numbers of coordinates.
theorem binary_cardinality (n : ℕ) :
    Fintype.card (Fin n → Bool) = 2^n := by simp

theorem distinct_binary_sizes :
    Fintype.card (Fin 1 → Bool) = 2 ∧
    Fintype.card (Fin 2 → Bool) = 4 := by decide

-- Reverse the constant term in the quadratic factor.
-- All ten coordinates and the same four pairs are preserved.
def alternative (x : ℕ) : Bool :=
  !(x.testBit 0) && !(x.testBit 1) && !(quadratic x)
def altMasks : List ℕ :=
  [12,13,14,15,48,49,50,51,192,193,194,195,768,769,770,771]
def altANF (x : ℕ) : Bool :=
  altMasks.foldl (fun acc m => acc != monomial m x) false

theorem alternative_weight : (states.filter alternative).length=120 := by decide +kernel
theorem alternative_complement :
    (states.filter (fun x => !alternative x)).length=904 := by decide +kernel
theorem alternative_anf_agrees :
    (states.all (fun x => altANF x == alternative x))=true := by decide +kernel
theorem alternative_masks_distinct : altMasks.Nodup := by decide +kernel
theorem alternative_degree :
    (altMasks.map monomialDegree).foldl max 0=4 := by decide +kernel
theorem weight_not_selected :
    (states.filter distinction).length ≠ (states.filter alternative).length := by
  rw [support_count,alternative_weight]
  decide

-- One statement connecting already verified domains, conditional on
-- the explicit dimension and shell selection rules.
theorem foundation_bridge (A : ℕ) (k : ℚ)
    (hA : 2*(A+1)=2^A) (hk : 0 < k)
    (hc : shellA A ((A:ℚ)*k)+halfA A k=volumeA A k) :
    A=3 ∧ k=2 ∧ volumeA A k=1024 ∧ halfA A k=136 ∧
    shellA A ((A:ℚ)*k)=888 ∧
    (states.filter distinction).length=136 ∧
    (states.filter (fun x => !distinction x)).length=888 ∧
    Nat.totient 136=Fintype.card ROVGRID.EulerTotient.Codon ∧
    Nat.totient 888=ROVGRID.EulerTotient.mutationEdges.card ∧
    Nat.totient 1024 - Nat.totient 136 - Nat.totient 888=160 := by
  obtain ⟨ha,hk2,hv,hh,hs⟩ := conditional_closure A k hA hk hc
  exact ⟨ha,hk2,hv,hh,hs,support_count,complement_count,
    ROVGRID.EulerTotient.codon_totient_bridge,
    ROVGRID.EulerTotient.mutation_totient_bridge,
    ROVGRID.EulerTotient.euler_deficit⟩

#print axioms conditional_closure
#print axioms binary_cardinality
#print axioms distinct_binary_sizes
#print axioms alternative_weight
#print axioms alternative_complement
#print axioms alternative_anf_agrees
#print axioms alternative_masks_distinct
#print axioms alternative_degree
#print axioms weight_not_selected
#print axioms foundation_bridge
end ROVGRID.FoundationAudit
end
