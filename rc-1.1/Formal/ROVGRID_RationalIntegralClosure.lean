import Mathlib
import ROVGRID_SingleClosure

/- ROVGRID_RationalIntegralClosure | Theory-1 | 0069dcf796026b29b54115be67eb3cbdb5ef85bf | ROVGRID_RationalIntegralClosure.lean | historical check 49104890823 -/
section
namespace ROVGRID.RationalIntegralClosure

open MeasureTheory intervalIntegral
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
noncomputable section

-- Primitive unit and the dimension selected by the existing SingleClosure theorem.
def sZ (a : ℤ) : ℤ := 2*a
def bZ (a : ℤ) : ℤ := 1+sZ a
def cZ (a : ℤ) : ℤ := 1+a*bZ a
def fZ (a : ℤ) : ℤ := bZ a*cZ a-sZ a

def iB (a : ℝ) : ℝ := 1+∫ _x in (0:ℝ)..(2*a), (1:ℝ)
def iC (a : ℝ) : ℝ := 1+∫ x in (0:ℝ)..(2*a), x+1/2
def iF (a : ℝ) : ℝ :=
  (∫ _x in (0:ℝ)..iB a, iC a)-(∫ _x in (0:ℝ)..(2*a), (1:ℝ))

theorem integral_B (a : ℝ) : iB a = 1+2*a := by
  simp [iB, intervalIntegral.integral_const, smul_eq_mul]

theorem integral_C (a : ℝ) : iC a = 1+a*(2*a+1) := by
  unfold iC
  have h1 : IntervalIntegrable (fun x : ℝ => x) volume 0 (2*a) :=
    continuous_id.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun _ : ℝ => (1:ℝ)/2) volume 0 (2*a) :=
    continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_add h1 h2, integral_id, intervalIntegral.integral_const]
  simp [smul_eq_mul]
  ring

theorem integral_F (a : ℝ) : iF a = (1+2*a)*(1+a*(2*a+1))-2*a := by
  simp only [iF, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    integral_B, integral_C]

theorem integral_bridge (a : ℤ) :
    iB (a:ℝ) = (bZ a:ℝ) ∧ iC (a:ℝ) = (cZ a:ℝ) ∧
    iF (a:ℝ) = (fZ a:ℝ) := by
  rw [integral_B, integral_C, integral_F]
  refine ⟨?_,?_,?_⟩ <;> simp only [bZ,cZ,fZ,sZ,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_one,Int.cast_ofNat] <;> ring

-- The residual condition is stated openly, not inferred from bare distinction.
def Source (a S J : ℤ) : Prop :=
  0 < S ∧ 0 < J ∧ fZ a*S+sZ a=cZ a*J

def stepS (a : ℤ) : ℤ := cZ a / 2
def stepJ (a : ℤ) : ℤ := fZ a / 2

def indexCondition (a S J n : ℤ) : Prop :=
  0 ≤ n ∧ S=stepS a*n+1 ∧ J=stepJ a*n+bZ a

-- Exhaustive, not sampled. No independent sequence coefficients in the statement.
theorem all_solutions (S J : ℤ) :
    Source 3 S J ↔ ∃ n : ℤ, indexCondition 3 S J n := by
  change (0 < S ∧ 0 < J ∧ 148*S+6=22*J) ↔
    ∃ n : ℤ, 0 ≤ n ∧ S=11*n+1 ∧ J=74*n+7
  constructor
  · rintro ⟨hS,hJ,h⟩
    refine ⟨7*J-47*S-2, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨n,hn,hs,hj⟩
    exact ⟨by omega,by omega,by omega⟩

theorem unique_index (S J : ℤ) (h : Source 3 S J) :
    ∃! n : ℤ, indexCondition 3 S J n := by
  obtain ⟨n,hn⟩ := (all_solutions S J).mp h
  refine ⟨n,hn,?_⟩
  intro m hm
  change 0 ≤ n ∧ S=11*n+1 ∧ J=74*n+7 at hn
  change 0 ≤ m ∧ S=11*m+1 ∧ J=74*m+7 at hm
  omega

def Q (n : ℤ) : ℝ :=
  ((fZ 3:ℝ)*((stepS 3:ℝ)*(n:ℝ)+1)) /
    ((bZ 3:ℝ)*((stepJ 3:ℝ)*(n:ℝ)+(bZ 3:ℝ)))

theorem solution_ratio (S J n : ℤ) (h : indexCondition 3 S J n) :
    ((fZ 3:ℝ)*(S:ℝ))/((bZ 3:ℝ)*(J:ℝ)) = Q n := by
  rcases h with ⟨_,hs,hj⟩
  subst S
  subst J
  simp [Q]

theorem Q_eval (n : ℤ) :
    Q n = (1628*(n:ℝ)+148)/(518*(n:ℝ)+49) := by
  norm_num [Q,stepS,stepJ,fZ,cZ,bZ,sZ]
  congr 1 <;> ring

theorem Q_strict (m n : ℤ) (hm : 0 ≤ m) (h : m < n) : Q m < Q n := by
  have hm' : (0:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have h' : (m:ℝ) < (n:ℝ) := by exact_mod_cast h
  rw [Q_eval,Q_eval]
  apply (div_lt_div_iff₀ (by linarith : 0 < 518*(m:ℝ)+49)
    (by linarith : 0 < 518*(n:ℝ)+49)).2
  nlinarith

theorem Q_le (m n : ℤ) (hm : 0 ≤ m) (h : m ≤ n) : Q m ≤ Q n := by
  rcases lt_or_eq_of_le h with hlt|he
  · exact (Q_strict m n hm hlt).le
  · subst n
    exact le_rfl

-- The index is selected by the pi threshold, not stipulated.
theorem pi_cutoff (n : ℤ) (hn : 0 ≤ n) : Q n < Real.pi ↔ n ≤ 9 := by
  have h9 : Q 9 < Real.pi := by
    rw [Q_eval]
    have hp := Real.pi_gt_d20
    norm_num
    linarith
  have h10 : Real.pi < Q 10 := by
    rw [Q_eval]
    have hp := Real.pi_lt_d20
    norm_num
    linarith
  constructor
  · intro h
    by_contra hn'
    have hle : (10:ℤ) ≤ n := by omega
    exact (not_lt_of_ge (le_trans h10.le (Q_le 10 n (by norm_num) hle))) h
  · intro h
    exact lt_of_le_of_lt (Q_le n 9 hn h) h9

theorem selected_value : Q 9 = (14800:ℝ)/4711 := by
  rw [Q_eval]
  norm_num

theorem maximal_below_pi (n : ℤ) (hn : 0 ≤ n) (hpi : Q n < Real.pi) :
    Q n ≤ Q 9 ∧ (Q n = Q 9 ↔ n=9) := by
  have hle := (pi_cutoff n hn).mp hpi
  refine ⟨Q_le n 9 hn hle,?_⟩
  constructor
  · intro he
    by_contra hne
    have hlt : n < 9 := by omega
    exact (ne_of_lt (Q_strict n 9 hn hlt)) he
  · intro he
    rw [he]

-- Link the existing verified core, rather than adding a dimension axiom.
theorem source_from_selected_core (A : ℕ) (k : ℚ) (hA : 2 ≤ A) (hk : 1 ≤ k)
    (hc : ROVGRID.FoundationAudit.shellA A ((A:ℚ)*k)+
      ROVGRID.FoundationAudit.halfA A k=ROVGRID.FoundationAudit.volumeA A k)
    (S J : ℤ) :
    Source (A:ℤ) S J ↔ ∃ n : ℤ, indexCondition (A:ℤ) S J n := by
  have ha := ((ROVGRID.SingleClosure.single_closure A k hA hk).mp hc).1
  subst A
  exact all_solutions S J

theorem index_from_selected_core (A : ℕ) (k : ℚ) (hA : 2 ≤ A) (hk : 1 ≤ k)
    (hc : ROVGRID.FoundationAudit.shellA A ((A:ℚ)*k)+
      ROVGRID.FoundationAudit.halfA A k=ROVGRID.FoundationAudit.volumeA A k)
    (n : ℤ) (hn : 0 ≤ n) :
    Q n < Real.pi ↔ n ≤ (A:ℤ)^2 := by
  have ha := ((ROVGRID.SingleClosure.single_closure A k hA hk).mp hc).1
  subst A
  simpa using pi_cutoff n hn

-- A different residual is possible unless the source condition is imposed.
theorem residual_not_forced :
    0 < (4:ℤ) ∧ 0 < (27:ℤ) ∧ fZ 3*4+2=cZ 3*27 ∧ ¬ Source 3 4 27 := by
  norm_num [Source,fZ,cZ,bZ,sZ]

#print axioms integral_B
#print axioms integral_C
#print axioms integral_F
#print axioms integral_bridge
#print axioms all_solutions
#print axioms unique_index
#print axioms solution_ratio
#print axioms Q_eval
#print axioms Q_strict
#print axioms Q_le
#print axioms pi_cutoff
#print axioms selected_value
#print axioms maximal_below_pi
#print axioms source_from_selected_core
#print axioms index_from_selected_core
#print axioms residual_not_forced

end
end ROVGRID.RationalIntegralClosure
end
