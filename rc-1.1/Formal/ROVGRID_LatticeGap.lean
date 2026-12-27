import Mathlib
import Archive.Wiedijk100Theorems.PerfectNumbers
import ROVGRID_SingleClosure

/- ROVGRID_LatticeGap | Theory-1 | 0069dcf796026b29b54115be67eb3cbdb5ef85bf | ROVGRID_LatticeGap.lean | historical check 49104890823 -/
section
namespace ROVGRID.LatticeGap
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 0
noncomputable section

def B (a : ℕ) := 2*a+1
def C (a : ℕ) := 1+a*B a
def F (a : ℕ) := (a+1)*(4*a^2+1)
def L (a : ℕ) := F a / Nat.gcd (F a) (C a)
def N (a t : ℕ) := F a+C a*t
def D (a t : ℕ) := B a^2+B a*t

theorem source_identity (a : ℕ) : F a+2*a=B a*C a := by
  simp only [F,C,B]
  ring

theorem gcd_period (a : ℕ) : Nat.gcd (F a) (C a) = Nat.gcd (a+1) 2 := by
  have h1 : 2*a ≤ B a*C a := by rw [← source_identity]; omega
  have hf : F a=B a*C a-2*a := by rw [← source_identity]; omega
  rw [hf, Nat.gcd_comm (B a*C a-2*a) (C a), Nat.gcd_mul_right_sub_right h1, Nat.gcd_comm (C a) (2*a)]
  have hc : C a=2*a*a+(a+1) := by simp only [C,B]; ring
  rw [hc, Nat.gcd_add_left_right_of_dvd (a+1) (dvd_mul_right (2*a) a)]
  rw [Nat.gcd_comm (2*a) (a+1)]
  have h2 : 2 ≤ 2*(a+1) := by omega
  have ha : 2*a=2*(a+1)-2 := by omega
  rw [ha, Nat.gcd_mul_right_sub_right h2]

theorem invariant (a t : ℕ) : C a*D a t=B a*N a t+B a*(2*a) := by
  simp only [C,D,B,N,F]
  ring

theorem period (a : ℕ) : 0 < L a := by
  have hf : 0 < F a := by unfold F; positivity
  unfold L
  exact Nat.div_gcd_pos_of_pos_left _ hf

theorem preservation_iff (a t : ℕ) : F a ∣ N a t ↔ L a ∣ t := by
  let g := Nat.gcd (F a) (C a)
  have hf : 0 < F a := by unfold F; positivity
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hf
  have hF : g ∣ F a := Nat.gcd_dvd_left _ _
  have hC : g ∣ C a := Nat.gcd_dvd_right _ _
  have hCt : g ∣ C a*t := dvd_mul_of_dvd_left hC t
  have hc : Nat.Coprime (F a/g) (C a/g) :=
    Nat.coprime_div_gcd_div_gcd hg
  have he : (C a*t)/g = (C a/g)*t := by
    rw [Nat.mul_comm (C a) t, Nat.mul_div_assoc t hC, Nat.mul_comm t]
  unfold N L
  change (F a ∣ F a+C a*t) ↔ F a/g ∣ t
  rw [Nat.dvd_add_self_left, ← Nat.div_dvd_div_iff_right hF hCt, he]
  exact hc.dvd_mul_left

def Q (a t : ℕ) : ℝ := (N a t : ℝ)/(D a t : ℝ)
theorem strictly_increasing (a u v : ℕ) (ha : 0 < a) (huv : u < v) :
    Q a u < Q a v := by
  have hdu : 0 < (D a u : ℝ) := by unfold D B; positivity
  have hdv : 0 < (D a v : ℝ) := by unfold D B; positivity
  have hs : (F a : ℝ)+2*(a:ℝ)=(B a : ℝ)*(C a : ℝ) := by
    exact_mod_cast source_identity a
  have hv : 0 < (v:ℝ)-(u:ℝ) := by exact sub_pos.mpr (by exact_mod_cast huv)
  have hb : 0 < (B a : ℝ) := by unfold B; positivity
  have haa : 0 < (a : ℝ) := by exact_mod_cast ha
  have he : (N a v : ℝ)*(D a u : ℝ)-(N a u : ℝ)*(D a v : ℝ) =
      (B a : ℝ)*((B a : ℝ)*(C a : ℝ)-F a)*((v:ℝ)-(u:ℝ)) := by
    unfold N D
    push_cast
    ring
  have hh : 0 < (B a : ℝ)*(C a : ℝ)-F a := by linarith
  have hp := mul_pos (mul_pos hb hh) hv
  rw [← he] at hp
  unfold Q
  exact (div_lt_div_iff₀ hdu hdv).2 (by linarith)

def crossing (a : ℕ) (tau : ℝ) : ℝ :=
  ((B a : ℝ)^2*tau-F a)/(C a-(B a : ℝ)*tau)
def cutoff (a : ℕ) (tau : ℝ) : ℕ := ⌈crossing a tau⌉₊-1

theorem below_crossing (a t : ℕ) (tau : ℝ)
    (hi : tau < (C a : ℝ)/B a) :
    Q a t < tau ↔ (t : ℝ) < crossing a tau := by
  have hb : 0 < (B a : ℝ) := by unfold B; positivity
  have hd : 0 < (D a t : ℝ) := by unfold D B; positivity
  have hh : 0 < (C a : ℝ)-(B a : ℝ)*tau := by
    have h := (lt_div_iff₀ hb).mp hi
    nlinarith
  unfold Q crossing
  rw [div_lt_iff₀ hd, lt_div_iff₀ hh]
  unfold N D
  push_cast
  constructor <;> intro h <;> nlinarith

theorem crossing_pos (a : ℕ) (tau : ℝ)
    (lo : (F a : ℝ)/(B a : ℝ)^2 < tau)
    (hi : tau < (C a : ℝ)/B a) : 0 < crossing a tau := by
  have hb : 0 < (B a : ℝ) := by unfold B; positivity
  have hn := (div_lt_iff₀ (pow_pos hb 2)).mp lo
  have hh := (lt_div_iff₀ hb).mp hi
  unfold crossing
  apply div_pos <;> nlinarith

theorem cutoff_iff (a t : ℕ) (tau : ℝ)
    (lo : (F a : ℝ)/(B a : ℝ)^2 < tau)
    (hi : tau < (C a : ℝ)/B a) : Q a t < tau ↔ t ≤ cutoff a tau := by
  have hp := Nat.ceil_pos.mpr (crossing_pos a tau lo hi)
  rw [below_crossing a t tau hi, ← Nat.lt_ceil]
  unfold cutoff
  omega

theorem maximal_multiple (r l : ℕ) (hl : 0 < l) :
    l ∣ l*(r/l) ∧ l*(r/l) ≤ r ∧
      (∀ t : ℕ, l ∣ t → t ≤ r → t ≤ l*(r/l)) := by
  refine ⟨⟨r/l,rfl⟩,Nat.mul_div_le r l,?_⟩
  rintro t ⟨j,rfl⟩ ht
  have hj : j ≤ r/l := (Nat.le_div_iff_mul_le hl).2 (by simpa [Nat.mul_comm] using ht)
  exact Nat.mul_le_mul_left l hj

def retained (a r : ℕ) : ℕ := L a*(r/L a)

theorem gap (a r : ℕ) :
    r-retained a r=r%L a ∧
    D a r-D a (retained a r)=B a*(r%L a) ∧
    N a r-N a (retained a r)=C a*(r%L a) ∧
    r%L a ≤ L a-1 := by
  have h := Nat.div_add_mod r (L a)
  have hm := Nat.mod_lt r (period a)
  have hr : retained a r+r%L a=r := h
  have hd : D a (retained a r)+B a*(r%L a)=D a r := by
    unfold D
    rw [Nat.add_assoc,← Nat.mul_add,hr]
  have hn : N a (retained a r)+C a*(r%L a)=N a r := by
    unfold N
    rw [Nat.add_assoc,← Nat.mul_add,hr]
  omega

theorem general_gap (a : ℕ) (tau : ℝ)
    (lo : (F a : ℝ)/(B a : ℝ)^2 < tau)
    (hi : tau < (C a : ℝ)/B a) :
    let r := cutoff a tau
    let p := retained a r
    Q a r < tau ∧ (∀ t : ℕ, Q a t < tau → t ≤ r) ∧
    F a ∣ N a p ∧ Q a p < tau ∧
    (∀ t : ℕ, F a ∣ N a t → Q a t < tau → t ≤ p) ∧
    r-p=r%L a ∧ D a r-D a p=B a*(r%L a) ∧
    N a r-N a p=C a*(r%L a) ∧ r%L a ≤ L a-1 := by
  dsimp only
  let r := cutoff a tau
  have hm := maximal_multiple r (L a) (period a)
  refine ⟨(cutoff_iff a r tau lo hi).2 le_rfl,
    fun t ht => (cutoff_iff a t tau lo hi).1 ht,
    (preservation_iff a (retained a r)).2 hm.1,
    (cutoff_iff a (retained a r) tau lo hi).2 hm.2.1,?_,gap a r⟩
  intro t ht hq
  exact hm.2.2 t ((preservation_iff a t).1 ht) ((cutoff_iff a t tau lo hi).1 hq)

theorem selected_pi : Q 3 670 < Real.pi ∧ Real.pi < Q 3 671 := by
  constructor
  · have hp := Real.pi_gt_d20
    norm_num [Q,N,D,B,C,F]
    linarith
  · have hp := Real.pi_lt_d20
    norm_num [Q,N,D,B,C,F]
    linarith

theorem pi_cutoff_exact : cutoff 3 Real.pi=670 := by
  have hlo : (F 3 : ℝ)/(B 3 : ℝ)^2 < Real.pi := by
    have hp := Real.pi_gt_d20
    norm_num [F,B]
    linarith
  have hhi : Real.pi < (C 3 : ℝ)/B 3 := by
    have hp := Real.pi_lt_d20
    norm_num [C,B]
    linarith
  have h1 := (cutoff_iff 3 670 Real.pi hlo hhi).1 selected_pi.1
  have h2 : ¬671 ≤ cutoff 3 Real.pi := by
    intro h
    exact (not_lt_of_ge selected_pi.2.le) ((cutoff_iff 3 671 Real.pi hlo hhi).2 h)
  omega

theorem selected_gap : L 3=74 ∧ retained 3 670=666 ∧
    N 3 670=14888 ∧ D 3 670=4739 ∧ N 3 666=14800 ∧ D 3 666=4711 ∧
    D 3 670-D 3 666=28 ∧ N 3 670-N 3 666=88 := by decide

-- Evenness of the actual pi gap is a conclusion, not a hypothesis.
theorem parity_at_pi : Even (cutoff 3 Real.pi % L 3) := by
  rw [pi_cutoff_exact]
  decide

theorem primitive_index_even (t : ℕ) (h : Nat.Coprime (N 3 t) (D 3 t)) :
    Even t := by
  change Nat.gcd (148+22*t) (49+7*t)=1 at h
  by_contra he
  have hodd : t % 2 = 1 := by
    by_contra hn
    apply he
    refine ⟨t / 2, ?_⟩
    omega
  have hnd : 2 ∣ 148+22*t := by omega
  have hdd : 2 ∣ 49+7*t := by omega
  have hg := Nat.dvd_gcd hnd hdd
  rw [h] at hg
  norm_num at hg

theorem primitive_gap_even (t : ℕ) (h : Nat.Coprime (N 3 t) (D 3 t)) :
    Even (t % L 3) := by
  have ht := primitive_index_even t h
  change Even (t % 74)
  obtain ⟨j, hj⟩ := ht
  refine ⟨(t % 74) / 2, ?_⟩
  omega

theorem odd_gap_possible : 1 % L 3=1 ∧ ¬ Even (1 % L 3) := by decide

-- Euclid-Euler implies that the odd factor B > 1 is the Mersenne prime.
theorem even_perfect_factor (a k : ℕ) (ha : 0 < a) (hk : Even k)
    (hp : Nat.Perfect (B a*k)) :
    ∃ q : ℕ, 0 < q ∧ (mersenne (q+1)).Prime ∧
      B a=mersenne (q+1) ∧ k=2^q := by
  have he : Even (B a*k) := by
    obtain ⟨j,hj⟩ := hk
    exact ⟨B a*j, by rw [hj]; ring⟩
  obtain ⟨q,hq,heq⟩ :=
    Theorems100.Nat.eq_two_pow_mul_prime_mersenne_of_even_perfect he hp
  have hq0 : 0 < q := Nat.pos_of_ne_zero
    (Theorems100.Nat.ne_zero_of_prime_mersenne q hq)
  have hodd : Odd (B a) := ⟨a,by simp [B]⟩
  have hc : Nat.Coprime (B a) (2^q) := hodd.coprime_two_right.pow_right q
  have hd : B a ∣ 2^q*mersenne (q+1) := by
    rw [← heq]
    exact dvd_mul_right _ _
  have hd' := hc.dvd_of_dvd_mul_left hd
  rcases (Nat.dvd_prime hq).mp hd' with h1|h1
  · simp [B] at h1
    omega
  · refine ⟨q,hq0,hq,h1,?_⟩
    have hpos : 0 < B a := by simp [B]
    apply Nat.eq_of_mul_eq_mul_left hpos
    calc
      B a*k = 2^q*mersenne (q+1) := heq
      _ = B a*2^q := by rw [← h1, Nat.mul_comm]

theorem double_perfect_lock (a k : ℕ) (ha : 0 < a) (hk : Even k)
    (hs : Nat.Perfect (2*a)) (hd : Nat.Perfect (B a*k)) :
    a=3 ∧ k=4 := by
  obtain ⟨q,hq0,_,hb,hkq⟩ := even_perfect_factor a k ha hk hd
  have hpower : 0 < (2:ℕ)^(q+1) := by positivity
  have hsum : B a+1=2^(q+1) := by
    rw [hb]
    unfold mersenne
    omega
  have hdiv : 4 ∣ (2:ℕ)^(q+1) := by
    change 2^2 ∣ (2:ℕ)^(q+1)
    exact pow_dvd_pow 2 (by omega)
  have hao : 2*a%4=2 := by
    rw [← hsum] at hdiv
    simp only [B] at hdiv
    omega
  have hse : Even (2*a) := ⟨a,by omega⟩
  obtain ⟨p,hp,hsp⟩ :=
    Theorems100.Nat.eq_two_pow_mul_prime_mersenne_of_even_perfect hse hs
  have hp0 : 0 < p := Nat.pos_of_ne_zero
    (Theorems100.Nat.ne_zero_of_prime_mersenne p hp)
  have hp1 : p=1 := by
    by_contra hne
    have h4 : 4 ∣ (2:ℕ)^p := by
      change 2^2 ∣ (2:ℕ)^p
      exact pow_dvd_pow 2 (by omega)
    have h4s : 4 ∣ 2*a := by
      rw [hsp]
      exact dvd_mul_of_dvd_left h4 _
    omega
  have ha3 : a=3 := by
    rw [hp1] at hsp
    norm_num [mersenne] at hsp
    omega
  subst a
  have hq2 : q+1=3 := by
    apply Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ))
    simpa [B] using hsum.symm
  have hq' : q=2 := by omega
  exact ⟨rfl,by rw [hkq,hq']; norm_num⟩

theorem perfect_values : Nat.Perfect 6 ∧ Nat.Perfect 28 := by decide

theorem perfect_lock_iff (a k : ℕ) (ha : 0 < a) :
    (Even k ∧ Nat.Perfect (2*a) ∧ Nat.Perfect (B a*k)) ↔
      a=3 ∧ k=4 := by
  constructor
  · rintro ⟨he,hs,hd⟩
    exact double_perfect_lock a k ha he hs hd
  · rintro ⟨rfl,rfl⟩
    decide

theorem pi_double_perfect : Nat.Perfect (2*3) ∧
    Nat.Perfect (D 3 (cutoff 3 Real.pi)-D 3 (retained 3 (cutoff 3 Real.pi))) := by
  rw [pi_cutoff_exact]
  decide

-- The fixed pi crossing produces both perfect numbers without assuming perfection.
theorem foundation_lattice_joint (a : ℕ) (scale : ℚ)
    (ha : 2 ≤ a) (hk : 1 ≤ scale)
    (hc : ROVGRID.FoundationAudit.shellA a ((a:ℚ)*scale) +
          ROVGRID.FoundationAudit.halfA a scale =
          ROVGRID.FoundationAudit.volumeA a scale) :
    a=3 ∧ scale=2 ∧ ROVGRID.Foundation2.SelfDualAffine a ∧
    ROVGRID.FoundationAudit.volumeA a scale=1024 ∧
    ROVGRID.FoundationAudit.halfA a scale=136 ∧
    ROVGRID.FoundationAudit.shellA a ((a:ℚ)*scale)=888 ∧
    2*a=6 ∧ cutoff a Real.pi=670 ∧
    retained a (cutoff a Real.pi)=666 ∧
    cutoff a Real.pi % L a=4 ∧
    D a (cutoff a Real.pi)-D a (retained a (cutoff a Real.pi))=28 ∧
    N a (cutoff a Real.pi)-N a (retained a (cutoff a Real.pi))=88 ∧
    Even (cutoff a Real.pi % L a) ∧
    Nat.Perfect (2*a) ∧
    Nat.Perfect (D a (cutoff a Real.pi)-D a (retained a (cutoff a Real.pi))) := by
  have hd := ROVGRID.SingleClosure.duality_from_shell a scale ha hk hc
  obtain ⟨ha3,hk2⟩ := (ROVGRID.SingleClosure.single_closure a scale ha hk).mp hc
  subst a
  subst scale
  have hv : ROVGRID.FoundationAudit.volumeA 3 2=1024 := by
    norm_num [ROVGRID.FoundationAudit.volumeA]
  have hh : ROVGRID.FoundationAudit.halfA 3 2=136 := by
    norm_num [ROVGRID.FoundationAudit.halfA, ROVGRID.FoundationAudit.shellA]
  have hs : ROVGRID.FoundationAudit.shellA 3 ((3:ℚ)*2)=888 := by
    norm_num [ROVGRID.FoundationAudit.shellA]
  have hp : retained 3 (cutoff 3 Real.pi)=666 := by rw [pi_cutoff_exact]; decide
  have hr : cutoff 3 Real.pi % L 3=4 := by rw [pi_cutoff_exact]; decide
  have hD : D 3 (cutoff 3 Real.pi)-D 3 (retained 3 (cutoff 3 Real.pi))=28 := by
    rw [pi_cutoff_exact]
    decide
  have hN : N 3 (cutoff 3 Real.pi)-N 3 (retained 3 (cutoff 3 Real.pi))=88 := by
    rw [pi_cutoff_exact]
    decide
  exact ⟨rfl,rfl,hd,hv,hh,hs,rfl,pi_cutoff_exact,hp,hr,hD,hN,parity_at_pi,
    pi_double_perfect.1,pi_double_perfect.2⟩

-- A concrete countermodel to deriving shell balance from distinction and
-- self-duality alone: scale one satisfies both, but not shell balance.
theorem distinction_duality_not_sufficient :
    (0:ℚ) ≠ 1 ∧ ROVGRID.Foundation2.SelfDualAffine 3 ∧
    ROVGRID.FoundationAudit.shellA 3 ((3:ℚ)*1) +
    ROVGRID.FoundationAudit.halfA 3 1 ≠ ROVGRID.FoundationAudit.volumeA 3 1 := by
  refine ⟨by norm_num, ROVGRID.Foundation2.self_dual_three, ?_⟩
  norm_num [ROVGRID.FoundationAudit.shellA, ROVGRID.FoundationAudit.halfA,
    ROVGRID.FoundationAudit.volumeA]

#print axioms source_identity
#print axioms gcd_period
#print axioms invariant
#print axioms period
#print axioms preservation_iff
#print axioms strictly_increasing
#print axioms below_crossing
#print axioms crossing_pos
#print axioms cutoff_iff
#print axioms maximal_multiple
#print axioms gap
#print axioms general_gap
#print axioms selected_pi
#print axioms pi_cutoff_exact
#print axioms selected_gap
#print axioms parity_at_pi
#print axioms primitive_index_even
#print axioms primitive_gap_even
#print axioms odd_gap_possible
#print axioms even_perfect_factor
#print axioms double_perfect_lock
#print axioms perfect_values
#print axioms perfect_lock_iff
#print axioms pi_double_perfect
#print axioms foundation_lattice_joint
#print axioms distinction_duality_not_sufficient
end
end ROVGRID.LatticeGap
end
