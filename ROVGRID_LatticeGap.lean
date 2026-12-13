import Mathlib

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
  unfold F B C
  ring

theorem invariant (a t : ℕ) : C a*D a t=B a*N a t+B a*(2*a) := by
  unfold C D B N F
  ring

theorem period (a : ℕ) : 0 < L a := by
  have hf : 0 < F a := by unfold F; positivity
  unfold L
  exact (Nat.one_le_div_iff (Nat.gcd_pos_of_pos_left _ hf)).2
    (Nat.gcd_le_left _ hf)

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
  push_cast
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
    rw [← Nat.mul_add,hr]
  have hn : N a (retained a r)+C a*(r%L a)=N a r := by
    unfold N
    rw [← Nat.mul_add,hr]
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

theorem selected_gap : L 3=74 ∧ retained 3 670=666 ∧
    N 3 670=14888 ∧ D 3 670=4739 ∧ N 3 666=14800 ∧ D 3 666=4711 ∧
    D 3 670-D 3 666=28 ∧ N 3 670-N 3 666=88 := by decide

#print axioms source_identity
#print axioms invariant
#print axioms period
#print axioms preservation_iff
#print axioms below_crossing
#print axioms crossing_pos
#print axioms cutoff_iff
#print axioms maximal_multiple
#print axioms gap
#print axioms general_gap
#print axioms selected_pi
#print axioms selected_gap
end
end ROVGRID.LatticeGap
