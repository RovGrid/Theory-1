import Mathlib
import ROVGRID_Foundation2

/- ROVGRID_SingleClosure | Theory-1 | 0069dcf796026b29b54115be67eb3cbdb5ef85bf | ROVGRID_SingleClosure.lean | historical check 49104890823 -/
section
namespace ROVGRID.SingleClosure
open ROVGRID.FoundationAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- Elementary bound, for all natural exponents, not a finite search.
theorem power_gap (x y : ℚ) (hy : 0 ≤ y) (hyx : y ≤ x) (n : ℕ) :
    x^(n+1)-y^(n+1) ≤ (↑(n+1):ℚ)*(x-y)*x^n := by
  have hx : 0 ≤ x := hy.trans hyx
  have hd : 0 ≤ x-y := sub_nonneg.mpr hyx
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hmul := mul_le_mul_of_nonneg_left ih hy
    have hp := mul_le_mul_of_nonneg_right hyx
      (mul_nonneg (mul_nonneg (by positivity : (0:ℚ) ≤ (↑(n+1):ℚ)) hd)
        (pow_nonneg hx n))
    calc
      x^(n+1+1)-y^(n+1+1) =
          (x-y)*x^(n+1)+y*(x^(n+1)-y^(n+1)) := by
            simp only [pow_succ]; ring
      _ ≤ (x-y)*x^(n+1)+y*((↑(n+1):ℚ)*(x-y)*x^n) :=
        add_le_add_right hmul _
      _ ≤ (x-y)*x^(n+1)+x*((↑(n+1):ℚ)*(x-y)*x^n) :=
        add_le_add_right hp _
      _ = (↑(n+1+1):ℚ)*(x-y)*x^(n+1) := by
        push_cast
        rw [pow_succ]
        ring

theorem shell_gap_bound (A : ℕ) (n R : ℚ) (hn : 1 ≤ n)
    (hR : n+1 ≤ R) :
    (n+1)^(A+1)-(n-1)^(A+1) ≤ 2*((A:ℚ)+1)*R^A := by
  have h := power_gap (n+1) (n-1) (by linarith) (by linarith) A
  have hp : (n+1)^A ≤ R^A := by
    gcongr
  calc
    (n+1)^(A+1)-(n-1)^(A+1) ≤
        (↑(A+1):ℚ)*((n+1)-(n-1))*(n+1)^A := h
    _ = 2*((A:ℚ)+1)*(n+1)^A := by push_cast; ring
    _ ≤ 2*((A:ℚ)+1)*R^A :=
      mul_le_mul_of_nonneg_left hp (by positivity)

theorem large_no_balance (A : ℕ) (hA : 5 ≤ A) (k : ℚ) (hk : 1 ≤ k) :
    shellA A ((A:ℚ)*k)+halfA A k ≠ volumeA A k := by
  intro hc
  let a : ℚ := A
  let d : ℚ := a-1
  let R : ℚ := (a+1)*k
  let D1 : ℚ := (a*k+1)^(A+1)-(a*k-1)^(A+1)
  let D2 : ℚ := (d*k+1)^(A+1)-(d*k-1)^(A+1)
  have ha : 5 ≤ a := by
    dsimp [a]
    exact_mod_cast hA
  have hd : 0 < d := by dsimp [d]; linarith
  have hd1 : 1 ≤ d := by dsimp [d]; linarith
  have hn1 : 1 ≤ a*k := by nlinarith [mul_nonneg (show 0 ≤ a-1 by linarith) (show 0 ≤ k-1 by linarith)]
  have hn2 : 1 ≤ d*k := by nlinarith [mul_nonneg (show 0 ≤ d-1 by linarith) (show 0 ≤ k-1 by linarith)]
  have hR1 : a*k+1 ≤ R := by dsimp [R]; linarith
  have hR2 : d*k+1 ≤ R := by dsimp [d,R]; nlinarith
  have hRp : 0 < R^A := by
    apply pow_pos
    dsimp [R]
    exact mul_pos (by linarith) (by linarith)
  have h1 : D1 ≤ 2*(a+1)*R^A := shell_gap_bound A (a*k) R hn1 hR1
  have h2 : D2 ≤ 2*(a+1)*R^A := shell_gap_bound A (d*k) R hn2 hR2
  have hcast : (↑(A-1):ℚ) = d := by
    dsimp [d,a]
    rw [Nat.cast_sub (by omega : 1 ≤ A)]
    norm_num
  have hcast2 : (↑(A+1):ℚ) = a+1 := by push_cast; rfl
  unfold halfA volumeA shellA at hc
  rw [hcast,hcast2] at hc
  change D1/d+(D2/d)/d=d*R^A at hc
  have hscaled : d*D1+D2=d^3*R^A := by
    calc
      d*D1+D2 = (D1/d+(D2/d)/d)*d^2 := by
        field_simp [ne_of_gt hd]
      _ = d^3*R^A := by rw [hc]; ring
  have hsum : d*D1+D2 ≤ 2*(a+1)*a*R^A := by
    calc
      d*D1+D2 ≤ d*(2*(a+1)*R^A)+2*(a+1)*R^A :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hd.le) h2
      _ = 2*(a+1)*a*R^A := by dsimp [d]; ring
  have hcoef : 2*(a+1)*a < d^3 := by
    dsimp [d]
    nlinarith [mul_nonneg (sq_nonneg a) (show 0 ≤ a-5 by linarith)]
  have hh := mul_lt_mul_of_pos_right hcoef hRp
  rw [hscaled] at hsum
  exact (not_lt_of_ge hsum) hh

theorem two_no_balance (k : ℚ) :
    shellA 2 (2*k)+halfA 2 k ≠ volumeA 2 k := by
  intro h
  norm_num [shellA,halfA,volumeA] at h
  nlinarith [sq_nonneg k]

theorem four_no_balance (k : ℚ) (hk : 1 ≤ k) :
    shellA 4 (4*k)+halfA 4 k ≠ volumeA 4 k := by
  intro h
  norm_num [shellA,halfA,volumeA] at h
  have hsq : 1 ≤ k^2 := by nlinarith [sq_nonneg (k-1)]
  have hfour : k^2 ≤ k^4 := by
    nlinarith [mul_nonneg (sq_nonneg k) (show 0 ≤ k^2-1 by linarith)]
  nlinarith

theorem single_closure (A : ℕ) (k : ℚ) (hA : 2 ≤ A) (hk : 1 ≤ k) :
    (shellA A ((A:ℚ)*k)+halfA A k=volumeA A k) ↔ A=3 ∧ k=2 := by
  constructor
  · intro h
    have hlt : A < 5 := by
      by_contra hn
      exact large_no_balance A (by omega) k hk h
    have ha : A=3 := by
      have hd : A=2 ∨ A=3 ∨ A=4 := by omega
      rcases hd with h2|h3|h4
      · subst A
        exact False.elim (two_no_balance k (by exact_mod_cast h))
      · exact h3
      · subst A
        exact False.elim (four_no_balance k hk (by exact_mod_cast h))
    have hdim : 2*(A+1)=2^A := by subst A; decide
    exact ⟨ha,(conditional_closure A k hdim (by linarith) h).2.1⟩
  · rintro ⟨rfl,rfl⟩
    norm_num [shellA,halfA,volumeA]

theorem duality_from_shell (A : ℕ) (k : ℚ) (hA : 2 ≤ A) (hk : 1 ≤ k)
    (h : shellA A ((A:ℚ)*k)+halfA A k=volumeA A k) :
    ROVGRID.Foundation2.SelfDualAffine A :=
  (ROVGRID.Foundation2.self_dual_iff_three A).mpr ((single_closure A k hA hk).mp h).1

theorem single_core_unique :
    ∃! p : ℕ × ℚ, 2 ≤ p.1 ∧ 1 ≤ p.2 ∧
      shellA p.1 ((p.1:ℚ)*p.2)+halfA p.1 p.2=volumeA p.1 p.2 := by
  refine ⟨(3,2),⟨by decide,by norm_num,?_⟩,?_⟩
  · norm_num [shellA,halfA,volumeA]
  · intro p hp
    obtain ⟨ha,hk,h⟩ := hp
    obtain ⟨ha3,hk2⟩ := (single_closure p.1 p.2 ha hk).mp h
    exact Prod.ext ha3 hk2

#print axioms power_gap
#print axioms shell_gap_bound
#print axioms large_no_balance
#print axioms two_no_balance
#print axioms four_no_balance
#print axioms single_closure
#print axioms duality_from_shell
#print axioms single_core_unique

-- Bidirectional preservation of exactly the old admissible parameter set.
def SingleAdmissible (A : ℕ) (k : ℚ) : Prop :=
  2 ≤ A ∧ 1 ≤ k ∧ shellA A ((A:ℚ)*k)+halfA A k=volumeA A k

theorem equivalent_admissibility (A : ℕ) (k : ℚ) :
    SingleAdmissible A k ↔ ROVGRID.Foundation2.Admissible A k := by
  constructor
  · rintro ⟨ha,hk,hc⟩
    exact ⟨duality_from_shell A k ha hk hc,by linarith,hc⟩
  · intro h
    obtain ⟨ha,hk⟩ := (ROVGRID.Foundation2.admissible_iff A k).mp h
    subst A
    subst k
    norm_num [SingleAdmissible,shellA,halfA,volumeA]

-- Exact regression of the entire original aggregate theorem, without assuming self-duality.
theorem foundation_single (A : ℕ) (k : ℚ) (hA : 2 ≤ A) (hk : 1 ≤ k)
    (hc : shellA A ((A:ℚ)*k)+halfA A k=volumeA A k) :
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
      (160*x-(ROVGRID.Hopf160Concrete.Q.rank:ℚ))=0 ↔ (320*x-73)^2=1) :=
  ROVGRID.Foundation2.foundation2 A k (duality_from_shell A k hA hk hc) (by linarith) hc

#print axioms equivalent_admissibility
#print axioms foundation_single

end ROVGRID.SingleClosure
end
