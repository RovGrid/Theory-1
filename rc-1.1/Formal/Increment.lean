import Std
namespace ROVGRID.Increment
set_option maxHeartbeats 4000000
def lam (k : Int) := k*(k+3)
def twice (k : Int) := (k+1)*(k+2)
def compat (k r : Int) := lam k = 3*r*(r+1)
theorem bridge (k : Int) : lam k + 1 = twice k - 1 := by unfold lam twice; grind
theorem pell (k r : Int) : compat k r ↔ (2*k+3)^2-3*(2*r+1)^2=6 := by
  unfold compat lam
  grind
def seq : Nat → Int × Int
 | 0 => (0,0)
 | n+1 => let (k,r) := seq n; (2*k+3*r+3,k+2*r+2)
theorem next (k r : Int) (h : compat k r) : compat (2*k+3*r+3) (k+2*r+2) := by
  unfold compat lam at *
  grind
theorem prev (k r : Int) (h : compat k r) : compat (2*k-3*r) (2*r-k-1) := by
  unfold compat lam at *
  grind
theorem bounds (k r : Int) (hk : k≥0) (hr : r≥1) (h : compat k r) :
    0≤2*k-3*r ∧ 0≤2*r-k-1 ∧ 2*r-k-1<r := by
  unfold compat lam at h
  have a : (2*k-3*r)*(2*k+3*r+6)=3*r*(r-2) := by grind
  have b : (2*r-k)*(2*r+k+3)=r*(r+3) := by grind
  have c : (k-r)*(k+r+3)=2*r*r := by grind
  have e : r≠1 := by
    intro he
    subst r
    by_cases t : k≤1
    · have : k=0 ∨ k=1 := by omega
      grind
    · have u := Int.mul_nonneg (show 0≤k-2 by omega) (show 0≤k+5 by omega)
      grind
  have u := Int.mul_nonneg (show 0≤3*r by omega) (show 0≤r-2 by omega)
  have v := Int.mul_pos (show 0<r by omega) (show 0<r+3 by omega)
  have w := Int.mul_pos (show 0<2*r by omega) (show 0<r by omega)
  constructor
  · apply Classical.byContradiction; intro h1
    have t := Int.mul_pos (show 0<3*r-2*k by omega) (show 0<2*k+3*r+6 by omega)
    grind
  constructor
  · apply Classical.byContradiction; intro h1
    have t := Int.mul_nonneg (show 0≤k-2*r by omega) (show 0≤2*r+k+3 by omega)
    grind
  · apply Classical.byContradiction; intro h1
    have t := Int.mul_nonneg (show 0≤r-k by omega) (show 0≤k+r+3 by omega)
    grind
theorem classify (k r : Int) (hk : 0≤k) (hr : 0≤r) :
    compat k r ↔ ∃ n, seq n = (k,r) := by
  constructor
  · intro h
    suffices ∀ s : Nat, ∀ x y : Int, 0≤x → 0≤y → y<s → compat x y → ∃ n, seq n=(x,y) by
      exact this (r.toNat+1) k r hk hr (by omega) h
    intro s
    induction s with
    | zero => intros; omega
    | succ s ih =>
      intro x y hx hy hs hp
      by_cases z : y=0
      · have : x=0 := by
          unfold compat lam at hp
          apply Classical.byContradiction; intro a
          have t := Int.mul_pos (show 0<x by omega) (show 0<x+3 by omega)
          grind
        exact ⟨0,by rw [this,z]; rfl⟩
      · obtain ⟨a,b,c⟩ := bounds x y hx (by omega) hp
        obtain ⟨n,en⟩ := ih _ _ a b (by omega) (prev x y hp)
        exact ⟨n+1,by simp only [seq,en]; congr 1 <;> omega⟩
  · rintro ⟨n,en⟩
    have hi : ∀ j, compat (seq j).1 (seq j).2 := by
      intro j
      induction j with
      | zero => unfold compat lam; simp [seq]
      | succ j ih => exact next _ _ ih
    simpa [en] using hi n
def pairSum (x y z : Int) := x*y+x*z+y*z
theorem twin (x y z : Int) (a : x+y+z=54) (b : z-x=18) :
    pairSum x y z = 888 ↔ (x,y,z)=(8,20,26) ∨ (x,y,z)=(10,16,28) := by
  have c : 888-pairSum x y z=3*(x-8)*(x-10) := by
    rw [show y=36-2*x by omega,show z=x+18 by omega]
    unfold pairSum
    grind
  constructor
  · intro h
    have q : 3*(x-8)*(x-10)=0 := by omega
    simp only [Prod.mk.injEq]
    rcases Int.mul_eq_zero.mp q with u|u <;> omega
  · unfold pairSum; grind
theorem reflect (x y z c : Int) (h : x+y+z=3*c) :
    pairSum (2*c-z) (2*c-y) (2*c-x)=pairSum x y z ∧
    (2*c-z)+(2*c-y)+(2*c-x)=3*c ∧
    (2*c-(2*c-x),2*c-(2*c-y),2*c-(2*c-z))=(x,y,z) := by
  rw [show z=3*c-x-y by omega]
  unfold pairSum
  grind
theorem instance15 : seq 2 = (15,9) ∧ lam 15=270 ∧ twice 15=272 ∧
  ((List.range 16).map fun k => (k+1)*(k+2)/2).sum=816 ∧
  208-136=72 ∧ 888-816=72 ∧ 816=6*136 := by decide +kernel
end ROVGRID.Increment
