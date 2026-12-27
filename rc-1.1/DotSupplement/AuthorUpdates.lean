import Mathlib
import SourceFirst
import GeneralTorus

namespace ROVGRID.AuthorUpdates

-- U.27. Common-time event frequencies are normalized counts.
theorem common_frequency_selection (A : Int) (τ : ℚ)
    (hA : 0 < A) (hτ : 0 < τ) :
    ((SourceFirst.shell A : Int) : ℚ) / τ =
      ((SourceFirst.squarePlus A : Int) : ℚ) / τ ↔
      A = SourceFirst.threeI := by
  constructor
  · intro h
    have e := congrArg (fun x : ℚ => x*τ) h
    simp only [div_mul_cancel₀ _ (ne_of_gt hτ)] at e
    have h' : SourceFirst.shell A = SourceFirst.squarePlus A := by exact_mod_cast e
    exact (SourceFirst.shell_square_select A hA).mp h'
  · intro h
    rw [(SourceFirst.shell_square_select A hA).mpr h]

-- U.28. The total mass of a measurable observation's pushforward.
theorem pushforward_total {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : MeasureTheory.Measure X) (f : X → Y) (hf : Measurable f) :
    (MeasureTheory.Measure.map f μ) Set.univ = μ Set.univ := by
  rw [MeasureTheory.Measure.map_apply hf MeasurableSet.univ]
  simp

theorem normalized_pushforward {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : MeasureTheory.Measure X) (f : X → Y) (hf : Measurable f)
    (hμ : μ Set.univ = 1) :
    (MeasureTheory.Measure.map f μ) Set.univ = 1 := by
  rw [pushforward_total μ f hf,hμ]

theorem combined_observation {X Y Z : Type*} (f : X → Y) (g : X → Z)
    (x y : X) : (f x,g x)=(f y,g y) ↔ f x=f y ∧ g x=g y := by simp

-- U.29. The chosen phase origin is arbitrary; translations commute.
theorem origin_commutes (T : Nat) (a n : ZMod T) :
    (n+1)+a = (n+a)+1 := by abel

theorem origin_preserves_difference (T : Nat) (a n m : ZMod T) :
    (n+a)-(m+a)=n-m := by abel

-- U.30. A cyclic shift has a unique invariant normalized weighting.
def wrap (T : Nat) (hT : 0 < T) (n : Nat) : Fin T :=
  ⟨n%T,Nat.mod_lt n hT⟩

theorem phase_weights_constant (T : Nat) (hT : 0<T) (w : Fin T → ℚ)
    (h : ∀ n : Nat, w (wrap T hT (n+1)) = w (wrap T hT n)) :
    ∀ i : Fin T, w i = w (wrap T hT 0) := by
  have hn : ∀ n : Nat, w (wrap T hT n)=w (wrap T hT 0) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact (h n).trans ih
  intro i
  have e : wrap T hT i.val=i := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt i.isLt
  simpa only [e] using hn i.val

theorem normalized_phase_uniform (T : Nat) (hT : 0<T) (w : Fin T → ℚ)
    (h : ∀ n : Nat, w (wrap T hT (n+1))=w (wrap T hT n))
    (hs : ∑ i : Fin T, w i = 1) :
    ∀ i : Fin T, w i = 1/(T:ℚ) := by
  have hc := phase_weights_constant T hT w h
  have e : (∑ i : Fin T, w i) = ∑ _i : Fin T, w (wrap T hT 0) := by
    apply Finset.sum_congr rfl
    intro i _; exact hc i
  rw [e] at hs
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have hTq : (T:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hT)
  intro i
  rw [hc i]
  apply (eq_div_iff hTq).mpr
  rw [mul_comm]
  exact hs

-- Signed phase representative and exact corrective motion; k=(T-1)/2.
def centered (k x : Int) : Int := (x+k)%(2*k+1)-k

theorem centered_range (k x : Int) (hk : 0≤k) :
    -k≤centered k x ∧ centered k x≤k := by
  have hn : 0<2*k+1 := by omega
  have h1 := Int.emod_nonneg (x+k) (by omega : 2*k+1≠0)
  have h2 := Int.emod_lt_of_pos (x+k) hn
  unfold centered
  omega

theorem centered_fixed (k e : Int) (hl : -k≤e) (hu : e≤k) :
    centered k e=e := by
  unfold centered
  rw [Int.emod_eq_of_lt (by omega : 0≤e+k) (by omega : e+k<2*k+1)]
  omega

theorem centered_same_residue (k x : Int) :
    centered k x % (2*k+1) = x%(2*k+1) := by
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  have h := Int.emod_add_mul_ediv (x+k) (2*k+1)
  have e : centered k x - x = -(2*k+1)*((x+k)/(2*k+1)) := by
    unfold centered
    grind
  rw [e, Int.neg_mul]
  simp

def errorStep (e : Int) : Int :=
  if 0<e then e-1 else if e<0 then e+1 else e

theorem error_step_abs (e : Int) :
    (errorStep e).natAbs = e.natAbs-1 := by
  unfold errorStep
  split_ifs <;> omega

theorem error_step_in_range (k e : Int) (h : -k≤e ∧ e≤k) :
    -k≤errorStep e ∧ errorStep e≤k := by
  unfold errorStep
  split_ifs <;> omega

theorem centered_corrected (k e : Int) (h : -k≤e ∧ e≤k) :
    centered k (errorStep e)=errorStep e :=
  centered_fixed k _ (error_step_in_range k e h).1 (error_step_in_range k e h).2

def correctIter (e : Int) : Nat → Int
  | 0 => e
  | n+1 => errorStep (correctIter e n)

theorem correction_distance (e : Int) (n : Nat) :
    (correctIter e n).natAbs=e.natAbs-n := by
  induction n with
  | zero => simp [correctIter]
  | succ n ih =>
    rw [correctIter,error_step_abs,ih]
    omega

theorem correction_in_range (k e : Int) (h : -k≤e ∧ e≤k) (n : Nat) :
    -k≤correctIter e n ∧ correctIter e n≤k := by
  induction n with
  | zero => exact h
  | succ n ih => exact error_step_in_range k _ ih

theorem correction_synchronized (e : Int) (n : Nat) (hn : e.natAbs≤n) :
    correctIter e n=0 := by
  have h := correction_distance e n
  omega

theorem correction_at_most_radius (k e : Int) (hk : 0≤k) (he : -k≤e ∧ e≤k) :
    correctIter e k.toNat=0 := by
  apply correction_synchronized
  omega

theorem no_feedback_preserves_error (T : Nat) (x y : ZMod T) :
    (x+1)-(y+1)=x-y := by abel

end ROVGRID.AuthorUpdates
