import SourceFirst
namespace ROVGRID.CycleGrowth

/-- A scaled embedding between cycles of lengths N and k*N. -/
theorem exact_scaled_cycle (N k x : Int) (hk : 0<k) :
    k*x % (k*N) = k*(x%N) := Int.mul_emod_mul_of_pos x N hk

theorem scaled_step (N k x : Int) (hk : 0<k) :
    k*(x+1) % (k*N) = k*((x+1)%N) := exact_scaled_cycle N k (x+1) hk

theorem scaling_is_injective (N k x y : Int) (hk : 0<k)
    (h : k*x % (k*N) = k*y % (k*N)) : x%N=y%N := by
  rw [exact_scaled_cycle N k x hk, exact_scaled_cycle N k y hk] at h
  have hz : k*(x%N-y%N)=0 := by grind
  rcases Int.mul_eq_zero.mp hz with e|e <;> omega

theorem product_translation_return (M x v : Int) :
    (x+M*v)%M=x%M := Int.add_mul_emod_self_left x M v

theorem finite_product_return {d : Nat} (M : Int) (x v : Fin d → Int) :
    (fun i => (x i+M*v i)%M) = (fun i => x i%M) := by
  funext i
  exact product_translation_return M (x i) (v i)

theorem product_more_states (M d : Nat) (hM : 1<M) (hd : 1<d) : M<M^d := by
  simpa using (Nat.pow_lt_pow_right hM hd)

theorem refinement_cardinality (A n d : Nat) (hA : 1<A) (hn : 0<n) (hd : 1<d) :
    A^n < A^(n*d) := by
  rw [Nat.pow_mul]
  apply product_more_states _ d _ hd
  have h := Nat.pow_le_pow_right (by omega : A>0) (show 1≤n by omega)
  simp at h
  omega

/-- n=0 is the excluded one-state control. -/
theorem zero_stage_counterexample (A d : Nat) : A^0=A^(0*d) := by simp

/-- Weight-layer characterization of the partition by two equal antipodal balls.
    Every weight 0..d is realizable by a binary word. -/
theorem antipodal_weight_partition (d k : Nat) :
    (∀ w : Nat, w≤d → ((w≤k ∨ d-w≤k) ∧ ¬ (w≤k ∧ d-w≤k))) ↔
      d=2*k+1 := by
  constructor
  · intro h
    have hk : k<d := by
      by_cases hkd : k<d
      · exact hkd
      · have h0 := h 0 (by omega)
        omega
    have ha := h k (by omega)
    have hb := h (k+1) (by omega)
    omega
  · intro h w hw
    omega

theorem minimal_positive_antipodal_radius (d k : Nat) (hk : k=ROVGRID.SourceFirst.unit)
    (h : ∀ w : Nat, w≤d → ((w≤k ∨ d-w≤k) ∧ ¬ (w≤k ∧ d-w≤k))) :
    d=ROVGRID.SourceFirst.AAA := by
  have h1 := (antipodal_weight_partition d k).mp h
  simp [ROVGRID.SourceFirst.unit,ROVGRID.SourceFirst.AAA,ROVGRID.SourceFirst.pair] at *
  omega

end ROVGRID.CycleGrowth
