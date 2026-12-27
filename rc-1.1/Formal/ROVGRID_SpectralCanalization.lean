import Mathlib

/- ROVGRID_SpectralCanalization | Lab | c6aa87af3e9a98c56c1e76560f1df1658e29ac9d | ROVGRID_SpectralCanalization.lean | historical check 49903357447 -/
section
namespace ROVGRID.SpectralCanalization

open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev Cell := Fin 32 × Fin 32
abbrev V := Cell → ℝ

def fold (i : Fin 32) : Nat := min i.val (31 - i.val)
def canonical (x : Cell) : Cell :=
  (⟨min (fold x.1) (fold x.2) % 32, Nat.mod_lt _ (by decide)⟩,
   ⟨max (fold x.1) (fold x.2) % 32, Nat.mod_lt _ (by decide)⟩)

def flip (i : Fin 32) : Fin 32 := ⟨31 - i.val, by omega⟩

-- The eight square symmetries, with repetitions removed on diagonals.
def symOrbit (x : Cell) : Finset Cell :=
  {(x.1,x.2), (flip x.1,x.2), (x.1,flip x.2), (flip x.1,flip x.2),
   (x.2,x.1), (flip x.2,x.1), (x.2,flip x.1), (flip x.2,flip x.1)}

theorem canonical_idem : ∀ x : Cell, canonical (canonical x) = canonical x := by
  decide +kernel

theorem orbit_canonical : ∀ x : Cell, symOrbit (canonical x) = symOrbit x := by
  decide +kernel

theorem orbit_invariant :
    ∀ x : Cell, (symOrbit x).filter (fun y => canonical y = canonical x) = symOrbit x := by
  decide +kernel

abbrev Rep := {x : Cell // canonical x = x}

def rep (x : Cell) : Rep := ⟨canonical x, canonical_idem x⟩

theorem rep_count : Fintype.card Rep = 136 := by
  decide +kernel

theorem cell_count : Fintype.card Cell = 1024 := by
  simp [Cell]

theorem small_orbits :
    (Finset.univ.filter (fun x : Rep => (symOrbit x.val).card = 4)).card = 16 := by
  decide +kernel

theorem large_orbits :
    (Finset.univ.filter (fun x : Rep => (symOrbit x.val).card = 8)).card = 120 := by
  decide +kernel

def fiber (x : Cell) : Finset Cell :=
  Finset.univ.filter (fun y => canonical y = canonical x)

theorem fiber_is_symOrbit (x : Cell) : fiber x = symOrbit x := by
  ext y
  simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    have hy : y ∈ symOrbit y := by simp [symOrbit]
    rw [← orbit_canonical y, h, orbit_canonical x] at hy
    exact hy
  · intro hy
    have h : y ∈ (symOrbit x).filter (fun z => canonical z = canonical x) := by
      rw [orbit_invariant]
      exact hy
    exact (Finset.mem_filter.mp h).2

noncomputable def avg (f : V) (x : Cell) : ℝ :=
  (∑ y ∈ fiber x, f y) / ((fiber x).card : ℝ)

theorem avg_constant (f : V) {x y : Cell} (h : canonical x = canonical y) :
    avg f x = avg f y := by
  have hxy : fiber x = fiber y := by simp [fiber, h]
  simp [avg, hxy]

theorem avg_fixed (f : V)
    (h : ∀ x y, canonical x = canonical y → f x = f y) : avg f = f := by
  funext x
  unfold avg
  have hs : (∑ y ∈ fiber x, f y) = ∑ y ∈ fiber x, f x := by
    apply Finset.sum_congr rfl
    intro y hy
    exact h y x (by simpa [fiber] using hy)
  rw [hs, Finset.sum_const, nsmul_eq_mul]
  have hp : 0 < (fiber x).card := Finset.card_pos.mpr ⟨x, by simp [fiber]⟩
  have hc : ((fiber x).card : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
  field_simp

noncomputable def P : V →ₗ[ℝ] V where
  toFun := avg
  map_add' f g := by
    funext x
    simp [avg, Finset.sum_add_distrib, add_div]
  map_smul' c f := by
    funext x
    simp [avg, ← mul_div_assoc, Finset.mul_sum]

theorem projection_idempotent (f : V) : P (P f) = P f :=
  avg_fixed (avg f) (fun _ _ h => avg_constant f h)

noncomputable def extend (f : Rep → ℝ) : V := fun x => f (rep x)

theorem extend_constant (f : Rep → ℝ) (x y : Cell)
    (h : canonical x = canonical y) : extend f x = extend f y := by
  exact congrArg f (Subtype.ext h)

-- Range coordinates are in bijection with the canonical orbit representatives.
noncomputable def rangeEquiv : LinearMap.range P ≃ₗ[ℝ] (Rep → ℝ) where
  toFun f := fun r => f.val r.val
  invFun f := ⟨extend f, ⟨extend f, avg_fixed (extend f) (extend_constant f)⟩⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    change f.val (canonical x) = f.val x
    obtain ⟨g, hg⟩ := f.property
    rw [← hg]
    exact avg_constant g (canonical_idem x)
  right_inv f := by
    funext r
    change f (rep r.val) = f r
    exact congrArg f (Subtype.ext r.property)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rank_projection : Module.finrank ℝ (LinearMap.range P) = 136 := by
  calc
    _ = Module.finrank ℝ (Rep → ℝ) := rangeEquiv.finrank_eq
    _ = Fintype.card Rep := Module.finrank_fintype_fun_eq_card ℝ
    _ = 136 := rep_count

theorem nullity_projection : Module.finrank ℝ (LinearMap.ker P) = 888 := by
  have h := Submodule.finrank_quotient_add_finrank (LinearMap.ker P)
  rw [P.quotKerEquivRange.finrank_eq, rank_projection,
    Module.finrank_fintype_fun_eq_card, cell_count] at h
  omega

-- Continuous-time flow, with the invariant and residual modes separated.
noncomputable def flow (f : V) (t : ℝ) : V :=
  P f + Real.exp (-t) • (f - P f)

theorem flow_initial (f : V) : flow f 0 = f := by
  simp [flow]

theorem flow_preserves_projection (f : V) (t : ℝ) : P (flow f t) = P f := by
  simp [flow, projection_idempotent]

theorem residual_flow (f : V) (t : ℝ) :
    flow f t - P (flow f t) = Real.exp (-t) • (f - P f) := by
  rw [flow_preserves_projection]
  unfold flow
  abel

theorem flow_coordinate_ode (f : V) (t : ℝ) (i : Cell) :
    HasDerivAt (fun s => flow f s i) (-(flow f t i - P (flow f t) i)) t := by
  have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
  have h2 := (h.mul_const (f i - P f i)).const_add (P f i)
  rw [flow_preserves_projection]
  change HasDerivAt (fun s : ℝ => P f i + Real.exp (-s) * (f i - P f i))
    (-(P f i + Real.exp (-t) * (f i - P f i) - P f i)) t
  change HasDerivAt (fun s : ℝ => P f i + Real.exp (-s) * (f i - P f i))
    (Real.exp (-t) * (-1) * (f i - P f i)) t at h2
  have hd : -(P f i + Real.exp (-t) * (f i - P f i) - P f i) =
      Real.exp (-t) * (-1) * (f i - P f i) := by ring
  rw [hd]
  exact h2

noncomputable def energy (f : V) : ℝ :=
  ∑ i : Cell, ((f - P f) i)^2

theorem exact_energy_decay (f : V) (t : ℝ) :
    energy (flow f t) = Real.exp (-2*t) * energy f := by
  unfold energy
  rw [residual_flow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (Real.exp (-t) * ((f - P f) i))^2 =
    Real.exp (-2*t) * ((f - P f) i)^2
  have h : Real.exp (-t)^2 = Real.exp (-2*t) := by
    rw [pow_two, ← Real.exp_add]
    exact congrArg Real.exp (by ring : -t + -t = -2*t)
  rw [mul_pow, h]

theorem energy_ode (f : V) (t : ℝ) :
    HasDerivAt (fun s => energy (flow f s)) (-2 * energy (flow f t)) t := by
  simp_rw [exact_energy_decay]
  have h0 : HasDerivAt (fun s : ℝ => -2*s) (-2) t := by
    simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
  have h := ((Real.hasDerivAt_exp (-2*t)).comp t h0).mul_const (energy f)
  change HasDerivAt (fun s : ℝ => Real.exp (-2*s) * energy f)
    (Real.exp (-2*t) * (-2) * energy f) t at h
  have hd : -2 * (Real.exp (-2*t) * energy f) =
      Real.exp (-2*t) * (-2) * energy f := by ring
  rw [hd]
  exact h

theorem full_spectral_closure :
    Fintype.card Cell = 1024 ∧
    Module.finrank ℝ (LinearMap.range P) = 136 ∧
    Module.finrank ℝ (LinearMap.ker P) = 888 ∧
    (∀ f : V, P (P f) = P f) ∧
    (∀ (f : V) (t : ℝ), energy (flow f t) = Real.exp (-2*t) * energy f) :=
  ⟨cell_count, rank_projection, nullity_projection, projection_idempotent, exact_energy_decay⟩

#print axioms fiber_is_symOrbit
#print axioms rep_count
#print axioms small_orbits
#print axioms large_orbits
#print axioms rank_projection
#print axioms nullity_projection
#print axioms flow_coordinate_ode
#print axioms energy_ode
#print axioms full_spectral_closure

end ROVGRID.SpectralCanalization
end
