import ROVGRID_GenesisDNA

/- ROVGRID_CentralDynamics | Lab | a3be82be248b937b1d915fc4948cf07b28b7a508 | ROVGRID_CentralDynamics.lean | historical check 50660816358 -/
section
namespace ROVGRID.CentralDynamics
open ROVGRID.GenesisDNA
set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- Word5 stores the two exterior pairs followed by the center coordinate.
abbrev Rep := ↥ROVGRID.GeometryExtension.representatives

def project (w : Word5) : Rep :=
  ⟨canonical w.1, canonical_mem w.1⟩

def fiber (p : Fin 16 × Fin 16) : Finset Word5 :=
  Finset.univ.filter (fun w => canonical w.1 = p)

theorem projection_surjective : Function.Surjective project := by
  intro p
  obtain ⟨w, hw⟩ := canonical_surj p.val p.property
  exact ⟨(w, 0), Subtype.ext hw⟩

theorem fiber_card (w : Word4) :
    (fiber (canonical w)).card = if rcWord w = w then 4 else 8 := by
  have hf : fiber (canonical w) =
      ({w, rcWord w} : Finset Word4) ×ˢ (Finset.univ : Finset Base) := by
    ext x
    simp [fiber, canonical_complete]
  rw [hf, Finset.card_product]
  by_cases h : rcWord w = w
  · simp [h, Base]
  · simp [h, Ne.symm h, Base]

theorem fiber_nonempty_card (p : Rep) : 0 < (fiber p.val).card := by
  obtain ⟨w, hw⟩ := canonical_surj p.val p.property
  rw [← hw, fiber_card]
  split <;> decide

-- Linear pushforward: sum the weights in each fiber.
-- Surjectivity is proved using a uniform lift, not arbitrary representatives.
noncomputable def aggregate : (Word5 → ℚ) →ₗ[ℚ] (Rep → ℚ) where
  toFun f p := ∑ x ∈ fiber p.val, f x
  map_add' f g := by
    funext p
    simp [Finset.sum_add_distrib]
  map_smul' a f := by
    funext p
    simp [Finset.mul_sum, smul_eq_mul]

noncomputable def uniformLift (g : Rep → ℚ) (w : Word5) : ℚ :=
  g (project w) / ((fiber (project w).val).card : ℚ)

theorem uniform_lift_right_inverse (g : Rep → ℚ) :
    aggregate (uniformLift g) = g := by
  funext p
  change (∑ x ∈ fiber p.val, uniformLift g x) = g p
  have hp : ((fiber p.val).card : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (fiber_nonempty_card p))
  calc
    (∑ x ∈ fiber p.val, uniformLift g x) =
        ∑ _x ∈ fiber p.val, g p / ((fiber p.val).card : ℚ) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hx' : project x = p := Subtype.ext (Finset.mem_filter.mp hx).2
      simp only [uniformLift, hx']
    _ = g p := by
      rw [Finset.sum_const, nsmul_eq_mul]
      calc
        ((fiber p.val).card : ℚ) * (g p / ((fiber p.val).card : ℚ)) =
            g p * ((fiber p.val).card : ℚ) / ((fiber p.val).card : ℚ) := by ring
        _ = g p := mul_div_cancel_right₀ _ hp

theorem aggregate_surjective : Function.Surjective aggregate := by
  intro g
  exact ⟨uniformLift g, uniform_lift_right_inverse g⟩

theorem projected_dimension : Module.finrank ℚ (Rep → ℚ) = 136 := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  exact orbit_representative_card

theorem source_dimension : Module.finrank ℚ (Word5 → ℚ) = 1024 := by
  rw [Module.finrank_fintype_fun_eq_card]
  exact word5_card

theorem kernel_dimension : Module.finrank ℚ (LinearMap.ker aggregate) = 888 := by
  have h := aggregate.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr aggregate_surjective, finrank_top,
      projected_dimension, source_dimension] at h
  omega

-- The 12 exterior substitutions and the three center substitutions.
def shiftBase (b : Base) (i : Fin 3) : Base :=
  b + ⟨i.val+1, by have hi := i.isLt; omega⟩

def outerMoves (w : Word4) : List Word4 :=
  (List.ofFn fun i : Fin 3 => ((shiftBase w.1.1 i, w.1.2), w.2)) ++
  (List.ofFn fun i : Fin 3 => ((w.1.1, shiftBase w.1.2 i), w.2)) ++
  (List.ofFn fun i : Fin 3 => (w.1, (shiftBase w.2.1 i, w.2.2))) ++
  (List.ofFn fun i : Fin 3 => (w.1, (w.2.1, shiftBase w.2.2 i)))

def hamming4 (w v : Word4) : ℕ :=
  (if w.1.1 = v.1.1 then 0 else 1) +
  (if w.1.2 = v.1.2 then 0 else 1) +
  (if w.2.1 = v.2.1 then 0 else 1) +
  (if w.2.2 = v.2.2 then 0 else 1)

theorem outer_move_certificate :
    ∀ w : Word4, (outerMoves w).length = 12 ∧ (outerMoves w).Nodup ∧
      (outerMoves w).all (fun v => decide (hamming4 w v = 1)) = true := by
  decide

theorem center_move_certificate :
    ∀ b : Base, (List.ofFn (fun i : Fin 3 => shiftBase b i)).Nodup ∧
      (List.ofFn (fun i : Fin 3 => shiftBase b i)).all
        (fun c => decide (b ≠ c)) = true := by decide

def outerSignature (w : Word4) : Multiset (Fin 16 × Fin 16) :=
  ↑((outerMoves w).map canonical)

-- Each of the three changes of center projects back to the same class.
def signature (w : Word5) : Multiset (Fin 16 × Fin 16) :=
  outerSignature w.1 + Multiset.replicate 3 (canonical w.1)

theorem outer_signature_rc :
    ∀ w : Word4, outerSignature (rcWord w) = outerSignature w := by
  decide

theorem signature_invariant (x y : Word5) (h : project x = project y) :
    signature x = signature y := by
  have hc : canonical x.1 = canonical y.1 := congrArg Subtype.val h
  unfold signature
  rw [hc]
  rcases (canonical_complete x.1 y.1).mp hc with hw | hw
  · rw [hw]
  · rw [hw, outer_signature_rc]

theorem signature_card (w : Word5) : (signature w).card = 15 := by
  have hw := (outer_move_certificate w.1).1
  simp [signature, outerSignature, hw]

theorem directed_transition_count : Fintype.card Word5 * 15 = 15360 := by
  rw [word5_card]

#print axioms projection_surjective
#print axioms fiber_card
#print axioms uniform_lift_right_inverse
#print axioms kernel_dimension
#print axioms outer_move_certificate
#print axioms center_move_certificate
#print axioms outer_signature_rc
#print axioms signature_invariant
#print axioms directed_transition_count

end ROVGRID.CentralDynamics
end
