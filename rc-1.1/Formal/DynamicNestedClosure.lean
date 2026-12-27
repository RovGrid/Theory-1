import DynamicClosureSpectrum

namespace ROVGRID.DynamicNestedClosure
open ROVGRID.DynamicClosureSpectrum
open scoped BigOperators

-- Add one constant coordinate to each outside block.
def J {α : Type*} (f : Coeff α) : Coeff (α × Fin 4) :=
  fun s =>
    if s.1.2 = 0 then
      if s.2.1.2 = 0 then f (s.1.1,s.2.1.1,s.2.2) else 0
    else 0

theorem J_add {α : Type*} (f g : Coeff α) :
    J (f+g) = J f + J g := by
  funext s
  obtain ⟨⟨a,i⟩,⟨b,j⟩,c⟩ := s
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [J,hi,hj]

theorem J_smul {α : Type*} (r : ℚ) (f : Coeff α) :
    J (r • f) = r • J f := by
  funext s
  obtain ⟨⟨a,i⟩,⟨b,j⟩,c⟩ := s
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [J,hi,hj]

theorem J_injective {α : Type*} : Function.Injective (J : Coeff α → Coeff (α × Fin 4)) := by
  intro f g h
  funext s
  obtain ⟨a,b,c⟩ := s
  have h' := congrFun h ((a,0),(b,0),c)
  simpa [J] using h'

theorem projection_commutes {α : Type*} (f : Coeff α) : P (J f) = J (P f) := by
  funext s
  obtain ⟨⟨a,i⟩,⟨b,j⟩,c⟩ := s
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hc : c = 0 <;>
    simp [P,J,hi,hj,hc]

theorem closure_commutes {α : Type*} (f : Coeff α) : B (J f) = J (B f) := by
  simp only [B, J_smul, projection_commutes]

def weightNext {α : Type*} (w : α → ℕ) (a : α × Fin 4) : ℕ :=
  w a.1 + if a.2 = 0 then 0 else 1

def spectral {α : Type*} (m : ℕ) (w : α → ℕ) (f : Coeff α) : Coeff α :=
  fun s => (3*(2*(m:ℚ)+1) - 4*((w s.1 + w s.2.1 + (if s.2.2 = 0 then 0 else 1 : ℕ)):ℚ)) * f s

def normalized {α : Type*} (w : α → ℕ) (f : Coeff α) : Coeff α :=
  fun s => -4*((w s.1 + w s.2.1 + (if s.2.2 = 0 then 0 else 1 : ℕ)):ℚ) * f s

theorem spectral_shift {α : Type*} (m : ℕ) (w : α → ℕ) (f : Coeff α) :
    spectral (m+1) (weightNext w) (J f) = J (spectral m w f) + (6:ℚ) • J f := by
  funext s
  obtain ⟨⟨a,i⟩,⟨b,j⟩,c⟩ := s
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp [spectral,weightNext,J,hi,hj, Pi.smul_apply,smul_eq_mul]
  ring

theorem normalized_commutes {α : Type*} (w : α → ℕ) (f : Coeff α) :
    normalized (weightNext w) (J f) = J (normalized w f) := by
  funext s
  obtain ⟨⟨a,i⟩,⟨b,j⟩,c⟩ := s
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [normalized,weightNext,J,hi,hj]

def normSq {α : Type*} [Fintype α] (f : Coeff α) : ℚ := ∑ s, (f s)^2

theorem norm_preserved {α : Type*} [Fintype α] (f : Coeff α) :
    normSq (J f) = normSq f := by
  simp [normSq, Fintype.sum_prod_type, J, ite_pow, Finset.sum_ite_irrel]

theorem image_preserved {α : Type*} (f : Coeff α) (h : P f = f) :
    P (J f) = J f := by rw [projection_commutes,h]

theorem kernel_preserved {α : Type*} (f : Coeff α) (h : P f = 0) :
    P (J f) = 0 := by rw [projection_commutes,h]; funext s; simp [J]

-- General rank is the number of unordered pairs, with repetitions allowed.
noncomputable def symmetricPairEquiv (n : ℕ) : Sym2 (Fin n) ≃ PairRep n where
  toFun := Sym2.lift ⟨canonical,canonical_swap⟩
  invFun z := Sym2.mk z.val.1 z.val.2
  left_inv := Sym2.ind (fun a b => by
    simp only [Sym2.lift_mk]
    by_cases h : a ≤ b
    · simp [canonical,min_eq_left h,max_eq_right h]
    · have h' : b ≤ a := le_of_not_ge h
      simp [canonical,min_eq_right h',max_eq_left h',Sym2.eq_swap])
  right_inv z := by simp [canonical_ordered]

theorem general_rank (n : ℕ) :
    Module.finrank ℚ (LinearMap.range (PLinear n)) = Nat.choose (n+1) 2 := by
  rw [(rangeEquiv n).finrank_eq, Module.finrank_fintype_fun_eq_card,
    ← Fintype.card_congr (symmetricPairEquiv n),Sym2.card,Fintype.card_fin]

theorem general_nullity (n : ℕ) :
    Module.finrank ℚ (LinearMap.ker (PLinear n)) =
      4*n*n - Nat.choose (n+1) 2 := by
  have h := Submodule.finrank_quotient_add_finrank (LinearMap.ker (PLinear n))
  rw [(PLinear n).quotKerEquivRange.finrank_eq, general_rank,
    Module.finrank_fintype_fun_eq_card] at h
  have hc : Fintype.card (Fin n × Fin n × Fin 4) = 4*n*n := by
    simp only [Fintype.card_prod,Fintype.card_fin]
    ring
  rw [hc] at h
  omega

theorem rank4 : Module.finrank ℚ (LinearMap.range (PLinear 4)) = 10 := by
  rw [general_rank]; decide

theorem nullity4 : Module.finrank ℚ (LinearMap.ker (PLinear 4)) = 54 := by
  have h := Submodule.finrank_quotient_add_finrank (LinearMap.ker (PLinear 4))
  rw [(PLinear 4).quotKerEquivRange.finrank_eq, rank4,
    Module.finrank_fintype_fun_eq_card] at h
  have hc : Fintype.card (Fin 4 × Fin 4 × Fin 4) = 64 := by simp
  rw [hc] at h
  omega

-- Countermodel to necessity of stage two under dynamic conservation alone.
theorem nonselecting_stage_one : (4:ℕ) ≠ 16 ∧
    Module.finrank ℚ (LinearMap.range (PLinear 4)) = 10 ∧
    Module.finrank ℚ (LinearMap.ker (PLinear 4)) = 54 ∧
    (∀ f : Coeff (Fin 4), P (P f) = P f) := by
  exact ⟨by decide,rank4,nullity4,P_idempotent⟩

#print axioms J_add
#print axioms J_smul
#print axioms J_injective
#print axioms projection_commutes
#print axioms closure_commutes
#print axioms spectral_shift
#print axioms normalized_commutes
#print axioms norm_preserved
#print axioms image_preserved
#print axioms kernel_preserved
#print axioms symmetricPairEquiv
#print axioms general_rank
#print axioms general_nullity
#print axioms rank4
#print axioms nullity4
#print axioms nonselecting_stage_one

end ROVGRID.DynamicNestedClosure
