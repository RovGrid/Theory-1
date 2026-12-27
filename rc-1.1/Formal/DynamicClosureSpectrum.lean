import Mathlib

namespace ROVGRID.DynamicClosureSpectrum

-- Coordinates in a basis with one constant direction and three contrast
-- directions. Reversal interchanges the left block and reversed right block.
abbrev Coeff (α : Type*) := (α × α × Fin 4) → ℚ

def P {α : Type*} (f : Coeff α) : Coeff α :=
  fun x => if x.2.2 = 0 then (f x + f (x.2.1,x.1,x.2.2))/2 else 0

def B {α : Type*} (f : Coeff α) : Coeff α := (8 : ℚ) • P f

theorem P_idempotent {α : Type*} (f : Coeff α) : P (P f) = P f := by
  funext x
  obtain ⟨a,b,c⟩ := x
  by_cases hc : c = 0
  · simp [P,hc]
    ring
  · simp [P,hc]

theorem P_linear_add {α : Type*} (f g : Coeff α) : P (f+g) = P f + P g := by
  funext x
  by_cases h : x.2.2 = 0
  · simp [P,h, Pi.add_apply]
    ring
  · simp [P,h]

theorem P_linear_smul {α : Type*} (r : ℚ) (f : Coeff α) : P (r • f) = r • P f := by
  funext x
  by_cases h : x.2.2 = 0
  · simp [P,h, Pi.smul_apply, smul_eq_mul]
    ring
  · simp [P,h]

theorem B_squared {α : Type*} (f : Coeff α) : B (B f) = (8 : ℚ) • B f := by
  simp only [B, P_linear_smul, P_idempotent]

theorem image_characterization {α : Type*} (f : Coeff α) :
    P f = f ↔
      (∀ a b c, c ≠ 0 → f (a,b,c) = 0) ∧
      (∀ a b, f (a,b,0) = f (b,a,0)) := by
  constructor
  · intro h
    constructor
    · intro a b c hc
      have hx := congrFun h (a,b,c)
      simpa [P,hc,Eq.comm] using hx
    · intro a b
      have hx := congrFun h (a,b,0)
      simp [P] at hx
      linarith
  · rintro ⟨hz,hs⟩
    funext x
    obtain ⟨a,b,c⟩ := x
    by_cases hc : c = 0
    · subst c
      simp [P,hs a b]
    · simp [P,hc,hz a b c hc]

theorem decomposition {α : Type*} (f : Coeff α) :
    P (P f) = P f ∧ P (f-P f) = 0 ∧ P f + (f-P f) = f := by
  have h : P (f-P f) + P (P f) = P f := by
    rw [← P_linear_add]
    congr 1
    abel
  rw [P_idempotent] at h
  exact ⟨P_idempotent f, add_right_cancel (h.trans (zero_add _).symm), by abel⟩

-- m=2: block labels 0..15 encode two base-four eigendirections.
def blockWeight (a : Fin 16) : Nat :=
  (if a.val / 4 = 0 then 0 else 1) + (if a.val % 4 = 0 then 0 else 1)

abbrev State := Fin 16 × Fin 16 × Fin 4
def weight (s : State) : Nat :=
  blockWeight s.1 + blockWeight s.2.1 + (if s.2.2 = 0 then 0 else 1)

def rep (s : State) : Prop := s.2.2 = 0 ∧ s.1.val ≤ s.2.1.val
instance (s : State) : Decidable (rep s) := by unfold rep; infer_instance

def ambientCount (j : Nat) : Nat :=
  (Finset.univ.filter (fun s : State => weight s = j)).card
def projectionCount (j : Nat) : Nat :=
  (Finset.univ.filter (fun s : State => weight s = j ∧ rep s)).card
def complementCount (j : Nat) : Nat := ambientCount j - projectionCount j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem spectrum_counts :
    (List.range 6).map projectionCount = [1,6,30,54,45,0] ∧
    (List.range 6).map ambientCount = [1,15,90,270,405,243] ∧
    (List.range 6).map complementCount = [0,9,60,216,360,243] := by
  decide +kernel

def lambda (j : Nat) : ℤ := 15-4*(j:ℤ)
theorem eigenvalue_labels : (List.range 6).map lambda = [15,11,7,3,-1,-5] := by decide

-- Explicit range coordinates, not just a numerical equality of counts.
def PLinear (n : Nat) : Coeff (Fin n) →ₗ[ℚ] Coeff (Fin n) where
  toFun := P
  map_add' := P_linear_add
  map_smul' := P_linear_smul

abbrev PairRep (n : Nat) := {x : Fin n × Fin n // x.1 ≤ x.2}

def canonical {n : Nat} (a b : Fin n) : PairRep n :=
  ⟨(min a b,max a b), min_le_max⟩

theorem canonical_swap {n : Nat} (a b : Fin n) :
    canonical a b = canonical b a := by
  apply Subtype.ext
  simp [canonical,min_comm,max_comm]

theorem canonical_ordered {n : Nat} (x : PairRep n) :
    canonical x.val.1 x.val.2 = x := by
  apply Subtype.ext
  simp [canonical,min_eq_left x.property,max_eq_right x.property]

def extend {n : Nat} (g : PairRep n → ℚ) : Coeff (Fin n) :=
  fun s => if s.2.2 = 0 then g (canonical s.1 s.2.1) else 0

theorem extend_fixed {n : Nat} (g : PairRep n → ℚ) : P (extend g) = extend g := by
  apply (image_characterization (extend g)).mpr
  constructor
  · intro a b c hc
    simp [extend,hc]
  · intro a b
    simp [extend,canonical_swap]

noncomputable def rangeEquiv (n : Nat) :
    LinearMap.range (PLinear n) ≃ₗ[ℚ] (PairRep n → ℚ) where
  toFun f := fun r => f.val (r.val.1,r.val.2,0)
  invFun g := ⟨extend g, ⟨extend g, extend_fixed g⟩⟩
  left_inv f := by
    apply Subtype.ext
    funext s
    obtain ⟨a,b,c⟩ := s
    have hf : P f.val = f.val := by
      obtain ⟨g,hg⟩ := f.property
      change P g = f.val at hg
      rw [← hg,P_idempotent]
    obtain ⟨hz,hs⟩ := (image_characterization f.val).mp hf
    by_cases hc : c = 0
    · subst c
      by_cases hab : a ≤ b
      · simp [extend,canonical,min_eq_left hab,max_eq_right hab]
      · have hba : b ≤ a := le_of_not_ge hab
        simp [extend,canonical,min_eq_right hba,max_eq_left hba,hs b a]
    · simp [extend,hc,hz a b c hc]
  right_inv g := by
    funext r
    simp [extend,canonical_ordered]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pairRep16_count : Fintype.card (PairRep 16) = 136 := by decide +kernel

theorem rank16 : Module.finrank ℚ (LinearMap.range (PLinear 16)) = 136 := by
  rw [(rangeEquiv 16).finrank_eq, Module.finrank_fintype_fun_eq_card, pairRep16_count]

theorem nullity16 : Module.finrank ℚ (LinearMap.ker (PLinear 16)) = 888 := by
  have h := Submodule.finrank_quotient_add_finrank (LinearMap.ker (PLinear 16))
  rw [(PLinear 16).quotKerEquivRange.finrank_eq, rank16,
    Module.finrank_fintype_fun_eq_card] at h
  have hcard : Fintype.card (Fin 16 × Fin 16 × Fin 4) = 1024 := by simp
  rw [hcard] at h
  omega

-- This spectral operator is diagonal in the chosen eigencoordinates; it is
-- distinct from B=8P, which has only eigenvalues 0 and 8.
def H (f : Coeff (Fin 16)) : Coeff (Fin 16) :=
  fun s => (lambda (weight s) : ℚ) * f s

theorem weight_reversal (s : State) :
    weight (s.2.1,s.1,s.2.2) = weight s := by
  obtain ⟨a,b,c⟩ := s
  change blockWeight b + blockWeight a + (if c = 0 then 0 else 1) = blockWeight a + blockWeight b + (if c = 0 then 0 else 1)
  omega

theorem H_commutes_P (f : Coeff (Fin 16)) : H (P f) = P (H f) := by
  funext s
  by_cases hc : s.2.2 = 0
  · have hw := weight_reversal s
    rw [hc] at hw
    simp [H,P,hc,hw]
    ring
  · simp [H,P,hc]

#print axioms P_idempotent
#print axioms P_linear_add
#print axioms P_linear_smul
#print axioms B_squared
#print axioms image_characterization
#print axioms decomposition
#print axioms spectrum_counts
#print axioms eigenvalue_labels
#print axioms weight_reversal
#print axioms H_commutes_P
#print axioms rangeEquiv
#print axioms pairRep16_count
#print axioms rank16
#print axioms nullity16

end ROVGRID.DynamicClosureSpectrum
