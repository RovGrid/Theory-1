import Mathlib

/- ROVGRID_GeometricInvariance | Theory-1 | c025a0e468611f7329bdad60bde4a68c6e8411c0 | ROVGRID_GeometricInvariance.lean | historical check 50040646496 -/
section
/-! Geometric invariance of the binary distinction.
A split null half-space and a perfect cross-pairing are geometric
hypotheses; the selected cardinality is a conclusion. No physical
necessity or uniqueness outside these hypotheses is asserted. -/
namespace ROVGRID.GeometricInvariance

open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev H := Fin 16
abbrev V := H × H

def dot4 (x y : H) : ZMod 2 :=
  ∑ i : Fin 4, if x.val.testBit i.val && y.val.testBit i.val then 1 else 0

def zeroCount {W : Type*} [Fintype W] (q : W → ZMod 2) : ℕ :=
  ∑ v : W, if q v = 0 then 1 else 0

def selectedCount {W : Type*} [Fintype W] (q : W → ZMod 2) : ℕ :=
  ∑ p : Fin 4 × W, if p.1 = 0 ∧ q p.2 = 0 then 1 else 0

def complementCount {W : Type*} [Fintype W] (q : W → ZMod 2) : ℕ :=
  ∑ p : Fin 4 × W, if p.1 = 0 ∧ q p.2 = 0 then 0 else 1

theorem coordinate_invariance {W U : Type*} [Fintype W] [Fintype U]
    (e : W ≃ U) (q : U → ZMod 2) :
    zeroCount (fun w => q (e w)) = zeroCount q := by
  unfold zeroCount
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem fiber_count (x : H) (c : ZMod 2) :
    (∑ y : H, if dot4 x y + c = 0 then (1:ℕ) else 0) =
      if x = 0 then (if c = 0 then 16 else 0) else 8 := by
  revert x c
  decide +kernel

/-- All charts with a null half-space and perfect cross pairing. -/
def SplitGeometry (q : V → ZMod 2) : Prop :=
  (∀ y : H, q (0,y) = 0) ∧
  (∀ x y : H, q (x,y) + q (x,0) + q (0,y) = dot4 x y)

theorem split_fiber (q : V → ZMod 2) (h : SplitGeometry q) (x : H) :
    (∑ y : H, if q (x,y) = 0 then (1:ℕ) else 0) =
      if x = 0 then 16 else 8 := by
  have he (y : H) : q (x,y) = dot4 x y + q (x,0) := by
    have hc := h.2 x y
    rw [h.1 y, add_zero] at hc
    exact (show ∀ a b c : ZMod 2, a+b=c → a=c+b by decide) _ _ _ hc
  calc
    (∑ y : H, if q (x,y)=0 then (1:ℕ) else 0) =
        ∑ y : H, if dot4 x y+q (x,0)=0 then (1:ℕ) else 0 := by
          apply Finset.sum_congr rfl
          intro y _
          rw [he y]
    _ = _ := by
      rw [fiber_count]
      by_cases hx : x=0
      · subst x
        simp [h.1 0]
      · simp [hx]

theorem split_zero_count (q : V → ZMod 2) (h : SplitGeometry q) :
    zeroCount q = 136 := by
  unfold zeroCount
  rw [Fintype.sum_prod_type]
  simp_rw [split_fiber q h]
  decide +kernel

theorem selected_eq_zeroCount {W : Type*} [Fintype W] (q : W → ZMod 2) :
    selectedCount q = zeroCount q := by
  unfold selectedCount
  rw [Fintype.sum_prod_type]
  have h (g : Fin 4) :
      (∑ v : W, if g=0 ∧ q v=0 then (1:ℕ) else 0) =
      if g=0 then zeroCount q else 0 := by
    by_cases hg : g=0 <;> simp [hg,zeroCount]
  simp_rw [h]
  simp

theorem total_count {W : Type*} [Fintype W] (q : W → ZMod 2)
    (hc : Fintype.card W = 256) :
    selectedCount q + complementCount q = 1024 := by
  unfold selectedCount complementCount
  rw [← Finset.sum_add_distrib]
  calc
    (∑ p : Fin 4 × W,
      ((if p.1=0 ∧ q p.2=0 then (1:ℕ) else 0) +
       (if p.1=0 ∧ q p.2=0 then (0:ℕ) else 1))) =
        ∑ _ : Fin 4 × W, (1:ℕ) := by
          apply Finset.sum_congr rfl
          intro p _
          split_ifs <;> decide
    _ = 1024 := by simp [Fintype.card_prod,hc]

/-- Coordinate-independent closure for ANY finite space admitting the chart. -/
theorem universal_geometric_lock {W : Type*} [Fintype W]
    (e : V ≃ W) (q : W → ZMod 2)
    (h : SplitGeometry (fun v => q (e v))) :
    selectedCount q = 136 ∧ complementCount q = 888 := by
  have hz := split_zero_count (fun v => q (e v)) h
  rw [coordinate_invariance e q] at hz
  have hs := selected_eq_zeroCount q
  have hc : Fintype.card W=256 := by
    rw [← Fintype.card_congr e]
    norm_num [V,H,Fintype.card_prod]
  have ht := total_count q hc
  omega

def hyperbolic (p : V) : ZMod 2 := dot4 p.1 p.2

theorem hyperbolic_split : SplitGeometry hyperbolic := by
  constructor
  · intro y
    revert y
    decide +kernel
  · intro x y
    revert x y
    decide +kernel

theorem all_relabelings (e : V ≃ V) :
    selectedCount (fun v => hyperbolic (e v)) = 136 ∧
    complementCount (fun v => hyperbolic (e v)) = 888 := by
  apply universal_geometric_lock e.symm
  simpa using hyperbolic_split

def affineForm (a b : H) (p : V) : ZMod 2 :=
  dot4 p.1 p.2 + dot4 a p.2 + dot4 p.1 b

theorem affine_fiber (a x : H) (c : ZMod 2) :
    (∑ y : H, if dot4 x y + dot4 a y + c = 0 then (1:ℕ) else 0) =
      if x=a then (if c=0 then 16 else 0) else 8 := by
  revert a x c
  decide +kernel

/-- All 256 linear perturbations of the fixed hyperbolic form:
the sign is determined by the Arf invariant dot4 a b. -/
theorem affine_zero_count (a b : H) :
    zeroCount (affineForm a b) = if dot4 a b=0 then 136 else 120 := by
  unfold zeroCount
  rw [Fintype.sum_prod_type]
  calc
    (∑ x : H, ∑ y : H, if affineForm a b (x,y)=0 then (1:ℕ) else 0) =
        ∑ x : H, if x=a then (if dot4 x b=0 then 16 else 0) else 8 := by
          apply Finset.sum_congr rfl
          intro x _
          change (∑ y : H, if dot4 x y+dot4 a y+dot4 x b=0 then (1:ℕ) else 0) = _
          exact affine_fiber a x (dot4 x b)
    _ = _ := by
      revert a b
      decide +kernel

theorem arf_lock (a b : H) :
    selectedCount (affineForm a b)=136 ↔ dot4 a b=0 := by
  rw [selected_eq_zeroCount,affine_zero_count]
  split_ifs <;> simp_all

def elliptic (p : V) : ZMod 2 := affineForm 1 1 p

theorem elliptic_count : selectedCount elliptic=120 := by
  rw [selected_eq_zeroCount]
  unfold elliptic
  rw [affine_zero_count]
  decide

theorem elliptic_excluded (e : V ≃ V) :
    ¬ SplitGeometry (fun v => elliptic (e v)) := by
  intro h
  have he := (universal_geometric_lock e elliptic h).1
  have hc := elliptic_count
  omega

abbrev Bits := Fin 8 → ZMod 2

def paired (x : Bits) : ZMod 2 :=
  x 0*x 1+x 2*x 3+x 4*x 5+x 6*x 7

def permute (p : Equiv.Perm (Fin 8)) : Bits ≃ Bits where
  toFun x := fun i => x (p i)
  invFun x := fun i => x (p.symm i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

theorem paired_count : zeroCount paired = 136 := by decide +kernel

theorem every_coordinate_permutation (p : Equiv.Perm (Fin 8)) :
    selectedCount (fun x => paired (permute p x)) = 136 ∧
    complementCount (fun x => paired (permute p x)) = 888 := by
  have hz := coordinate_invariance (permute p) paired
  rw [paired_count] at hz
  have hs := selected_eq_zeroCount (fun x => paired (permute p x))
  have ht := total_count (fun x => paired (permute p x))
    (by norm_num [Bits,Fintype.card_fun])
  omega

#print axioms coordinate_invariance
#print axioms fiber_count
#print axioms split_fiber
#print axioms split_zero_count
#print axioms selected_eq_zeroCount
#print axioms total_count
#print axioms universal_geometric_lock
#print axioms hyperbolic_split
#print axioms all_relabelings
#print axioms affine_fiber
#print axioms affine_zero_count
#print axioms arf_lock
#print axioms elliptic_count
#print axioms elliptic_excluded
#print axioms paired_count
#print axioms every_coordinate_permutation

/-! A real operator on a two-state factor and a sixteen-state factor.
Invariance under both local Pauli conjugations forces the identity
on the two-state factor; transpose symmetry then forces a symmetric
matrix on the remaining factor. These are physical symmetry hypotheses,
not consequences of quantum mechanics without an assumption. -/
abbrev Blocks := Bool → Bool → H → H → ℝ

def zSign (b : Bool) : ℝ := if b then -1 else 1

def LocalInvariant (M : Blocks) : Prop :=
  (∀ b c i j, M (!b) (!c) i j = M b c i j) ∧
  (∀ b c i j, zSign b*zSign c*M b c i j=M b c i j)

def TransposeInvariant (M : Blocks) : Prop :=
  ∀ b c i j, M c b j i=M b c i j

theorem local_commutant (M : Blocks) :
    LocalInvariant M ↔ ∃ B : H → H → ℝ,
      ∀ b c i j, M b c i j = if b=c then B i j else 0 := by
  constructor
  · intro h
    refine ⟨fun i j => M false false i j, ?_⟩
    intro b c i j
    cases b <;> cases c
    · rfl
    · have hz := h.2 false true i j
      norm_num [zSign] at hz
      change M false true i j=0
      linarith
    · have hz := h.2 true false i j
      norm_num [zSign] at hz
      change M true false i j=0
      linarith
    · exact (h.1 true true i j).symm
  · rintro ⟨B,hB⟩
    constructor
    · intro b c i j
      simp only [hB]
      cases b <;> cases c <;> rfl
    · intro b c i j
      simp only [hB]
      cases b <;> cases c <;> norm_num [zSign]

theorem symmetric_commutant (M : Blocks)
    (hL : LocalInvariant M) (hT : TransposeInvariant M) :
    ∃ B : H → H → ℝ, (∀ i j, B j i=B i j) ∧
      ∀ b c i j, M b c i j=if b=c then B i j else 0 := by
  obtain ⟨B,hB⟩ := (local_commutant M).mp hL
  refine ⟨B,?_ ,hB⟩
  intro i j
  have h := hT false false i j
  simpa [hB] using h

theorem symmetric_coordinates :
    ((Finset.univ : Finset (H × H)).filter (fun p => p.1 ≤ p.2)).card=136 := by
  decide +kernel

theorem operator_partition :
    Fintype.card (Bool × H)=32 ∧
    Fintype.card ((Bool × H) × (Bool × H))=1024 ∧
    1024-((Finset.univ : Finset (H × H)).filter (fun p => p.1 ≤ p.2)).card=888 := by
  rw [symmetric_coordinates]
  decide

#print axioms local_commutant
#print axioms symmetric_commutant
#print axioms symmetric_coordinates
#print axioms operator_partition

end ROVGRID.GeometricInvariance
end
