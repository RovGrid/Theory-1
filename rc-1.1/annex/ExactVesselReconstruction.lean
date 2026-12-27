import Mathlib
namespace ROVGRID.ExactVesselReconstruction

def FullXZ {X Y Z : Type*} (S : X → Y → Z → Prop) :=
  ∀ x z, ∃ y, S x y z
def FullYZ {X Y Z : Type*} (S : X → Y → Z → Prop) :=
  ∀ y z, ∃ x, S x y z
def FreeAssembly {X Y Z : Type*} (S : X → Y → Z → Prop) :=
  ∀ x x' y y' z, S x y z → S x' y' z → S x y' z

theorem reconstruct {X Y Z : Type*} (S : X → Y → Z → Prop)
    (hx : FullXZ S) (hy : FullYZ S) (hf : FreeAssembly S) :
    ∀ x y z, S x y z := by
  intro x y z
  obtain ⟨y0, h0⟩ := hx x z
  obtain ⟨x0, h1⟩ := hy y z
  exact hf x x0 y0 y z h0 h1

theorem exact_reconstruction {X Y Z : Type*} [Nonempty X] [Nonempty Y]
    (S : X → Y → Z → Prop) :
    (FullXZ S ∧ FullYZ S ∧ FreeAssembly S) ↔ (∀ x y z, S x y z) := by
  constructor
  · rintro ⟨hx,hy,hf⟩
    exact reconstruct S hx hy hf
  · intro h
    obtain ⟨x0⟩ := ‹Nonempty X›
    obtain ⟨y0⟩ := ‹Nonempty Y›
    exact ⟨fun x z => ⟨y0,h x y0 z⟩, fun y z => ⟨x0,h x0 y z⟩,
      fun x _ _ y' z _ _ => h x y' z⟩

-- All three pair projections are full, but a triple is absent.
def witness (x : Fin 8) (y : Fin 20) (z : Fin 26) : Prop :=
  x.val = (y.val+z.val)%8
instance (x : Fin 8) (y : Fin 20) (z : Fin 26) :
    Decidable (witness x y z) := by unfold witness; infer_instance
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem witness_projections :
    (∀ x : Fin 8, ∀ y : Fin 20, ∃ z : Fin 26, witness x y z) ∧
    (∀ x : Fin 8, ∀ z : Fin 26, ∃ y : Fin 20, witness x y z) ∧
    (∀ y : Fin 20, ∀ z : Fin 26, ∃ x : Fin 8, witness x y z) := by
  decide +kernel
theorem witness_not_full : ¬ witness 1 0 0 := by decide
def witnessSet : Finset (Fin 8 × Fin 20 × Fin 26) :=
  Finset.univ.filter (fun p => witness p.1 p.2.1 p.2.2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem witness_count : witnessSet.card = 520 := by decide +kernel

-- Positive, ordered integral edges. The extreme face products are inputs.
theorem extreme_projection_criterion (p q y : Nat) (hy : 0 < y) :
    (∃ x z : Nat, 0 < x ∧ x < y ∧ y < z ∧ x*y=p ∧ y*z=q) ↔
      (0 < p ∧ y ∣ p ∧ y ∣ q ∧ p < y*y ∧ y*y < q) := by
  constructor
  · rintro ⟨x,z,hx,hxy,hyz,hp,hq⟩
    exact ⟨by rw [← hp]; positivity, ⟨x, hp.symm.trans (Nat.mul_comm x y)⟩, ⟨z,hq.symm⟩,
      by rw [← hp]; exact Nat.mul_lt_mul_of_pos_right hxy hy,
      by rw [← hq]; exact Nat.mul_lt_mul_of_pos_left hyz hy⟩
  · rintro ⟨hp,⟨x,hx⟩,⟨z,hz⟩,hlo,hhi⟩
    have hx0 : 0 < x := by
      by_contra hn
      have e : x = 0 := by omega
      simp [e] at hx
      omega
    have hxy : x < y := by
      by_contra hn
      have hle : y ≤ x := by omega
      have e := Nat.mul_le_mul_left y hle
      omega
    have hyz : y < z := by
      by_contra hn
      have hle : z ≤ y := by omega
      have e := Nat.mul_le_mul_left y hle
      omega
    exact ⟨x,z,hx0,hxy,hyz,by rw [hx]; exact Nat.mul_comm x y,hz.symm⟩

theorem extremes_product (p q x y z : Nat) (hp : x*y=p) (hq : y*z=q) :
    x*z*(y*y) = p*q := by rw [← hp,← hq]; ring

theorem extreme_concrete (x y z : Nat) (hx : 0<x) (hxy : x<y) (hyz : y<z)
    (hp : x*y=160) (hq : y*z=520) :
    x=8 ∧ y=20 ∧ z=26 := by
  have hy : 0<y := by omega
  have hlo : 160 < y*y := by
    rw [← hp]
    exact Nat.mul_lt_mul_of_pos_right hxy hy
  have hhi : y*y < 520 := by
    rw [← hq]
    exact Nat.mul_lt_mul_of_pos_left hyz hy
  have hb : y ≤ 22 := by
    by_contra hn
    have he : 23 ≤ y := by omega
    have hh := Nat.mul_le_mul he he
    omega
  interval_cases y <;> omega

theorem extreme_faces_sum : (8*20 + 8*26 + 20*26 : Nat) = 888 := by decide

-- Restricted Fermat branch only; not unrestricted Mordell uniqueness.
theorem restricted_fermat_factor (A : ℤ) :
    A^3-(2*A-1)^2-2=(A-3)*(A^2-A+1) := by ring
theorem restricted_fermat_select (A : ℤ) :
    A^3-(2*A-1)^2=2 ↔ A=3 := by
  constructor
  · intro h
    have e := restricted_fermat_factor A
    have hp : 0 < A^2-A+1 := by nlinarith [sq_nonneg (2*A-1)]
    have hz : (A-3)*(A^2-A+1)=0 := by linarith
    rcases mul_eq_zero.mp hz with h1|h2
    · omega
    · omega
  · rintro rfl
    decide

theorem anchor_cuboid (x y : Nat) (hx : 0<x) (hxy : x≤y) (hy : y≤26)
    (h : x*y+26*x+26*y=888) : x=8 ∧ y=20 := by
  interval_cases y <;> omega

-- Doubling on the canonical residues, expressed without ambiguous moduli.
def step (M x : ℤ) : ℤ := if 2*x<M then 2*x else 2*x-M
theorem step_mod (M x : ℤ) (hx : 0≤x) (h : x<M) :
    step M x = (2*x)%M := by
  unfold step
  split_ifs with hl
  · exact (Int.emod_eq_of_lt (by omega) hl).symm
  · have e : (2*x-M)%M = 2*x-M := Int.emod_eq_of_lt (by omega) (by omega)
    have f : (2*x-M)%M = (2*x)%M := by simp
    exact e.symm.trans f

theorem ordered_two_cycle (M x y : ℤ) (hx : 0≤x) (hxy : x<y) (hy : y<M) :
    (step M x=y ∧ step M y=x) ↔ (M=3*x ∧ y=2*x) := by
  constructor
  · rintro ⟨h1,h2⟩
    unfold step at h1 h2
    split_ifs at h1 h2 <;> omega
  · rintro ⟨h1,h2⟩
    unfold step
    split_ifs <;> omega
theorem two_cycle_iff (M : ℤ) (hM : 0<M) :
    (∃ x y : ℤ, 0≤x ∧ x<y ∧ y<M ∧ step M x=y ∧ step M y=x) ↔ 3∣M := by
  constructor
  · rintro ⟨x,y,hx,hxy,hy,hs⟩
    exact ⟨x,((ordered_two_cycle M x y hx hxy hy).mp hs).1⟩
  · rintro ⟨x,hx⟩
    have h0 : 0<x := by omega
    exact ⟨x,2*x,by omega,by omega,by omega,
      (ordered_two_cycle M x (2*x) (by omega) (by omega) (by omega)).mpr ⟨hx,rfl⟩⟩

#print axioms reconstruct
#print axioms exact_reconstruction
#print axioms witness_projections
#print axioms witness_not_full
#print axioms witness_count
#print axioms extreme_projection_criterion
#print axioms extremes_product
#print axioms extreme_concrete
#print axioms extreme_faces_sum
#print axioms restricted_fermat_factor
#print axioms restricted_fermat_select
#print axioms anchor_cuboid
#print axioms step_mod
#print axioms ordered_two_cycle
#print axioms two_cycle_iff
end ROVGRID.ExactVesselReconstruction
