import Mathlib

/- Source: rg_extract/ROVGRID_1_1_Codex_Handoff/candidates/RovGrid12.lean -/
section
/-!
# ROVGRID 1.2 — private working revision

The closure relation is an explicit hypothesis, not a consequence of
J alone. The central result is joint uniqueness over the rationals.
No version bump, new axioms, or reliance on a private implementation of sqrt.
Compilation has not yet been performed in the author's target Mathlib.
-/

namespace RovGrid

open Function

/-! ## 1. Named coordinates and cyclic symmetry -/

structure Vec4 (R : Type*) where
  x : R
  y : R
  z : R
  w : R
  deriving DecidableEq

def J {R : Type*} [Neg R] (v : Vec4 R) : Vec4 R :=
  ⟨-v.y, v.x, -v.w, v.z⟩

def J2 {R : Type*} [Neg R] (v : Vec4 R) : Vec4 R := J (J v)

@[simp] theorem J_x {R : Type*} [Neg R] (v : Vec4 R) : (J v).x = -v.y := rfl
@[simp] theorem J_y {R : Type*} [Neg R] (v : Vec4 R) : (J v).y = v.x := rfl
@[simp] theorem J_z {R : Type*} [Neg R] (v : Vec4 R) : (J v).z = -v.w := rfl
@[simp] theorem J_w {R : Type*} [Neg R] (v : Vec4 R) : (J v).w = v.z := rfl

theorem J_two {R : Type*} [Neg R] (v : Vec4 R) :
    J2 v = ⟨-v.x, -v.y, -v.z, -v.w⟩ := by
  cases v
  rfl

@[simp] theorem J_four {R : Type*} [AddGroup R] (v : Vec4 R) :
    J (J (J (J v))) = v := by
  cases v
  simp [J]

theorem J_periodic {R : Type*} [AddGroup R] (v : Vec4 R) :
    Function.IsPeriodicPt J 4 v := by
  change J (J (J (J v))) = v
  exact J_four v

def ValidFoldOrder (n : ℕ) : Prop := n ∣ 4

theorem J_period_dvd {R : Type*} [AddGroup R] (v : Vec4 R) :
    ValidFoldOrder (Function.minimalPeriod J v) :=
  (J_periodic v).minimalPeriod_dvd

theorem fold_order_cases (n : ℕ) (h : ValidFoldOrder n) :
    n = 1 ∨ n = 2 ∨ n = 4 := by
  unfold ValidFoldOrder at h
  have hn : n ≤ 4 := Nat.le_of_dvd (by decide) h
  interval_cases n <;> norm_num at *

/-! ## 2. Shell polynomial and the explicit geometric balance model -/

def D (r : ℚ) : ℚ := (2*r + 1)^4 - (2*r - 1)^4

@[simp] theorem D_zero : D 0 = 0 := by norm_num [D]

theorem D_closed_form (r : ℚ) : D r = 64*r^3 + 16*r := by
  unfold D
  ring

theorem D_scaled (a k : ℚ) : D (a*k/2) = 8*a^3*k^3 + 8*a*k := by
  rw [D_closed_form]
  ring

theorem D_at_three_half (k : ℚ) : D (3*k/2) = 216*k^3 + 24*k := by
  rw [D_scaled]
  ring

/-- The right side counts two cubic arrays of side 4*k when the scale is integral.
    The equality with the shell sum is the balance condition under study. -/
def BoundaryScale (k : ℚ) : ℚ := 2*(4*k)^3

theorem boundary_scale_formula (k : ℚ) : BoundaryScale k = 128*k^3 := by
  unfold BoundaryScale
  ring

def JointClosure (A p q : ℕ) (k : ℚ) : Prop :=
  D ((A : ℚ)*k/2)/(p : ℚ) + D (((A : ℚ)-1)*k/2)/(q : ℚ) =
    BoundaryScale k

def C1 (A p q : ℕ) : ℚ :=
  8*(A : ℚ)^3/(p : ℚ) + 8*((A : ℚ)-1)^3/(q : ℚ) - 128

def C0 (A p q : ℕ) : ℚ :=
  8*(A : ℚ)/(p : ℚ) + 8*((A : ℚ)-1)/(q : ℚ)

/-- Reduction without cancellation of a possibly zero p or q.
    Only k is cancelled, and it is explicitly positive. -/
theorem joint_reduction (A p q : ℕ) (k : ℚ) (hk : 0 < k)
    (h : JointClosure A p q k) : C1 A p q*k^2 + C0 A p q = 0 := by
  unfold JointClosure at h
  rw [D_scaled, D_scaled, boundary_scale_formula] at h
  have hf : k * (C1 A p q*k^2 + C0 A p q) = 0 := by
    unfold C1 C0
    simp only [div_eq_mul_inv] at h ⊢
    linear_combination h
  exact (mul_eq_zero.mp hf).resolve_left (ne_of_gt hk)

/-! ## 3. Uniform exclusion of every A >= 4 -/

private theorem coeff_large (A p q : ℕ) (hA : 4 ≤ A)
    (hp : ValidFoldOrder p) (hq : ValidFoldOrder q) :
    54 ≤ C1 A p q ∧ 14 ≤ C0 A p q := by
  have ha : (4 : ℚ) ≤ (A : ℚ) := by exact_mod_cast hA
  have hb : (3 : ℚ) ≤ (A : ℚ)-1 := by linarith
  have ha3 : (4 : ℚ)^3 ≤ (A : ℚ)^3 := by gcongr
  have hb3 : (3 : ℚ)^3 ≤ ((A : ℚ)-1)^3 := by gcongr
  norm_num at ha3 hb3
  rcases fold_order_cases p hp with rfl | rfl | rfl <;>
    rcases fold_order_cases q hq with rfl | rfl | rfl <;>
    constructor
  all_goals
    first
    | (norm_num [C1]; nlinarith only [ha3, hb3])
    | (norm_num [C0]; linarith only [ha, hb])

theorem joint_A_le_three (A p q : ℕ) (k : ℚ)
    (hp : ValidFoldOrder p) (hq : ValidFoldOrder q) (hk : 0 < k)
    (h : JointClosure A p q k) : A ≤ 3 := by
  by_contra hn
  have hA : 4 ≤ A := by omega
  obtain ⟨hc1, hc0⟩ := coeff_large A p q hA hp hq
  have h1 : 0 < C1 A p q := by linarith
  have h0 : 0 < C0 A p q := by linarith
  have hk2 : 0 < k^2 := by positivity
  exact (ne_of_gt (add_pos (mul_pos h1 hk2) h0))
    (joint_reduction A p q k hk h)

/-! ## 4. Rational square obstructions, using public Mathlib norm_num -/

private theorem nonsquare_elim (c k : ℚ) (hs : k^2 = c)
    (hn : ¬ IsSquare c) : False := by
  apply hn
  refine ⟨k, ?_⟩
  nlinarith only [hs]

private theorem positive_root_two (k : ℚ) (hk : 0 < k) (hs : k^2 = 4) : k = 2 := by
  have hf : (k-2)*(k+2) = 0 := by nlinarith only [hs]
  rcases mul_eq_zero.mp hf with h | h <;> linarith

/-! ## 5. Exhaustive finite reduction at A = 2 and A = 3 -/

private theorem cases_A2 (p q : ℕ) (k : ℚ)
    (hp : ValidFoldOrder p) (hq : ValidFoldOrder q) (hk : 0 < k)
    (h : C1 2 p q*k^2 + C0 2 p q = 0) : False := by
  have hk2 : 0 < k^2 := by positivity
  rcases fold_order_cases p hp with rfl | rfl | rfl <;>
    rcases fold_order_cases q hq with rfl | rfl | rfl
  all_goals norm_num [C1, C0] at h
  -- p = 1, q = 1
  · have hs : k^2 = (3 / 7 : ℚ) := by linarith only [h]
    exact nonsquare_elim _ k hs (by norm_num)
  -- p = 1, q = 2
  · have hs : k^2 = (1 / 3 : ℚ) := by linarith only [h]
    exact nonsquare_elim _ k hs (by norm_num)
  -- p = 1, q = 4
  · have hs : k^2 = (9 / 31 : ℚ) := by linarith only [h]
    exact nonsquare_elim _ k hs (by norm_num)
  -- p = 2, q = 1
  · have hs : k^2 = (2 / 11 : ℚ) := by linarith only [h]
    exact nonsquare_elim _ k hs (by norm_num)
  -- p = 2, q = 2
  · have hs : k^2 = (3 / 23 : ℚ) := by linarith only [h]
    exact nonsquare_elim _ k hs (by norm_num)
  -- p = 2, q = 4
  · have hs : k^2 = (5 / 47 : ℚ) := by linarith only [h]
    exact nonsquare_elim _ k hs (by norm_num)
  -- p = 4, q = 1
  · have hs : k^2 = (3 / 26 : ℚ) := by linarith only [h]
    exact nonsquare_elim _ k hs (by norm_num)
  -- p = 4, q = 2
  · have hs : k^2 = (2 / 27 : ℚ) := by linarith only [h]
    exact nonsquare_elim _ k hs (by norm_num)
  -- p = 4, q = 4
  · have hs : k^2 = (3 / 55 : ℚ) := by linarith only [h]
    exact nonsquare_elim _ k hs (by norm_num)

private theorem cases_A3 (p q : ℕ) (k : ℚ)
    (hp : ValidFoldOrder p) (hq : ValidFoldOrder q) (hk : 0 < k)
    (h : C1 3 p q*k^2 + C0 3 p q = 0) : p = 2 ∧ q = 4 ∧ k = 2 := by
  have hk2 : 0 < k^2 := by positivity
  rcases fold_order_cases p hp with rfl | rfl | rfl <;>
    rcases fold_order_cases q hq with rfl | rfl | rfl
  all_goals norm_num [C1, C0] at h
  -- p = 1, q = 1
  · exfalso
    linarith only [h, hk2]
  -- p = 1, q = 2
  · exfalso
    linarith only [h, hk2]
  -- p = 1, q = 4
  · exfalso
    linarith only [h, hk2]
  -- p = 2, q = 1
  · exfalso
    linarith only [h, hk2]
  -- p = 2, q = 2
  · exfalso
    linarith only [h, hk2]
  -- p = 2, q = 4
  · have hs : k^2 = 4 := by linarith only [h]
    exact ⟨rfl, rfl, positive_root_two k hk hs⟩
  -- p = 4, q = 1
  · exfalso
    have hs : k^2 = (11 / 5 : ℚ) := by linarith only [h]
    exact nonsquare_elim _ k hs (by norm_num)
  -- p = 4, q = 2
  · exfalso
    have hs : k^2 = (1 / 3 : ℚ) := by linarith only [h]
    exact nonsquare_elim _ k hs (by norm_num)
  -- p = 4, q = 4
  · exfalso
    have hs : k^2 = (5 / 29 : ℚ) := by linarith only [h]
    exact nonsquare_elim _ k hs (by norm_num)

/-! ## 6. Master theorem and previous V10/V11 statements as corollaries -/

theorem joint_unique_closure (A p q : ℕ) (k : ℚ)
    (hA : 2 ≤ A) (hp : ValidFoldOrder p) (hq : ValidFoldOrder q)
    (hk : 0 < k) (h : JointClosure A p q k) :
    A = 3 ∧ p = 2 ∧ q = 4 ∧ k = 2 := by
  have hmax := joint_A_le_three A p q k hp hq hk h
  have hc := joint_reduction A p q k hk h
  have hcases : A = 2 ∨ A = 3 := by omega
  rcases hcases with rfl | rfl
  · exact False.elim (cases_A2 p q k hp hq hk hc)
  · exact ⟨rfl, cases_A3 p q k hp hq hk hc⟩

theorem joint_closure_exists : JointClosure 3 2 4 2 := by
  norm_num [JointClosure, BoundaryScale, D]

theorem joint_closure_iff (A p q : ℕ) (k : ℚ)
    (hA : 2 ≤ A) (hp : ValidFoldOrder p) (hq : ValidFoldOrder q) (hk : 0 < k) :
    JointClosure A p q k ↔ A = 3 ∧ p = 2 ∧ q = 4 ∧ k = 2 := by
  constructor
  · exact joint_unique_closure A p q k hA hp hq hk
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact joint_closure_exists

def ShellBalanceV10 (A : ℕ) (k : ℚ) : Prop := JointClosure A 2 4 k

def FoldingClosure (p q : ℕ) (k : ℚ) : Prop := JointClosure 3 p q k

theorem rovgrid_v10_unique_closure (A : ℕ) (k : ℚ)
    (hA : 2 ≤ A) (hk : 0 < k) (h : ShellBalanceV10 A k) :
    A = 3 ∧ k = 2 := by
  obtain ⟨ha, _, _, he⟩ := joint_unique_closure A 2 4 k hA
    (by norm_num [ValidFoldOrder] : ValidFoldOrder 2) (by norm_num [ValidFoldOrder] : ValidFoldOrder 4) hk h
  exact ⟨ha, he⟩

theorem unique_folding_closure (p q : ℕ) (k : ℚ)
    (hp : ValidFoldOrder p) (hq : ValidFoldOrder q) (hk : 0 < k)
    (h : FoldingClosure p q k) : p = 2 ∧ q = 4 ∧ k = 2 := by
  exact (joint_unique_closure 3 p q k (by decide) hp hq hk h).2

theorem closure_iff (p q : ℕ) (k : ℚ)
    (hp : ValidFoldOrder p) (hq : ValidFoldOrder q) (hk : 0 < k) :
    FoldingClosure p q k ↔ p = 2 ∧ q = 4 ∧ k = 2 := by
  constructor
  · exact unique_folding_closure p q k hp hq hk
  · rintro ⟨rfl, rfl, rfl⟩
    exact joint_closure_exists

theorem integral_partition :
    D 3 / 2 = 888 ∧ D 2 / 4 = 136 ∧ (888 : ℚ)+136 = 2^10 := by
  norm_num [D]

/-! ## 7. Actual integer geometry, not merely admissible divisors -/

abbrev Vec4Z := Vec4 ℤ

def normMax (v : Vec4Z) : ℤ :=
  max (max |v.x| |v.y|) (max |v.z| |v.w|)

theorem J_preserves_norm (v : Vec4Z) : normMax (J v) = normMax v := by
  cases v
  simp [normMax, J, max_comm]

theorem J2_preserves_norm (v : Vec4Z) : normMax (J2 v) = normMax v := by
  unfold J2
  rw [J_preserves_norm, J_preserves_norm]

/-- Nonzero points cannot have period dividing two under J. -/
theorem J2_ne_self (v : Vec4Z) (hv : v ≠ ⟨0, 0, 0, 0⟩) : J2 v ≠ v := by
  rcases v with ⟨a, b, c, d⟩
  intro h
  rw [J_two] at h
  simp only [Vec4.mk.injEq] at h
  rcases h with ⟨ha, hb, hc, hd⟩
  apply hv
  have ha0 : a = 0 := by omega
  have hb0 : b = 0 := by omega
  have hc0 : c = 0 := by omega
  have hd0 : d = 0 := by omega
  simp [ha0, hb0, hc0, hd0]

theorem J_exact_period (v : Vec4Z) (hv : v ≠ ⟨0, 0, 0, 0⟩) :
    Function.minimalPeriod J v = 4 := by
  rcases fold_order_cases _ (J_period_dvd v) with h | h | h
  · have hp := Function.isPeriodicPt_minimalPeriod J v
    rw [h] at hp
    change J v = v at hp
    exact False.elim (J2_ne_self v hv (by simp [J2, hp]))
  · have hp := Function.isPeriodicPt_minimalPeriod J v
    rw [h] at hp
    change J2 v = v at hp
    exact False.elim (J2_ne_self v hv hp)
  · exact h

theorem J2_exact_period (v : Vec4Z) (hv : v ≠ ⟨0, 0, 0, 0⟩) :
    Function.minimalPeriod J2 v = 2 := by
  change Function.minimalPeriod ((J : Vec4Z → Vec4Z)^[2]) v = 2
  rw [Function.minimalPeriod_iterate_eq_div_gcd (by decide : (2 : ℕ) ≠ 0),
    J_exact_period v hv]; decide

theorem orbit_four_length (v : Vec4Z) (hv : v ≠ ⟨0, 0, 0, 0⟩) :
    (Function.periodicOrbit J v).length = 4 := by
  rw [Function.periodicOrbit_length, J_exact_period v hv]

theorem orbit_two_length (v : Vec4Z) (hv : v ≠ ⟨0, 0, 0, 0⟩) :
    (Function.periodicOrbit J2 v).length = 2 := by
  rw [Function.periodicOrbit_length, J2_exact_period v hv]

/-! ## 8. General finite fiber counting, independent of the closure hypothesis -/

open scoped BigOperators

theorem uniform_fiber_count {X Y : Type*} [DecidableEq Y]
    (s : Finset X) (f : X → Y) (m : ℕ)
    (h : ∀ y ∈ s.image f, (s.filter (fun x => f x = y)).card = m) :
    s.card = (s.image f).card * m := by
  calc
    s.card = ∑ y ∈ s.image f, (s.filter (fun x => f x = y)).card :=
      Finset.card_eq_sum_card_image f s
    _ = ∑ _y ∈ s.image f, m := by
      apply Finset.sum_congr rfl
      exact h
    _ = (s.image f).card * m := by simp

/-! An explicit lattice shell, using tuples only as an enumeration device. -/
private def tupleEmbedding : (ℤ × ℤ × ℤ × ℤ) ↪ Vec4Z where
  toFun v := ⟨v.1, v.2.1, v.2.2.1, v.2.2.2⟩
  inj' := by
    rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ he
    change (Vec4.mk a b c d : Vec4Z) = Vec4.mk e f g h at he
    simp only [Vec4.mk.injEq] at he
    rcases he with ⟨rfl,rfl,rfl,rfl⟩
    rfl

def interval (r : ℤ) : Finset ℤ := Finset.Icc (-r) r

def cube (r : ℤ) : Finset Vec4Z :=
  ((interval r).product ((interval r).product
    ((interval r).product (interval r)))).map tupleEmbedding

def shell (r : ℤ) : Finset Vec4Z := cube r \ cube (r-1)

theorem cube_card (r : ℤ) : (cube r).card = (2*r+1).toNat^4 := by
  simp only [cube, Finset.card_map, Finset.product_eq_sprod, Finset.card_product, interval, Int.card_Icc]
  have h : r+1- -r = 2*r+1 := by ring
  rw [h]
  ring

theorem cube_mono {a b : ℤ} (h : a ≤ b) : cube a ⊆ cube b := by
  intro v hv
  unfold cube at hv ⊢
  obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hv
  refine Finset.mem_map.mpr ⟨t, ?_, rfl⟩
  rcases t with ⟨x,y,z,w⟩
  simp only [Finset.product_eq_sprod, Finset.mem_product, interval, Finset.mem_Icc] at ht ⊢
  rcases ht with ⟨⟨hx1,hx2⟩,⟨hy1,hy2⟩,⟨hz1,hz2⟩,⟨hw1,hw2⟩⟩
  exact ⟨⟨by omega, by omega⟩,⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩,⟨by omega, by omega⟩⟩

theorem shell_card (r : ℤ) :
    (shell r).card = (2*r+1).toNat^4 - (2*(r-1)+1).toNat^4 := by
  unfold shell
  rw [Finset.card_sdiff_of_subset (cube_mono (by omega : r-1 ≤ r)), cube_card, cube_card]

theorem outer_shell_card : (shell 3).card = 1776 := by
  rw [shell_card]
  norm_num

theorem inner_shell_card : (shell 2).card = 544 := by
  rw [shell_card]
  norm_num

/-! The following definitions enumerate true orbits. The next section links these to the uniform-fiber theorem. -/

def orbit2 (v : Vec4Z) : Finset Vec4Z := {v, J2 v}
def orbit4 (v : Vec4Z) : Finset Vec4Z := {v, J v, J2 v, J (J2 v)}
def folded2 (r : ℤ) : Finset (Finset Vec4Z) := (shell r).image orbit2
def folded4 (r : ℤ) : Finset (Finset Vec4Z) := (shell r).image orbit4

/-! ## 9. Linking actual orbits to the uniform-fiber theorem -/

theorem mem_cube_iff (r : ℤ) (v : Vec4Z) : v ∈ cube r ↔ normMax v ≤ r := by
  rcases v with ⟨x,y,z,w⟩
  constructor
  · intro hv
    unfold cube at hv
    obtain ⟨⟨a,b,c,d⟩, ht, he⟩ := Finset.mem_map.mp hv
    change (Vec4.mk a b c d : Vec4Z) = Vec4.mk x y z w at he
    simp only [Vec4.mk.injEq] at he
    rcases he with ⟨rfl,rfl,rfl,rfl⟩
    simpa [normMax, max_le_iff, abs_le, interval, Finset.mem_product,
      Finset.mem_Icc, and_assoc] using ht
  · intro hv
    unfold cube
    refine Finset.mem_map.mpr ⟨(x,y,z,w), ?_, rfl⟩
    simpa [normMax, max_le_iff, abs_le, interval, Finset.mem_product,
      Finset.mem_Icc, and_assoc] using hv

theorem mem_shell_iff (r : ℤ) (v : Vec4Z) :
    v ∈ shell r ↔ normMax v = r := by
  rw [shell, Finset.mem_sdiff, mem_cube_iff, mem_cube_iff]
  omega

theorem shell_nonzero (r : ℤ) (hr : 0 < r) (v : Vec4Z) (hv : v ∈ shell r) :
    v ≠ ⟨0,0,0,0⟩ := by
  intro he
  subst v
  have hh := (mem_shell_iff r (⟨0,0,0,0⟩ : Vec4Z)).mp hv
  simp [normMax] at hh
  omega

theorem orbit2_invariant (v : Vec4Z) : orbit2 (J2 v) = orbit2 v := by
  ext u
  simp [orbit2, J2, or_comm]

theorem orbit4_invariant (v : Vec4Z) : orbit4 (J v) = orbit4 v := by
  ext u
  simp [orbit4, J2, or_comm, or_left_comm]

theorem orbit2_eq_iff_mem (u v : Vec4Z) : orbit2 u = orbit2 v ↔ u ∈ orbit2 v := by
  constructor
  · intro h
    rw [← h]
    simp [orbit2]
  · intro h
    simp only [orbit2, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · rfl
    · exact orbit2_invariant v

theorem orbit4_eq_iff_mem (u v : Vec4Z) : orbit4 u = orbit4 v ↔ u ∈ orbit4 v := by
  constructor
  · intro h
    rw [← h]
    simp [orbit4]
  · intro h
    simp only [orbit4, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl
    · rfl
    · exact orbit4_invariant v
    · unfold J2
      rw [orbit4_invariant, orbit4_invariant]
    · unfold J2
      rw [orbit4_invariant, orbit4_invariant, orbit4_invariant]

theorem orbit2_card (v : Vec4Z) (hv : v ≠ ⟨0,0,0,0⟩) : (orbit2 v).card = 2 := by
  exact Finset.card_pair (Ne.symm (J2_ne_self v hv))

theorem orbit4_card (v : Vec4Z) (hv : v ≠ ⟨0,0,0,0⟩) : (orbit4 v).card = 4 := by
  have hp := J_exact_period v hv
  have hdist (i j : ℕ) (hi : i < 4) (hj : j < 4) (hne : i ≠ j) :
      ((J : Vec4Z → Vec4Z)^[i]) v ≠ ((J : Vec4Z → Vec4Z)^[j]) v := by
    intro he
    apply hne
    have hi' : i < Function.minimalPeriod J v := by rw [hp]; exact hi
    have hj' : j < Function.minimalPeriod J v := by rw [hp]; exact hj
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi' hj').mp he
  have h01 : v ≠ J v := hdist 0 1 (by decide) (by decide) (by decide)
  have h02 : v ≠ J2 v := hdist 0 2 (by decide) (by decide) (by decide)
  have h03 : v ≠ J (J2 v) := hdist 0 3 (by decide) (by decide) (by decide)
  have h12 : J v ≠ J2 v := hdist 1 2 (by decide) (by decide) (by decide)
  have h13 : J v ≠ J (J2 v) := hdist 1 3 (by decide) (by decide) (by decide)
  have h23 : J2 v ≠ J (J2 v) := hdist 2 3 (by decide) (by decide) (by decide)
  simp [orbit4, h01, h02, h03, h12, h13, h23]

theorem orbit2_subset_shell (r : ℤ) (v : Vec4Z) (hv : v ∈ shell r) :
    orbit2 v ⊆ shell r := by
  intro u hu
  simp only [orbit2, Finset.mem_insert, Finset.mem_singleton] at hu
  have h := (mem_shell_iff r v).mp hv
  rcases hu with rfl | rfl
  · exact hv
  · exact (mem_shell_iff _ _).mpr (by rw [J2_preserves_norm]; exact h)

theorem orbit4_subset_shell (r : ℤ) (v : Vec4Z) (hv : v ∈ shell r) :
    orbit4 v ⊆ shell r := by
  intro u hu
  simp only [orbit4, Finset.mem_insert, Finset.mem_singleton] at hu
  have h := (mem_shell_iff r v).mp hv
  rcases hu with rfl | rfl | rfl | rfl
  · exact hv
  · exact (mem_shell_iff _ _).mpr (by rw [J_preserves_norm]; exact h)
  · exact (mem_shell_iff _ _).mpr (by rw [J2_preserves_norm]; exact h)
  · exact (mem_shell_iff _ _).mpr (by rw [J_preserves_norm, J2_preserves_norm]; exact h)

/-- Finite orbit partition from an invariant orbit-label map. -/
theorem orbit_partition_count {X : Type*} [DecidableEq X]
    (s : Finset X) (O : X → Finset X) (m : ℕ)
    (hRel : ∀ u v, O u = O v ↔ u ∈ O v)
    (hInv : ∀ v ∈ s, O v ⊆ s)
    (hCard : ∀ v ∈ s, (O v).card = m) :
    s.card = (s.image O).card * m := by
  apply uniform_fiber_count
  intro y hy
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
  have hf : (s.filter (fun u => O u = O v)) = O v := by
    ext u
    rw [Finset.mem_filter, hRel u v]
    exact ⟨And.right, fun hu => ⟨hInv v hv hu, hu⟩⟩
  rw [hf]
  exact hCard v hv

theorem folded2_count (r : ℤ) (hr : 0 < r) :
    (shell r).card = (folded2 r).card * 2 := by
  exact orbit_partition_count (shell r) orbit2 2 orbit2_eq_iff_mem
    (orbit2_subset_shell r) (fun v hv => orbit2_card v (shell_nonzero r hr v hv))

theorem folded4_count (r : ℤ) (hr : 0 < r) :
    (shell r).card = (folded4 r).card * 4 := by
  exact orbit_partition_count (shell r) orbit4 4 orbit4_eq_iff_mem
    (orbit4_subset_shell r) (fun v hv => orbit4_card v (shell_nonzero r hr v hv))

theorem outer_orbit_card : (folded2 3).card = 888 := by
  have h := folded2_count 3 (by decide)
  rw [outer_shell_card] at h
  omega

theorem inner_orbit_card : (folded4 2).card = 136 := by
  have h := folded4_count 2 (by decide)
  rw [inner_shell_card] at h
  omega

theorem geometric_closure : (folded2 3).card + (folded4 2).card = 2^10 := by
  rw [outer_orbit_card, inner_orbit_card]
  norm_num

/-- The scale is recovered from orbit equality and the explicit balance model.
    This does not claim that all arbitrary symmetry systems obey the balance. -/
theorem geometric_partition_iff (A p q : ℕ) (k : ℚ)
    (hA : 2 ≤ A) (hp : ValidFoldOrder p) (hq : ValidFoldOrder q) (hk : 0 < k) :
    JointClosure A p q k ↔
      (A = 3 ∧ p = 2 ∧ q = 4 ∧ k = 2) ∧
      (folded2 3).card + (folded4 2).card = 2^10 := by
  constructor
  · intro h
    exact ⟨(joint_closure_iff A p q k hA hp hq hk).mp h, geometric_closure⟩
  · intro h
    exact (joint_closure_iff A p q k hA hp hq hk).mpr h.1

/-! ## 10. Removing the lower bound on A and auditing the assumptions -/

private theorem joint_A_pos_bound (A p q : ℕ) (k : ℚ)
    (hp : ValidFoldOrder p) (hq : ValidFoldOrder q) (hk : 0 < k)
    (h : JointClosure A p q k) : 2 ≤ A := by
  have hc := joint_reduction A p q k hk h
  have hk2 : 0 < k^2 := by positivity
  by_contra hn
  have hcases : A = 0 ∨ A = 1 := by omega
  rcases hcases with rfl | rfl
  · rcases fold_order_cases p hp with rfl | rfl | rfl <;>
      rcases fold_order_cases q hq with rfl | rfl | rfl <;>
      norm_num [C1, C0] at hc <;> linarith only [hc, hk2]
  · rcases fold_order_cases p hp with rfl | rfl | rfl
    · have hs : k^2 = (1/15 : ℚ) := by
        norm_num [C1, C0] at hc
        linarith only [hc]
      exact nonsquare_elim _ k hs (by norm_num)
    · have hs : k^2 = (1/31 : ℚ) := by
        norm_num [C1, C0] at hc
        linarith only [hc]
      exact nonsquare_elim _ k hs (by norm_num)
    · have hs : k^2 = (1/63 : ℚ) := by
        norm_num [C1, C0] at hc
        linarith only [hc]
      exact nonsquare_elim _ k hs (by norm_num)

/-- A is now any natural number: A >= 2 is no longer an assumption. -/
theorem joint_closure_all_naturals (A p q : ℕ) (k : ℚ)
    (hp : ValidFoldOrder p) (hq : ValidFoldOrder q) (hk : 0 < k) :
    JointClosure A p q k ↔ A = 3 ∧ p = 2 ∧ q = 4 ∧ k = 2 := by
  constructor
  · intro h
    exact joint_unique_closure A p q k (joint_A_pos_bound A p q k hp hq hk h) hp hq hk h
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    exact joint_closure_exists

/-- Removing the fold-order constraints produces an actual competing solution. -/
theorem unrestricted_order_counterexample : JointClosure 3 2 10 1 := by
  norm_num [JointClosure, BoundaryScale, D]

theorem unrestricted_order_not_admissible : ¬ ValidFoldOrder 10 := by
  norm_num [ValidFoldOrder]

/-- Positivity of scale is essential for the stated uniqueness. -/
theorem zero_scale (A p q : ℕ) : JointClosure A p q 0 := by
  simp [JointClosure, BoundaryScale]

theorem negative_scale_example : JointClosure 3 2 4 (-2) := by
  norm_num [JointClosure, BoundaryScale, D]

/-- J alone does not imply the balance equality. -/
theorem symmetry_alone_not_balance : ¬ JointClosure 3 4 4 2 := by
  norm_num [JointClosure, BoundaryScale, D]

/-! ## 11. Independent cardinal model for the right-hand side -/

abbrev BoundaryCells (n : ℕ) := Fin 2 × Fin n × Fin n × Fin n
abbrev BoundaryLift (n : ℕ) := Fin 2 × Fin 4 × Fin n × Fin n × Fin n

theorem boundary_cells_card (n : ℕ) : Fintype.card (BoundaryCells n) = 2*n^3 := by
  simp only [BoundaryCells, Fintype.card_prod, Fintype.card_fin]
  ring

theorem boundary_lift_card (n : ℕ) : Fintype.card (BoundaryLift n) = 8*n^3 := by
  simp only [BoundaryLift, Fintype.card_prod, Fintype.card_fin]
  ring

theorem boundary_label_factorization (n : ℕ) :
    Fintype.card (BoundaryLift n) = 4 * Fintype.card (BoundaryCells n) := by
  rw [boundary_lift_card, boundary_cells_card]
  ring

theorem boundary_cells_at_scale (n : ℕ) :
    (Fintype.card (BoundaryCells n) : ℚ) = BoundaryScale ((n : ℚ)/4) := by
  rw [boundary_cells_card]
  push_cast
  unfold BoundaryScale
  ring

theorem geometric_boundary_balance_at_solution :
    (folded2 3).card + (folded4 2).card = Fintype.card (BoundaryCells 8) := by
  rw [geometric_closure, boundary_cells_card]
  norm_num

end RovGrid

-- Actual Lean axiom inspection (not a printed assertion of success).
#print axioms RovGrid.joint_closure_iff
#print axioms RovGrid.rovgrid_v10_unique_closure
#print axioms RovGrid.closure_iff
#print axioms RovGrid.J_exact_period
#print axioms RovGrid.J2_exact_period
#print axioms RovGrid.uniform_fiber_count
#print axioms RovGrid.shell_card
#print axioms RovGrid.folded2_count
#print axioms RovGrid.folded4_count
#print axioms RovGrid.geometric_closure
#print axioms RovGrid.geometric_partition_iff
#print axioms RovGrid.joint_closure_all_naturals
#print axioms RovGrid.geometric_boundary_balance_at_solution
end
