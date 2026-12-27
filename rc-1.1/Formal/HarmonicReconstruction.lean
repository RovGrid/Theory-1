import Mathlib

/- Source: rovgrid_inputs/ROVGRID_Harmonic_Reconstruction.lean -/
section
/- ROVGRID — Harmonic Reconstruction, cycle 07.
   Standalone candidate for kernel checking with Mathlib.
   No axioms, sorry, or admitted lemmas are declared in this file.
   Does not assert the unresolved optimal distinct-channel bound. -/

namespace ROVGRID.HarmonicReconstruction

-- Unit preservation under complex squaring.
theorem unit_preservation (x y : ℝ) (h : x^2 + y^2 = 1) :
    (x^2 - y^2)^2 + (2*x*y)^2 = 1 := by
  calc
    (x^2 - y^2)^2 + (2*x*y)^2 = (x^2+y^2)^2 := by ring
    _ = 1 := by rw [h]; norm_num

section Harmonics
variable {G : Type*} [CommGroup G]

def H (u v : G) (k : ℕ) : G := u * v^k

theorem adjacent_recovers_v (u v : G) (k : ℕ) :
    H u v (k+1) / H u v k = v := by
  simp only [H, pow_succ]
  simp [div_eq_mul_inv, mul_assoc, mul_comm]

theorem adjacent_recovers_u (u v : G) (k : ℕ) :
    H u v k / (H u v (k+1) / H u v k)^k = u := by
  rw [adjacent_recovers_v]
  unfold H
  simp

-- The change of coordinates U=XY, V=XY² is invertible.
theorem recover_X (x y : G) : (x*y)^2 / (x*y^2) = x := by
  apply div_eq_iff_eq_mul.mpr
  rw [mul_pow]
  simp [pow_two, mul_assoc]

theorem recover_Y (x y : G) : (x*y^2) / (x*y) = y := by
  apply div_eq_iff_eq_mul.mpr
  simp [pow_two, mul_left_comm]

-- Two integer powers recover their common source given Bezout witnesses.
theorem bezout_recovery (v : G) (a b c d : ℤ)
    (h : a*c + b*d = 1) : (v^a)^c * (v^b)^d = v := by
  rw [← zpow_mul, ← zpow_mul, ← zpow_add, h, zpow_one]

-- The two harmonic closure equations imply exact reconstruction.
theorem harmonic_closure (u v : G) (h : u^3 = v^2) :
    (v/u)^2 = u ∧ (v/u)^3 = v := by
  constructor
  · calc
      (v/u)^2 = v^2 / u^2 := by rw [div_pow]
      _ = u := by rw [← h, pow_succ]; simp [mul_div_cancel_left]
  · calc
      (v/u)^3 = v * (v^2 / u^3) := by rw [div_pow]; rw [pow_succ v 2, mul_comm (v^2) v, mul_div_assoc]
      _ = v := by rw [h]; simp
end Harmonics

-- Among 2E+2 positions, deleting at most E leaves an intact adjacent pair.
-- Positions are numbered 1 through 2E+2; deleted may include extra positions.
theorem adjacent_survivors (E : ℕ) (deleted : Finset ℕ)
    (hc : deleted.card ≤ E) :
    ∃ i : ℕ, i < E+1 ∧ 2*i+1 ∉ deleted ∧ 2*i+2 ∉ deleted := by
  classical
  by_contra hn
  let f : ℕ → ℕ := fun i => if 2*i+1 ∈ deleted then 2*i+1 else 2*i+2
  have hinj : Function.Injective f := by
    intro a b hab
    by_cases ha : 2*a+1 ∈ deleted <;>
      by_cases hb : 2*b+1 ∈ deleted <;>
      simp [f, ha, hb] at hab <;> omega
  have hs : (Finset.range (E+1)).image f ⊆ deleted := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi' : i < E+1 := Finset.mem_range.mp hi
    by_cases hm : 2*i+1 ∈ deleted
    · simp [f, hm]
    · have hm' : 2*i+2 ∈ deleted := by
        by_contra hno
        exact hn ⟨i, hi', hm, hno⟩
      simpa [f, hm] using hm'
  have hle := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hle
  omega

-- Complete erasure-recovery existence theorem for the two base channels.
theorem recover_after_erasures {G : Type*} [CommGroup G]
    (u v : G) (E : ℕ) (deleted : Finset ℕ) (hc : deleted.card ≤ E) :
    ∃ k : ℕ, 1 ≤ k ∧ k+1 ≤ 2*E+2 ∧ k ∉ deleted ∧ k+1 ∉ deleted ∧
      H u v (k+1) / H u v k = v ∧
      H u v k / (H u v (k+1) / H u v k)^k = u := by
  obtain ⟨i, hi, h1, h2⟩ := adjacent_survivors E deleted hc
  refine ⟨2*i+1, by omega, by omega, h1, ?_, ?_, ?_⟩
  · convert h2 using 1
  · exact adjacent_recovers_v u v (2*i+1)
  · exact adjacent_recovers_u u v (2*i+1)

-- Exact angular-error bound for an adjacent pair, on real lifts of angles.
theorem adjacent_noise (k : ℕ) (e1 e2 eps : ℝ)
    (_heps : 0 ≤ eps) (h1 : |e1| ≤ eps) (h2 : |e2| ≤ eps) :
    |e2-e1| ≤ 2*eps ∧
    |e1-(k:ℝ)*(e2-e1)| ≤ (2*(k:ℝ)+1)*eps := by
  have a : |e2-e1| ≤ 2*eps := by
    have h := abs_sub_le e2 0 e1
    simp at h
    linarith
  refine ⟨a, ?_⟩
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
  calc
    |e1-(k:ℝ)*(e2-e1)| ≤ |e1| + |(k:ℝ)*(e2-e1)| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        (abs_sub_le e1 0 ((k:ℝ)*(e2-e1)))
    _ = |e1| + (k:ℝ)*|e2-e1| := by rw [abs_mul, abs_of_nonneg hk]
    _ ≤ eps + (k:ℝ)*(2*eps) := add_le_add h1 (mul_le_mul_of_nonneg_left a hk)
    _ = (2*(k:ℝ)+1)*eps := by ring

end ROVGRID.HarmonicReconstruction
end
