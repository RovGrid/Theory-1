import Mathlib

/- Source: rg_extract/ROVGRID_1_1_Codex_Handoff/candidates/RovGrid12Closure.lean -/
section
/-! ROVGRID 1.2 — Rational closure with externally supplied carrier size.
   The balance and its identification with the carrier are hypotheses.
   This file is a candidate for Lean compilation, not a compiler certificate. -/
namespace ROVGRID.RationalGlueClosure
open Polynomial

set_option maxHeartbeats 0

def D (r : ℚ) : ℚ := (2*r+1)^4 - (2*r-1)^4

def F (x : ℚ) : ℚ := x^3 + 4*x

theorem D_rescale (r : ℚ) : D r = F (4*r) := by
  unfold D F
  ring

theorem F_strict : StrictMono F := by
  intro x y hxy
  have hpos : 0 < y^2 + y*x + x^2 + 4 := by
    nlinarith [sq_nonneg (x+y), sq_nonneg x, sq_nonneg y]
  have hprod := mul_pos (sub_pos.mpr hxy) hpos
  unfold F
  nlinarith only [hprod]

/-- Use the existing integral-root theorem, not numerical root fitting. -/
theorem integral_of_F_integral (x : ℚ) (c : ℤ)
    (hx : F x = (c : ℚ)) : ∃ z : ℤ, x = (z : ℚ) := by
  let P : Polynomial ℤ := X^3 + (C 4)*X - C c
  have hm : P.Monic := by
    dsimp [P]
    monicity <;> norm_num
  have hr : aeval x P = 0 := by
    simp only [P,map_sub,map_add,map_mul,map_pow,aeval_X,aeval_C]
    change x^3+4*x-(c:ℚ)=0
    linarith only [hx, show F x = x^3+4*x by rfl]
  obtain ⟨z, hz, _⟩ := exists_integer_of_is_root_of_monic hm hr
  exact ⟨z, by simpa using hz⟩

def Fold (p : ℕ) : Prop := p ∣ 4

theorem fold_cases (p : ℕ) (hp : Fold p) : p=1 ∨ p=2 ∨ p=4 := by
  have h : p ∣ 4 := hp
  have hle : p ≤ 4 := Nat.le_of_dvd (by decide) h
  interval_cases p <;> norm_num at *

theorem fold_ne (p : ℕ) (hp : Fold p) : (p : ℚ) ≠ 0 := by
  rcases fold_cases p hp with rfl|rfl|rfl <;> norm_num

def GenClosure (a : ℚ) (p q : ℕ) (k : ℚ) : Prop :=
  D (a*k)/(p:ℚ) + D k/(q:ℚ) = 128*k^3

def FitsTotal (N : ℕ) (a : ℚ) (p q : ℕ) (k : ℚ) : Prop :=
  D (a*k)/(p:ℚ) + D k/(q:ℚ) = (N:ℚ)

theorem cube_eq_eight (k : ℚ) (h : k^3 = 8) : k=2 := by
  have hf : (k-2)*(k^2+2*k+4)=0 := by linear_combination h
  have hpos : 0 < k^2+2*k+4 := by nlinarith [sq_nonneg (k+1)]
  have hz := (mul_eq_zero.mp hf).resolve_right (ne_of_gt hpos)
  linarith

theorem k_from_total (a : ℚ) (p q : ℕ) (k : ℚ)
    (hG : GenClosure a p q k) (hT : FitsTotal 1024 a p q k) : k=2 := by
  unfold GenClosure at hG
  unfold FitsTotal at hT
  apply cube_eq_eight
  norm_num at hT
  linarith only [hG,hT]

theorem outer_equation (a : ℚ) (p q : ℕ) (hp : Fold p)
    (h : FitsTotal 1024 a p q 2) :
    F (8*a) = (p:ℚ)*(1024-544/(q:ℚ)) := by
  unfold FitsTotal at h
  have hD : D (2:ℚ) = 544 := by norm_num [D]
  have hA : D (a*2) = F (8*a) := by unfold D F; ring
  rw [hD,hA] at h
  have hdiv : F (8*a)/(p:ℚ) = 1024-544/(q:ℚ) := by
    linarith only [h]
  calc
    F (8*a) = (1024-544/(q:ℚ))*(p:ℚ) := (div_eq_iff (fold_ne p hp)).mp hdiv
    _ = (p:ℚ)*(1024-544/(q:ℚ)) := by ring

theorem outer_integer (a : ℚ) (p q : ℕ) (hp : Fold p) (hq : Fold q)
    (h : FitsTotal 1024 a p q 2) : ∃ z : ℤ, 8*a=(z:ℚ) := by
  apply integral_of_F_integral (8*a) ((p:ℤ)*(1024-544/(q:ℤ)))
  rw [outer_equation a p q hp h]
  rcases fold_cases p hp with rfl|rfl|rfl <;>
    rcases fold_cases q hq with rfl|rfl|rfl <;> norm_num

theorem outer_bounds (z : ℤ) (p q : ℕ) (hp : Fold p) (hq : Fold q)
    (h : F (z:ℚ) = (p:ℚ)*(1024-544/(q:ℚ))) : 0 ≤ z ∧ z < 16 := by
  have hlow : F 0 < F (z:ℚ) := by
    rw [h]
    rcases fold_cases p hp with rfl|rfl|rfl <;>
      rcases fold_cases q hq with rfl|rfl|rfl <;> norm_num [F]
  have hhigh : F (z:ℚ) < F 16 := by
    rw [h]
    rcases fold_cases p hp with rfl|rfl|rfl <;>
      rcases fold_cases q hq with rfl|rfl|rfl <;> norm_num [F]
  have hl : (0:ℚ) < (z:ℚ) := by
    by_contra! hn
    exact (not_lt_of_ge (F_strict.monotone hn)) hlow
  have hu : (z:ℚ) < 16 := by
    by_contra! hn
    exact (not_lt_of_ge (F_strict.monotone hn)) hhigh
  exact ⟨by exact_mod_cast hl.le, by exact_mod_cast hu⟩

/-- Exhaustive finite certificate, justified by integrality and strict bounds. -/
theorem finite_fold_unique (z : ℤ) (p q : ℕ)
    (hp : Fold p) (hq : Fold q) (hl : 0 ≤ z) (hu : z < 16)
    (h : F (z:ℚ) = (p:ℚ)*(1024-544/(q:ℚ))) :
    z=12 ∧ p=2 ∧ q=4 := by
  rcases fold_cases p hp with rfl|rfl|rfl <;>
    rcases fold_cases q hq with rfl|rfl|rfl
  all_goals interval_cases z
  all_goals norm_num [F] at h
  norm_num

theorem lattice_closure_unique (a : ℚ) (p q : ℕ) (k : ℚ)
    (hp : Fold p) (hq : Fold q)
    (hG : GenClosure a p q k) (hT : FitsTotal 1024 a p q k) :
    a=3/2 ∧ p=2 ∧ q=4 ∧ k=2 := by
  have hk := k_from_total a p q k hG hT
  subst k
  obtain ⟨z,hz⟩ := outer_integer a p q hp hq hT
  have he := outer_equation a p q hp hT
  rw [hz] at he
  obtain ⟨hl,hu⟩ := outer_bounds z p q hp hq he
  obtain ⟨rfl,rfl,rfl⟩ := finite_fold_unique z p q hp hq hl hu he
  exact ⟨by norm_num at hz; linarith only [hz],rfl,rfl,rfl⟩

theorem lattice_closure_iff (a : ℚ) (p q : ℕ) (k : ℚ)
    (hp : Fold p) (hq : Fold q) :
    (GenClosure a p q k ∧ FitsTotal 1024 a p q k) ↔
    a=3/2 ∧ p=2 ∧ q=4 ∧ k=2 := by
  constructor
  · rintro ⟨hG,hT⟩
    exact lattice_closure_unique a p q k hp hq hG hT
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num [GenClosure,FitsTotal,D]

#print axioms integral_of_F_integral
#print axioms lattice_closure_iff
end ROVGRID.RationalGlueClosure
end
