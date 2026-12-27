import Mathlib

/- Source: rg_extract/ROVGRID_1_1_Codex_Handoff/candidates/RovGrid12Integral.lean -/
section
/-!
# ROVGRID 1.2 — Integral-radius extension (private candidate)

This independent module does not fix the outer/inner ratio.  It studies
positive integer radii m > n and folding orders dividing four, under the
explicit balance equation.  The equality is still a model hypothesis.

The principal new result is an unbounded gap theorem: if m = n+d is a
solution, then n < 8*d.  Consequently each positive gap has an exhaustive
finite search space.  Adjacent shells admit exactly one solution.

No compiler was available during drafting.  This file is a candidate for
Lean kernel verification, not a certificate of successful compilation.
-/

namespace RovGrid.Integral

/-- Algebraic polynomial counting a positive integral four-dimensional shell. -/
def shellPoly (r : ℚ) : ℚ := 64*r^3 + 16*r

theorem shellPoly_identity (r : ℚ) :
    shellPoly r = (2*r+1)^4 - (2*r-1)^4 := by
  unfold shellPoly
  ring

/-- The allowed fold orders are the divisors of the cyclic group order. -/
def Fold (p : ℕ) : Prop := p ∣ 4

theorem fold_cases (p : ℕ) (hp : Fold p) : p = 1 ∨ p = 2 ∨ p = 4 := by
  unfold Fold at hp
  have hle : p ≤ 4 := Nat.le_of_dvd (by decide) hp
  interval_cases p <;> norm_num at *

theorem fold_pos (p : ℕ) (hp : Fold p) : 0 < p := by
  rcases fold_cases p hp with rfl | rfl | rfl <;> decide

/-- No prescribed ratio m/n, nor a prescribed radius. -/
def Balance (m n p q : ℕ) : Prop :=
  shellPoly (m : ℚ)/(p : ℚ) + shellPoly (n : ℚ)/(q : ℚ) =
    128*(n : ℚ)^3

/-- Cleared integer equation, suitable for exact finite search. -/
abbrev IntegerBalance (m n p q : ℕ) : Prop :=
  q*(4*m^3+m) + p*(4*n^3+n) = 8*p*q*n^3

theorem balance_iff_integer (m n p q : ℕ)
    (hp : Fold p) (hq : Fold q) :
    Balance m n p q ↔ IntegerBalance m n p q := by
  have hp0 : (p : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (fold_pos p hp))
  have hq0 : (q : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (fold_pos q hq))
  constructor
  · intro h
    unfold Balance shellPoly at h
    field_simp [hp0, hq0] at h
    have hh : (q : ℚ)*(4*(m : ℚ)^3+(m : ℚ)) +
        (p : ℚ)*(4*(n : ℚ)^3+(n : ℚ)) =
        8*(p : ℚ)*(q : ℚ)*(n : ℚ)^3 := by
      nlinarith only [h]
    exact_mod_cast hh
  · intro h
    have hh : (q : ℚ)*(4*(m : ℚ)^3+(m : ℚ)) +
        (p : ℚ)*(4*(n : ℚ)^3+(n : ℚ)) =
        8*(p : ℚ)*(q : ℚ)*(n : ℚ)^3 := by
      exact_mod_cast h
    unfold Balance shellPoly
    field_simp [hp0, hq0]
    nlinarith only [hh]

/-! ## 1. Monotonicity and positive shell counts -/

theorem cube_mono_nonneg (x y : ℚ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    x^3 ≤ y^3 := by
  have hy : 0 ≤ y := le_trans hx hxy
  have hs : 0 ≤ y^2 + y*x + x^2 := by positivity
  have ht := mul_nonneg (sub_nonneg.mpr hxy) hs
  nlinarith only [ht]

theorem shellPoly_nonneg (x : ℚ) (hx : 0 ≤ x) : 0 ≤ shellPoly x := by
  unfold shellPoly
  positivity

theorem shellPoly_mono (x y : ℚ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    shellPoly x ≤ shellPoly y := by
  have hc := cube_mono_nonneg x y hx hxy
  unfold shellPoly
  linarith only [hc, hxy]

theorem shellPoly_strict (x y : ℚ) (hx : 0 ≤ x) (hxy : x < y) :
    shellPoly x < shellPoly y := by
  have hc := cube_mono_nonneg x y hx hxy.le
  unfold shellPoly
  linarith only [hc, hxy]

/-! ## 2. Both orders cannot equal one -/

theorem not_both_unfolded (m n : ℕ) (hn : 0 < n) (hmn : n < m) :
    ¬ Balance m n 1 1 := by
  intro h
  have hnQ : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hmnQ : (n : ℚ) < (m : ℚ) := by exact_mod_cast hmn
  have hs := shellPoly_strict (n : ℚ) (m : ℚ) hnQ.le hmnQ
  norm_num [Balance] at h
  unfold shellPoly at hs h
  linarith only [h, hs, hnQ]

/-! ## 3. Universal upper ratio: m < 2*n -/

theorem outer_lt_twice_inner (m n p q : ℕ)
    (hn : 0 < n) (hp : Fold p) (hq : Fold q)
    (h : Balance m n p q) : m < 2*n := by
  by_contra hnot
  have hm : 2*n ≤ m := by omega
  have hnQ : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hmQ : 2*(n : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hx : 0 ≤ 2*(n : ℚ) := by positivity
  have hs := shellPoly_mono (2*(n : ℚ)) (m : ℚ) hx hmQ
  have ht := shellPoly_nonneg (n : ℚ) hnQ.le
  have hh : shellPoly (2*(n : ℚ))/4 ≤ 128*(n : ℚ)^3 := by
    unfold Balance at h
    rcases fold_cases p hp with rfl | rfl | rfl <;>
      rcases fold_cases q hq with rfl | rfl | rfl <;>
      norm_num at h <;> linarith only [h, hs, ht,
        shellPoly_nonneg (2*(n : ℚ)) hx]
  unfold shellPoly at hh
  nlinarith only [hh, hnQ]

/-! ## 4. A uniform upper bound on every nontrivial folding sum -/

theorem nontrivial_sum_bound (m n p q : ℕ)
    (hmn : n < m) (hp : Fold p) (hq : Fold q)
    (hnot : ¬ (p = 1 ∧ q = 1)) :
    shellPoly (m : ℚ)/(p : ℚ) + shellPoly (n : ℚ)/(q : ℚ) ≤
      shellPoly (m : ℚ) + shellPoly (n : ℚ)/2 := by
  have hnQ : (0 : ℚ) ≤ (n : ℚ) := by positivity
  have hmnQ : (n : ℚ) ≤ (m : ℚ) := by exact_mod_cast hmn.le
  have hnS := shellPoly_nonneg (n : ℚ) hnQ
  have hmS := shellPoly_nonneg (m : ℚ) (le_trans hnQ hmnQ)
  have hmono := shellPoly_mono (n : ℚ) (m : ℚ) hnQ hmnQ
  rcases fold_cases p hp with rfl | rfl | rfl <;>
    rcases fold_cases q hq with rfl | rfl | rfl <;>
    norm_num at hnot
  all_goals norm_num
  all_goals linarith only [hnS, hmS, hmono]

/-- If the gap is at most n/8, the largest possible nontrivial fold sum
    is already strictly below the required balance. -/
theorem small_gap_strict_bound (n d : ℕ)
    (hd : 0 < d) (hnd : 8*d ≤ n) :
    shellPoly ((n+d : ℕ) : ℚ) + shellPoly (n : ℚ)/2 < 128*(n : ℚ)^3 := by
  have hn8 : 8 ≤ n := by omega
  have hn8Q : (8 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn8
  have hnQ : (0 : ℚ) ≤ (n : ℚ) := by positivity
  have hndQ : 8*(d : ℚ) ≤ (n : ℚ) := by exact_mod_cast hnd
  have hmQ : ((n+d : ℕ) : ℚ) ≤ (9/8 : ℚ)*(n : ℚ) := by
    push_cast
    linarith only [hndQ]
  have hmono := shellPoly_mono ((n+d : ℕ) : ℚ)
      ((9/8 : ℚ)*(n : ℚ)) (by positivity) hmQ
  have hn2 : 64 ≤ (n : ℚ)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ (n : ℚ)-8 by linarith)
      (show 0 ≤ (n : ℚ)+8 by linarith)]
  have hn3 : 64*(n : ℚ) ≤ (n : ℚ)^3 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hn2) hnQ]
  have hstrict : shellPoly ((9/8 : ℚ)*(n : ℚ)) + shellPoly (n : ℚ)/2 <
      128*(n : ℚ)^3 := by
    unfold shellPoly
    nlinarith only [hn3, hn8Q]
  linarith only [hmono, hstrict]

/-- Main unbounded theorem: fixed gap implies finite search. -/
theorem inner_lt_eight_gap (n d p q : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hp : Fold p) (hq : Fold q)
    (h : Balance (n+d) n p q) : n < 8*d := by
  by_contra hnot
  have hnd : 8*d ≤ n := by omega
  have hmn : n < n+d := by omega
  have hpair : ¬ (p = 1 ∧ q = 1) := by
    rintro ⟨rfl, rfl⟩
    exact not_both_unfolded (n+d) n hn hmn h
  have hb := nontrivial_sum_bound (n+d) n p q hmn hp hq hpair
  have hs := small_gap_strict_bound n d hd hnd
  unfold Balance at h
  linarith only [h, hb, hs]

/-- Combined geometric restriction on any solution. -/
theorem gap_window (n d p q : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hp : Fold p) (hq : Fold q)
    (h : Balance (n+d) n p q) : d < n ∧ n < 8*d := by
  have hm := outer_lt_twice_inner (n+d) n p q hn hp hq h
  exact ⟨by omega, inner_lt_eight_gap n d p q hn hd hp hq h⟩

/-! ## 5. Exact classification of adjacent positive shells -/

theorem adjacent_unique (n p q : ℕ)
    (hn : 0 < n) (hp : Fold p) (hq : Fold q)
    (h : Balance (n+1) n p q) : n = 2 ∧ p = 2 ∧ q = 4 := by
  have hw := gap_window n 1 p q hn (by decide) hp hq h
  have hlo : 2 ≤ n := by omega
  have hhi : n ≤ 7 := by omega
  have he := (balance_iff_integer (n+1) n p q hp hq).mp h
  interval_cases n <;>
    rcases fold_cases p hp with rfl | rfl | rfl <;>
    rcases fold_cases q hq with rfl | rfl | rfl
  all_goals norm_num [IntegerBalance] at he
  norm_num

theorem adjacent_exists : Balance 3 2 2 4 := by
  norm_num [Balance, shellPoly]

theorem adjacent_iff (n p q : ℕ)
    (hn : 0 < n) (hp : Fold p) (hq : Fold q) :
    Balance (n+1) n p q ↔ n = 2 ∧ p = 2 ∧ q = 4 := by
  constructor
  · exact adjacent_unique n p q hn hp hq
  · rintro ⟨rfl, rfl, rfl⟩
    exact adjacent_exists

/-! ## 6. A certified exhaustive-search specification for every gap -/

def foldOrders : Finset ℕ := {1,2,4}

theorem mem_foldOrders (p : ℕ) : p ∈ foldOrders ↔ Fold p := by
  constructor
  · intro h
    simp [foldOrders] at h
    rcases h with rfl | rfl | rfl <;> norm_num [Fold]
  · intro h
    rcases fold_cases p h with rfl | rfl | rfl <;> decide

/-- Candidate (inner radius, outer fold order, inner fold order). -/
def candidates (d : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (((Finset.range (8*d)).product (foldOrders.product foldOrders)).filter
    (fun t => d < t.1 ∧ IntegerBalance (t.1+d) t.1 t.2.1 t.2.2))

theorem candidates_complete (d n p q : ℕ)
    (hd : 0 < d) (hn : 0 < n) (hp : Fold p) (hq : Fold q)
    (h : Balance (n+d) n p q) : (n,p,q) ∈ candidates d := by
  obtain ⟨hlo,hhi⟩ := gap_window n d p q hn hd hp hq h
  unfold candidates
  apply Finset.mem_filter.mpr
  constructor
  · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hhi,
      Finset.mem_product.mpr ⟨(mem_foldOrders p).mpr hp, (mem_foldOrders q).mpr hq⟩⟩
  · exact ⟨hlo, (balance_iff_integer (n+d) n p q hp hq).mp h⟩

theorem candidates_sound (d n p q : ℕ)
    (h : (n,p,q) ∈ candidates d) :
    d < n ∧ Fold p ∧ Fold q ∧ Balance (n+d) n p q := by
  unfold candidates at h
  obtain ⟨hm, hf⟩ := Finset.mem_filter.mp h
  obtain ⟨_, hpq⟩ := Finset.mem_product.mp hm
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp hpq
  have hp' := (mem_foldOrders p).mp hp
  have hq' := (mem_foldOrders q).mp hq
  exact ⟨hf.1,hp',hq', (balance_iff_integer (n+d) n p q hp' hq').mpr hf.2⟩

/-- Search and theorem agree; no bound inferred from numerical testing. -/
theorem candidates_iff (d n p q : ℕ) (hd : 0 < d) :
    (n,p,q) ∈ candidates d ↔
      0 < n ∧ Fold p ∧ Fold q ∧ Balance (n+d) n p q := by
  constructor
  · intro h
    obtain ⟨hlo,hp,hq,hb⟩ := candidates_sound d n p q h
    exact ⟨by omega,hp,hq,hb⟩
  · rintro ⟨hn,hp,hq,hb⟩
    exact candidates_complete d n p q hd hn hp hq hb

/-! ## 7. Recovery of the original ratio and numerical partition -/

theorem adjacent_recovers_ratio (n p q : ℕ)
    (hn : 0 < n) (hp : Fold p) (hq : Fold q)
    (h : Balance (n+1) n p q) :
    ((n+1 : ℕ) : ℚ)/(n : ℚ) = 3/2 := by
  obtain ⟨rfl,_,_⟩ := adjacent_unique n p q hn hp hq h
  norm_num

theorem adjacent_partition :
    shellPoly 3/2 = 888 ∧ shellPoly 2/4 = 136 ∧
    shellPoly 3/2 + shellPoly 2/4 = 2^10 := by
  norm_num [shellPoly]

/-- A countermodel to unconditional equality: adjacency and valid orders
    do not imply balance. -/
theorem adjacency_alone_insufficient : ¬ Balance 4 3 2 4 := by
  norm_num [Balance, shellPoly]

end RovGrid.Integral

#print axioms RovGrid.Integral.outer_lt_twice_inner
#print axioms RovGrid.Integral.inner_lt_eight_gap
#print axioms RovGrid.Integral.adjacent_iff
#print axioms RovGrid.Integral.candidates_iff
end
