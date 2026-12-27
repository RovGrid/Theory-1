import Mathlib

/- Source: rovgrid_inputs/ROVGRID_v1_3_Containment.lean -/
section
/-!
# ROVGRID v1.3 — containment and combinatorial closure
Candidate source for integration. Not compiled in the current environment.
No axioms, sorry, admit, or name-dependent premises are introduced here.
The integral quantities below are antiderivative evaluations over ℚ.
A separate ℝ intervalIntegral bridge must be checked in the actual repository.
-/

namespace ROVGRID.ContainmentV13

def dot : ℚ := 1

def H (a : ℚ) : ℚ := (a + dot)^3 - a^3
def I (a : ℚ) : ℚ := a^3 - (a - dot)^3
def B (a : ℚ) : ℚ := H a - I a
def delta (a : ℚ) : ℚ := a * (a - 3)
def S (a : ℚ) : ℚ := ((2*a+1)^4 - (2*a-1)^4) / 2

def L (a : ℚ) : ℚ := a^2 * (a-1)
def D (a : ℚ) : ℚ := a^2 * (a-1)^2 / 2
def choose2 (n : ℚ) : ℚ := n*(n-1)/2
def K (a : ℚ) : ℚ := a^2
def N (a : ℚ) : ℚ := a*(a+1)-1

-- Layer 1: algebraic containment and integral evaluation.
theorem H_expand (a : ℚ) : H a = 3*a^2+3*a+1 := by
  unfold H dot
  ring

theorem I_expand (a : ℚ) : I a = 3*a^2-3*a+1 := by
  unfold I dot
  ring

theorem B_expand (a : ℚ) : B a = 6*a := by
  unfold B H I dot
  ring

theorem interior_discrepancy (a : ℚ) : I a - B a - dot = 3*delta a := by
  unfold B H I dot delta
  ring

theorem integral_discrepancy (a : ℚ) : S a - 8*a*H a = 8*a*delta a := by
  unfold S H dot delta
  ring

theorem delta_zero_iff (a : ℚ) (ha : 0 < a) : delta a = 0 ↔ a = 3 := by
  constructor
  · intro h
    unfold delta at h
    rcases mul_eq_zero.mp h with h0 | h3
    · linarith
    · linarith
  · intro h
    subst a
    norm_num [delta]

theorem integral_balance_iff (a : ℚ) (ha : 0 < a) :
    S a = 8*a*H a ↔ a = 3 := by
  constructor
  · intro h
    have he := integral_discrepancy a
    have hm : (8*a)*delta a = 0 := by linarith
    rcases mul_eq_zero.mp hm with h0 | hd
    · linarith
    · exact (delta_zero_iff a ha).mp hd
  · intro h
    subst a
    norm_num [S,H,dot]

theorem interior_balance_iff (a : ℚ) (ha : 0 < a) :
    I a - B a = dot ↔ a = 3 := by
  constructor
  · intro h
    have he := interior_discrepancy a
    have hd : delta a = 0 := by linarith
    exact (delta_zero_iff a ha).mp hd
  · intro h
    subst a
    norm_num [I,B,H,dot]

-- Form-independent cardinality identity; no geometric shape is assumed.
theorem container_preservation (i b : ℚ) (h : 0 < i+b) :
    i^2-b^2 = i+b ↔ i-b = 1 := by
  constructor
  · intro he
    have hp : (i+b)*(i-b-1) = 0 := by nlinarith only [he]
    rcases mul_eq_zero.mp hp with h0 | h1
    · linarith
    · linarith
  · intro he
    calc
      i^2-b^2 = (i+b)*(i-b) := by ring
      _ = i+b := by rw [he, mul_one]

-- Layer 2: graph counts. L and D count distinct unordered pairs.
theorem grid_partition (a : ℚ) : L a + D a = choose2 (K a) := by
  unfold L D choose2 K
  ring

theorem grid_discrepancy (a : ℚ) :
    D a - L a = (a*(a-1)/2)*delta a := by
  unfold D L delta
  ring

theorem grid_balance_iff (a : ℚ) (ha : 1 < a) : D a = L a ↔ a = 3 := by
  constructor
  · intro he
    have hg := grid_discrepancy a
    have hm : (a*(a-1)/2)*delta a = 0 := by linarith
    have h0a : 0 < a := by linarith
    have h1a : 0 < a-1 := by linarith
    have hf : 0 < a*(a-1)/2 := div_pos (mul_pos h0a h1a) (by norm_num)
    rcases mul_eq_zero.mp hm with h0 | hd
    · linarith
    · exact (delta_zero_iff a (by linarith)).mp hd
  · intro h
    subst a
    norm_num [D,L]

-- These two identities are distinct, and neither asserts the necessity of N.
theorem pair_discrepancy (a : ℚ) :
    choose2 (N a) - choose2 (K a) - I a = (2*a-1)*delta a/2 := by
  unfold choose2 N K I dot delta
  ring

theorem direction_completion_discrepancy (a : ℚ) :
    choose2 (K a+2) - choose2 (K a) - I a = -delta a := by
  unfold choose2 K I dot delta
  ring

-- Conditional uniqueness, NOT an assertion that every container has this law.
theorem completion_unique (a n : ℚ) (ha : 0 < a) (hn : 0 ≤ n)
    (hs : delta a = 0) (hc : choose2 n - choose2 (K a) = I a) : n = 11 := by
  have ha3 := (delta_zero_iff a ha).mp hs
  subst a
  norm_num [choose2,K,I,dot] at hc
  have hm : (n-11)*(n+10) = 0 := by nlinarith only [hc]
  rcases mul_eq_zero.mp hm with h0 | h1
  · linarith
  · linarith

-- Layer 3: specialization after selecting A by a stated preservation condition.
theorem specialization (a : ℚ) (ha : 0 < a) (hs : delta a = 0) :
    a = 3 ∧ H a = 37 ∧ I a = 19 ∧ B a = 18 ∧ S a = 888 ∧
    K a = 9 ∧ N a = 11 ∧ L a = 18 ∧ D a = 18 ∧
    choose2 (N a) = 55 := by
  have ha3 := (delta_zero_iff a ha).mp hs
  subst a
  norm_num [H,I,B,S,K,N,L,D,choose2,dot]

theorem full_interval_split (a : ℚ) :
    (H a+B a)^2-(B a)^2 =
    ((H a+B a)^2-(I a)^2) + ((I a)^2-(B a)^2) := by ring

theorem final_values (a : ℚ) (ha : 0 < a) (hs : delta a = 0) :
    I a^2-B a^2 = H a ∧
    (H a+B a)^2-I a^2 = 2664 ∧
    (H a+B a)^2-B a^2 = 2701 ∧
    H a*(2*H a-1) = 2701 ∧
    3*S a = 2664 := by
  have ha3 := (delta_zero_iff a ha).mp hs
  subst a
  norm_num [H,I,B,S,dot]

-- The general product-grid uniqueness argument uses integer axis excesses.
-- x = axis length - 1, so each nontrivial axis has x ≥ 1.
theorem one_axis_not_balanced (x : ℤ) (hx : 1 ≤ x) :
    (1+x)-1 ≠ 2*x := by omega

theorem two_axis_balance (x y : ℤ) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h : (1+x)*(1+y)-1 = 2*(x+y)) : x = 2 ∧ y = 2 := by
  have hxy : x*y = x+y := by nlinarith only [h]
  have hx2 : 2 ≤ x := by
    by_contra hn
    have hx1 : x = 1 := by omega
    rw [hx1] at hxy
    omega
  have hy2 : 2 ≤ y := by
    by_contra hn
    have hy1 : y = 1 := by omega
    rw [hy1] at hxy
    omega
  have hp := mul_nonneg (show 0 ≤ x-2 by omega) (show 0 ≤ y-2 by omega)
  have hs : x+y ≤ 4 := by nlinarith only [hp,hxy]
  omega

def axisProd : List ℤ → ℤ
  | [] => 1
  | x::xs => (1+x)*axisProd xs

def axisSum : List ℤ → ℤ
  | [] => 0
  | x::xs => x+axisSum xs

def imbalance (xs : List ℤ) : ℤ := axisProd xs - 1 - 2*axisSum xs

theorem triple_positive (x y z : ℤ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    3 ≤ axisProd [x,y,z] ∧ 0 < imbalance [x,y,z] := by
  have hxy : x ≤ x*y := by
    nlinarith only [mul_nonneg (show 0 ≤ x by omega) (show 0 ≤ y-1 by omega)]
  have hyz : y ≤ y*z := by
    nlinarith only [mul_nonneg (show 0 ≤ y by omega) (show 0 ≤ z-1 by omega)]
  have hzx : z ≤ z*x := by
    nlinarith only [mul_nonneg (show 0 ≤ z by omega) (show 0 ≤ x-1 by omega)]
  have hxyz : 1 ≤ x*y*z := by
    have hmul := mul_nonneg (show 0 ≤ x*y by linarith) (show 0 ≤ z-1 by omega)
    nlinarith only [hmul,hxy,hx]
  constructor
  · simp [axisProd]
    nlinarith only [hx,hy,hz,hxy,hyz,hzx,hxyz]
  · simp [imbalance,axisProd,axisSum]
    nlinarith only [hxy,hyz,hzx,hxyz]

theorem positive_extension (xs : List ℤ) (x : ℤ) (hx : 1 ≤ x)
    (hp : 3 ≤ axisProd xs) (hi : 0 < imbalance xs) :
    3 ≤ axisProd (x::xs) ∧ 0 < imbalance (x::xs) := by
  have hm := mul_nonneg (show 0 ≤ x by omega) (show 0 ≤ axisProd xs-2 by omega)
  have hp' := mul_nonneg (show 0 ≤ x by omega) (show 0 ≤ axisProd xs by omega)
  constructor
  · change 3 ≤ (1+x)*axisProd xs
    nlinarith only [hp,hp']
  · change 0 < (1+x)*axisProd xs - 1 - 2*(x+axisSum xs)
    change 0 < axisProd xs-1-2*axisSum xs at hi
    nlinarith only [hi,hm]

theorem three_or_more_axes (pre : List ℤ) (x y z : ℤ)
    (hpre : ∀ u ∈ pre, 1 ≤ u) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    3 ≤ axisProd (pre ++ [x,y,z]) ∧ 0 < imbalance (pre ++ [x,y,z]) := by
  induction pre with
  | nil => simpa using triple_positive x y z hx hy hz
  | cons u us ih =>
    have hu : 1 ≤ u := hpre u (by simp)
    have ht : ∀ v ∈ us, 1 ≤ v := by
      intro v hv
      exact hpre v (by simp [hv])
    have htail := ih ht
    simpa using positive_extension (us ++ [x,y,z]) u hu htail.1 htail.2

-- Layer 4: additive folding. General law independent of spelling/identity.
theorem weighted_pair_fold (w u v : ℤ) : w+u+v = w+(u+v) := by ring

end ROVGRID.ContainmentV13
end
