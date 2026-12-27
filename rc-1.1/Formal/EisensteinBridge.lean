import Mathlib

/- Source: rovgrid_inputs/ROVGRID_Eisenstein_Bridge.lean -/
section
namespace ROVGRID.EisensteinBridge

-- Rational polynomial extensions of the figurate-number sequences.
def T (n : ℚ) : ℚ := n * (n + 1) / 2
def tetra (n : ℚ) : ℚ := n * (n + 1) * (n + 2) / 6
def penta (n : ℚ) : ℚ := n * (n + 1) * (n + 2) * (n + 3) / 24
def Q (a b : ℚ) : ℚ := a^2 + a*b + b^2
def star (n : ℚ) : ℚ := 6*n*(n-1)+1
def F (n : ℚ) : ℚ := 12*n*(n+1)
def G (n : ℚ) : ℚ := 4*n*(n+3)

-- 1. Adjacent triangular numbers close into a square.
theorem triangular_closure (n : ℚ) : T n + T (n-1) = n^2 := by
  unfold T
  ring

theorem triangular_values : T 16 = 136 ∧ T 17 = 153 ∧ T 16 + T 17 = 17^2 := by
  norm_num [T]

theorem polynomial_triangular (n : ℚ) : 8*n^2+6*n+1 = T (4*n+1) := by
  unfold T
  ring

-- 2. Eisenstein norm (the sign convention uses a + b*exp(i*pi/3)).
theorem eisenstein_identity (a b : ℚ) : Q a b = 3*a*b+(b-a)^2 := by
  unfold Q
  ring

theorem eisenstein_unique (a b : ℚ) (ha : 0 < a)
    (hb : b = a+17) (hq : Q a b = 541) : a = 4 ∧ b = 21 := by
  subst b
  have hz : (a-4)*(a+21) = 0 := by
    unfold Q at hq
    nlinarith only [hq]
  rcases mul_eq_zero.mp hz with h | h
  · constructor <;> linarith
  · exfalso
    linarith

theorem eisenstein_iff (a b : ℚ) (ha : 0 < a) :
    (b = a+17 ∧ Q a b = 541) ↔ (a = 4 ∧ b = 21) := by
  constructor
  · rintro ⟨hb, hq⟩
    exact eisenstein_unique a b ha hb hq
  · rintro ⟨ha4, hb21⟩
    subst a
    subst b
    norm_num [Q]

-- 3. Star sequence and the numerical product.
theorem star_values : star 3 = 37 ∧ star 4 = 73 ∧ star 10 = 541 := by
  norm_num [star]

theorem star_bridge : star 3 * star 4 = 2701 ∧ star 3 * 24 = 888 := by
  norm_num [star]

-- 4. Discrete accumulation; zero initial value plus these differences
-- uniquely determines each sequence on nonnegative integer inputs.
theorem tetra_difference (n : ℚ) : tetra n - tetra (n-1) = T n := by
  unfold tetra T
  ring

theorem penta_difference (n : ℚ) : penta n - penta (n-1) = tetra n := by
  unfold penta tetra
  ring

theorem dimensional_initial : T 0 = 0 ∧ tetra 0 = 0 ∧ penta 0 = 0 := by
  norm_num [T, tetra, penta]

theorem factorial_denominator : Nat.factorial 4 = 24 := by
  norm_num [Nat.factorial]

-- Uniqueness of a sequence satisfying a fixed accumulation rule.
theorem accumulation_unique (u v f : ℕ → ℚ)
    (h0 : u 0 = v 0)
    (hu : ∀ n, u (n+1) = u n + f (n+1))
    (hv : ∀ n, v (n+1) = v n + f (n+1)) : ∀ n, u n = v n := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih => rw [hu n, hv n, ih]

-- 5. Ratio uniqueness, conditional on the explicitly supplied ratio.
theorem ratio_factor (n : ℚ) : F n - 2*G n = 4*n*(n-3) := by
  unfold F G
  ring

theorem ratio_iff (n : ℚ) (hn : 0 < n) : F n = 2*G n ↔ n = 3 := by
  constructor
  · intro h
    have hz : 4*n*(n-3) = 0 := by
      rw [← ratio_factor n, h]
      ring
    rcases mul_eq_zero.mp hz with h4n | h3
    · exfalso
      linarith
    · linarith
  · intro h
    subst n
    norm_num [F, G]

theorem ratio_values : F 3 = 144 ∧ G 3 = 72 ∧ F 3 + G 3 = 216 := by
  norm_num [F, G]

-- 6. Common discrete generator: every quadratic here is a combination
-- of the triangular count, linear terms and constants.
theorem triangular_cross (a b : ℚ) : T (a+b)-T a-T b = a*b := by
  unfold T
  ring

theorem common_generator (a b n : ℚ) :
    Q a b = T (a+b)+T a+T b-a-b ∧
    star n = 12*T (n-1)+1 ∧
    F n = 24*T n ∧
    G n = 8*T n+8*n := by
  constructor
  · unfold Q T
    ring
  constructor
  · unfold star T
    ring
  constructor
  · unfold F T
    ring
  · unfold G T
    ring

-- Cuboid bridge; the edge sum and the pairwise products are distinct.
theorem cuboid_bridge :
    (4:ℚ)*(8+20+26) = F 3+G 3 ∧
    (8:ℚ)*20+8*26+20*26 = 888 ∧
    (1024:ℚ)-T 16 = 888 := by
  norm_num [F, G, T]

-- Auditing these commands after compilation reports the proof dependencies.
#print axioms triangular_closure
#print axioms eisenstein_unique
#print axioms accumulation_unique
#print axioms ratio_iff
#print axioms common_generator
#print axioms cuboid_bridge

end ROVGRID.EisensteinBridge
end
