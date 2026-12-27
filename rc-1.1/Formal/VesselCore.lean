import Lean
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace ROVGRID.Vessels

-- A normalized unit is not an axiom that fixes a generator.
def evolve {T : Type} (F : T → T) (s : T) : Nat → T
  | 0 => s
  | n+1 => F (evolve F s n)

theorem source_initial {T : Type} (F : T → T) (s : T) : evolve F s 0 = s := rfl
theorem source_step {T : Type} (F : T → T) (s : T) (n : Nat) :
    evolve F s (n+1) = F (evolve F s n) := rfl

theorem resolution_universal (k : Rat) (hk : k ≠ 0) : (1 : Rat)/k*k = 1 :=
  Rat.div_mul_cancel hk

theorem resolution_independent (k l : Rat) (hk : k ≠ 0) (hl : l ≠ 0) :
    (1 : Rat)/k*k = 1/l*l := by
  rw [resolution_universal k hk, resolution_universal l hl]

theorem diameter_of_radius (L : Int) : L + L = 2 * L := by omega

-- First closing time of a rational step, formulated without degrees.
theorem rational_rotation_closure (p k n : Nat) (h : k.Coprime p) :
    k ∣ n*p ↔ k ∣ n := by
  constructor
  · intro hd
    apply Nat.Coprime.dvd_of_dvd_mul_left h
    simpa [Nat.mul_comm] using hd
  · intro hd
    exact Nat.dvd_mul_right_of_dvd hd p

theorem rational_rotation_minimum (p k n : Nat) (_hk : 0 < k) (hn : 0 < n)
    (h : k.Coprime p) (hc : k ∣ n*p) : k ≤ n := by
  exact Nat.le_of_dvd hn ((rational_rotation_closure p k n h).mp hc)

theorem rational_rotation_closes (p k : Nat) : k ∣ k*p := Nat.dvd_mul_right k p

-- Nonzero signed shoelace area is an exact nondegeneracy certificate.
abbrev Point := Int × Int
def cross (p q : Point) : Int := p.1*q.2 - p.2*q.1
def chainArea (first : Point) : Point → List Point → Int
  | last, [] => cross last first
  | last, q::qs => cross last q + chainArea first q qs
def signedArea2 : List Point → Int
  | [] => 0
  | p::ps => chainArea p p ps

theorem fewer_than_three_zero_area (v : List Point) (h : v.length < 3) :
    signedArea2 v = 0 := by
  cases v with
  | nil => rfl
  | cons p ps =>
    cases ps with
    | nil => simp [signedArea2, chainArea, cross]; grind
    | cons q qs =>
      cases qs with
      | nil => simp [signedArea2, chainArea, cross]; grind
      | cons r rs => simp at h; omega

theorem positive_area_requires_three (v : List Point) (h : signedArea2 v ≠ 0) :
    3 ≤ v.length := by
  by_cases hc : 3 ≤ v.length
  · exact hc
  · exact False.elim (h (fewer_than_three_zero_area v (by omega)))

theorem triangle_attains_minimum :
    signedArea2 [(0,0),(1,0),(0,1)] = 1 ∧
    ([(0,0),(1,0),(0,1)] : List Point).length = 3 := by decide

-- Algebraic angle identities, not a proof of geometric angle-sum theorem.
theorem regular_turn (b : Rat) (hb : b ≠ 0) : (1 : Rat)/b*b = 1 := resolution_universal b hb

theorem regular_angle_identity (b : Rat) (hb : b ≠ 0) :
    ((b-2)/2)/b*b = (b-2)/2 := Rat.div_mul_cancel hb

def cubeWords : Nat → List (List Bool)
  | 0 => [[]]
  | d+1 => (cubeWords d).map (false :: ·) ++ (cubeWords d).map (true :: ·)
theorem cube_vertices (d : Nat) : (cubeWords d).length = 2^d := by
  induction d with
  | zero => decide
  | succ d ih => simp [cubeWords, ih, Nat.pow_succ]; omega

def edgeCount (d : Nat) : Nat := ((List.range d).flatMap
    (fun _ => cubeWords (d-1))).length
theorem sum_constant {T : Type} (xs : List T) (c : Nat) :
    (xs.map (fun _ => c)).sum = xs.length*c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]
theorem cube_edges (d : Nat) : edgeCount d = d*2^(d-1) := by
  simp [edgeCount, List.length_flatMap, cube_vertices, sum_constant]

-- A face is a word in {fixed-zero, fixed-one, free}.
def binom : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | d+1, j+1 => binom d j + binom d (j+1)

def faceCount : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | d+1, 0 => 2 * faceCount d 0
  | d+1, j+1 => 2 * faceCount d (j+1) + faceCount d j

theorem binom_outside (d j : Nat) (h : d < j) : binom d j = 0 := by
  induction d generalizing j with
  | zero => cases j with | zero => omega | succ j => rfl
  | succ d ih =>
    cases j with
    | zero => omega
    | succ j =>
      simp [binom, ih j (by omega), ih (j+1) (by omega)]

theorem binom_zero (d : Nat) : binom d 0 = 1 := by cases d <;> rfl
theorem faces_closed_formula (d j : Nat) : faceCount d j = binom d j * 2^(d-j) := by
  induction d generalizing j with
  | zero => cases j <;> simp [faceCount, binom]
  | succ d ih =>
    cases j with
    | zero => simp [faceCount, binom, ih, binom_zero, Nat.pow_succ, Nat.mul_comm]
    | succ j =>
      simp only [faceCount, binom, ih]
      by_cases hj : j < d
      · have hsub : d - j = (d - (j+1))+1 := by omega
        have hsub2 : d+1-(j+1) = d-j := by omega
        rw [hsub2, hsub, Nat.pow_succ]
        grind
      · have hz : binom d (j+1) = 0 := binom_outside d (j+1) (by omega)
        have hsub : d+1-(j+1) = d-j := by omega
        simp [hz, hsub]

theorem pair_balance_identity (d P : Int) (h : 2*P = d*(d-1)) :
    2*(P-d) = d*(d-3) := by grind
theorem pair_balance_unique (d P : Int) (hd : d > 0) (h : 2*P = d*(d-1)) :
    P = d ↔ d = 3 := by
  have ident := pair_balance_identity d P h
  constructor
  · intro hp
    have hzero : d*(d-3)=0 := by rw [←ident, hp]; omega
    rcases Int.mul_eq_zero.mp hzero with e|e <;> omega
  · intro e
    subst d
    omega

theorem universal_carry (b i : Nat) (hb : 2 ≤ b) :
    (b-1)*b^i + b^i = b^(i+1) := by
  rw [Nat.pow_succ, Nat.mul_comm (b^i) b]
  have h : b-1+1=b := by omega
  rw [←h, Nat.add_mul]
  simp

theorem gcd_lcm_conserves (p q : Nat) : p.gcd q * p.lcm q = p*q :=
  Nat.gcd_mul_lcm p q
theorem common_refinement (p q : Nat) :
    p ∣ p.lcm q ∧ q ∣ p.lcm q ∧ ∀ k, p ∣ k → q ∣ k → p.lcm q ∣ k :=
  ⟨Nat.dvd_lcm_left p q, Nat.dvd_lcm_right p q, fun _ h₁ h₂ => Nat.lcm_dvd h₁ h₂⟩
theorem common_divisor (p q : Nat) :
    p.gcd q ∣ p ∧ p.gcd q ∣ q ∧ ∀ k, k ∣ p → k ∣ q → k ∣ p.gcd q :=
  ⟨Nat.gcd_dvd_left p q, Nat.gcd_dvd_right p q, fun _ h₁ h₂ => Nat.dvd_gcd h₁ h₂⟩

-- Membership of a reduced rational point in a cyclic grid is denominator divisibility.
theorem grid_intersection (den p q : Nat) :
    (den ∣ p ∧ den ∣ q) ↔ den ∣ p.gcd q := by
  constructor
  · intro h; exact Nat.dvd_gcd h.1 h.2
  · intro h
    exact ⟨Nat.dvd_trans h (Nat.gcd_dvd_left p q),
      Nat.dvd_trans h (Nat.gcd_dvd_right p q)⟩

theorem reduced_point_intersection (den num p q : Nat) (h : den.Coprime num) :
    (den ∣ p*num ∧ den ∣ q*num) ↔ den ∣ p.gcd q := by
  rw [rational_rotation_closure num den p h, rational_rotation_closure num den q h]
  exact grid_intersection den p q

def growthDiff (d n : Nat) : Int := ((n+1 : Nat)^d : Int) - (n^d : Nat)
-- Int casting stated explicitly to avoid truncating subtraction.
def delta (S : Nat → Int) (n : Nat) : Int := S (n+1)-S n
def accumulated (S : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => accumulated S n + delta S n

theorem telescoping_growth (S : Nat → Int) (n : Nat) : S n = S 0 + accumulated S n := by
  induction n with
  | zero => simp [accumulated]
  | succ n ih => simp only [accumulated, delta]; omega

theorem cube_shell (n : Int) : (n+1)^3-n^3 = 3*n^2+3*n+1 := by grind
theorem inner_shell (A : Int) : A^3-(A-1)^3 = 3*A^2-3*A+1 := by grind
theorem shell_difference (A : Int) :
    ((A+1)^3-A^3)-(A^3-(A-1)^3) = 6*A := by grind
theorem shell_balance_factor (A : Int) :
    (A^3-(A-1)^3)-(((A+1)^3-A^3)-(A^3-(A-1)^3))-1 = 3*A*(A-3) := by grind
theorem shell_balance_unique (A : Int) (hA : 0 < A) :
    A^3-(A-1)^3-1 = ((A+1)^3-A^3)-(A^3-(A-1)^3) ↔ A=3 := by
  have h := shell_balance_factor A
  constructor
  · intro e
    have hz : 3*A*(A-3)=0 := by omega
    rcases Int.mul_eq_zero.mp hz with h₁|h₂
    · omega
    · omega
  · intro e
    subst A
    decide

theorem sector_balance_factor (A m I : Int) (hI : 2*(I-1)=m*A*(A-1)) :
    2*(I-1-m*A)=m*A*(A-3) := by grind
theorem sector_balance_unique (A m I : Int) (hA : 0<A) (hm : 0<m)
    (hI : 2*(I-1)=m*A*(A-1)) : I-1=m*A ↔ A=3 := by
  have ident := sector_balance_factor A m I hI
  constructor
  · intro e
    have hz : m*A*(A-3)=0 := by omega
    rcases Int.mul_eq_zero.mp hz with h₁|h₂
    · rcases Int.mul_eq_zero.mp h₁ with h₃|h₄ <;> omega
    · omega
  · intro e
    subst A
    simp at ident
    omega

-- Composition/iteration preserves any specified observable.
theorem vessel_composition {V Q : Type} (f g : V → V) (q : V → Q)
    (hf : ∀ x, q (f x)=q x) (hg : ∀ x, q (g x)=q x) (x : V) :
    q (g (f x))=q x := by rw [hg,hf]

theorem vessel_iteration {V Q : Type} (f : V → V) (q : V → Q)
    (hf : ∀ x, q (f x)=q x) (x : V) (n : Nat) :
    q (evolve f x n)=q x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [source_step,hf,ih]

end ROVGRID.Vessels
