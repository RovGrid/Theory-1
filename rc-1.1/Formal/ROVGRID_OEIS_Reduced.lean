import Mathlib

/- ROVGRID_OEIS_Reduced | Theory-1 | f26c2d178d4d4b01d48ebb17452a5fb23810c32a | ROVGRID_OEIS_Reduced.lean | historical check 49260349362 -/
section
/-!
# ROVGRID: reduced numerator and denominator sequences
Research companion to A402257 (draft at time of writing).
The statements below concern the exact rational family, not physical claims.
-/

namespace ROVGRID.OEIS

def rawNum (n : ℕ) : ℕ := 1628 * n + 148
def rawDen (n : ℕ) : ℕ := 518 * n + 49
def factor (n : ℕ) : ℕ := Nat.gcd (11 * n + 1) 21
def a (n : ℕ) : ℕ := rawNum n / factor n
def b (n : ℕ) : ℕ := rawDen n / factor n

theorem conservation (n : ℤ) :
    22 * (74 * n + 7) - 148 * (11 * n + 1) = 6 := by
  ring

theorem rational_identity (n : ℕ) :
    (1628 * (n : ℚ) + 148) / (518 * (n : ℚ) + 49) =
      22 / 7 - 6 / (518 * (n : ℚ) + 49) := by
  have h : (518 * (n : ℚ) + 49) ≠ 0 := by positivity
  field_simp [h]
  ring

-- The two pairs have precisely the same common divisors.
theorem common_divisors (n d : ℕ) :
    (d ∣ rawNum n ∧ d ∣ rawDen n) ↔
    (d ∣ 11 * n + 1 ∧ d ∣ 21) := by
  unfold rawNum rawDen
  constructor
  · rintro ⟨hN, hD⟩
    have h42 : d ∣ 42 := by
      have h := Nat.dvd_sub (Nat.dvd_mul_left_of_dvd hD 22)
        (Nat.dvd_mul_left_of_dvd hN 7)
      have he : 22 * (518 * n + 49) - 7 * (1628 * n + 148) = 42 := by omega
      rwa [he] at h
    have h21 : d ∣ 21 := by
      have h := Nat.dvd_sub (Nat.dvd_mul_left_of_dvd hD 21)
        (Nat.dvd_mul_left_of_dvd h42 (259 * n + 24))
      have he : 21 * (518 * n + 49) - (259 * n + 24) * 42 = 21 := by omega
      rwa [he] at h
    have hX : d ∣ 11 * n + 1 := by
      have h := Nat.dvd_sub hN
        (Nat.dvd_mul_left_of_dvd h21 (7 * (11 * n + 1)))
      have he : (1628 * n + 148) - (7 * (11 * n + 1)) * 21 = 11 * n + 1 := by omega
      rwa [he] at h
    exact ⟨hX, h21⟩
  · rintro ⟨hX, h21⟩
    have hN : d ∣ 1628 * n + 148 := by
      have h := Nat.dvd_mul_left_of_dvd hX 148
      have he : 148 * (11 * n + 1) = 1628 * n + 148 := by ring
      rwa [he] at h
    have h11D : d ∣ 11 * (518 * n + 49) := by
      have h := Nat.dvd_add (Nat.dvd_mul_left_of_dvd hX 518) h21
      have he : 518 * (11 * n + 1) + 21 = 11 * (518 * n + 49) := by ring
      rwa [he] at h
    have hD : d ∣ 518 * n + 49 := by
      have h := Nat.dvd_sub (Nat.dvd_mul_left_of_dvd h11D 2)
        (Nat.dvd_mul_left_of_dvd h21 (518 * n + 49))
      have he : 2 * (11 * (518 * n + 49)) - (518 * n + 49) * 21 = 518 * n + 49 := by omega
      rwa [he] at h
    exact ⟨hN, hD⟩

theorem gcd_formula (n : ℕ) :
    Nat.gcd (rawNum n) (rawDen n) = factor n := by
  unfold factor
  apply Nat.dvd_antisymm
  · obtain ⟨h1, h2⟩ := (common_divisors n _).mp
      ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩
    exact Nat.dvd_gcd h1 h2
  · obtain ⟨h1, h2⟩ := (common_divisors n _).mpr
      ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩
    exact Nat.dvd_gcd h1 h2

theorem numerator_formula (n : ℕ) :
    rawNum n / Nat.gcd (rawNum n) (rawDen n) =
      148 * (11 * n + 1) / Nat.gcd (11 * n + 1) 21 := by
  have h : 1628 * n + 148 = 148 * (11 * n + 1) := by ring
  rw [gcd_formula]
  change (1628 * n + 148) / Nat.gcd (11 * n + 1) 21 = _
  rw [h]

theorem denominator_formula (n : ℕ) :
    rawDen n / Nat.gcd (rawNum n) (rawDen n) =
      (518 * n + 49) / Nat.gcd (11 * n + 1) 21 := by
  rw [gcd_formula]
  rfl

theorem factor_pos (n : ℕ) : 0 < factor n := by
  unfold factor
  exact Nat.gcd_pos_of_pos_right _ (by decide)

theorem reduced_coprime (n : ℕ) : Nat.gcd (a n) (b n) = 1 := by
  unfold a b
  rw [← gcd_formula]
  rw [Nat.gcd_div (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)]
  rw [gcd_formula, Nat.div_self (factor_pos n)]

theorem denominator_pos (n : ℕ) : 0 < b n := by
  unfold b
  rw [← gcd_formula]
  apply Nat.div_gcd_pos_of_pos_right
  unfold rawDen
  omega

theorem same_fraction (n : ℕ) :
    a n * rawDen n = b n * rawNum n := by
  have hN : factor n ∣ rawNum n := by
    rw [← gcd_formula]
    exact Nat.gcd_dvd_left _ _
  have hD : factor n ∣ rawDen n := by
    rw [← gcd_formula]
    exact Nat.gcd_dvd_right _ _
  have hn : a n * factor n = rawNum n := Nat.div_mul_cancel hN
  have hd : b n * factor n = rawDen n := Nat.div_mul_cancel hD
  calc
    a n * rawDen n = a n * (b n * factor n) := congrArg (a n * ·) hd.symm
    _ = b n * (a n * factor n) := by ring
    _ = b n * rawNum n := congrArg (b n * ·) hn

theorem ninth_index : a 9 = 14800 ∧ b 9 = 4711 := by decide

theorem first_forty_numerators :
    (List.range 40).map a =
      [148,592,3404,5032,2220,1184,9916,3848,13172,14800,5476,18056,
       2812,7104,22940,24568,8732,27824,29452,1480,32708,34336,11988,
       37592,39220,13616,6068,44104,15244,47360,48988,16872,52244,
       7696,18500,57128,58756,20128,62012,63640] := by decide

theorem first_forty_denominators :
    (List.range 40).map b =
      [49,189,1085,1603,707,377,3157,1225,4193,4711,1743,5747,895,
       2261,7301,7819,2779,8855,9373,471,10409,10927,3815,11963,
       12481,4333,1931,14035,4851,15071,15589,5369,16625,2449,
       5887,18179,18697,6405,19733,20251] := by decide

#print axioms conservation
#print axioms rational_identity
#print axioms common_divisors
#print axioms gcd_formula
#print axioms numerator_formula
#print axioms denominator_formula
#print axioms factor_pos
#print axioms reduced_coprime
#print axioms denominator_pos
#print axioms same_fraction
#print axioms ninth_index
#print axioms first_forty_numerators
#print axioms first_forty_denominators

end ROVGRID.OEIS
end
