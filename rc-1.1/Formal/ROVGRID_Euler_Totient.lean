import Mathlib
import ROVGRID_Hopf160Concrete

/- ROVGRID_Euler_Totient | Theory-1 | 0069dcf796026b29b54115be67eb3cbdb5ef85bf | ROVGRID_Euler_Totient.lean | historical check 49104890823 -/
section
/-! Euler totient bridge: exact arithmetic and finite combinatorics.
    No biological dynamics or physical identification is assumed. -/
namespace ROVGRID.EulerTotient
open ROVGRID.Hopf160Concrete

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cell_decomposition : (1024 : ℕ) = 136 + 888 := by decide
theorem shell_factorization : (888 : ℕ) = 24 * 37 := by decide
theorem scalar_identity : (73 : ℕ)^2 - 1 = 6 * 888 := by decide
theorem cell_factorization : (1024 : ℕ) = 32^2 := by decide
theorem factor_888 : (888 : ℕ) = 2^3 * 3 * 37 := by decide
theorem factor_136 : (136 : ℕ) = 2^3 * 17 := by decide

-- Proof certificates for the exact finite domain, via prime-factor recurrence.
private theorem tot_0 : Nat.totient 0 = 0 := Nat.totient_zero
private theorem tot_1 : Nat.totient 1 = 1 := Nat.totient_one
private theorem tot_2 : Nat.totient 2 = 1 := by
  calc
    Nat.totient 2 = Nat.totient (2*1) := by rw [show (2*1 : ℕ) = 2 by decide]
    _ = (2-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 1)
    _ = 1 := by rw [tot_1]
private theorem tot_3 : Nat.totient 3 = 2 := by
  calc
    Nat.totient 3 = Nat.totient (3*1) := by rw [show (3*1 : ℕ) = 3 by decide]
    _ = (3-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 1)
    _ = 2 := by rw [tot_1]
private theorem tot_4 : Nat.totient 4 = 2 := by
  calc
    Nat.totient 4 = Nat.totient (2*2) := by rw [show (2*2 : ℕ) = 4 by decide]
    _ = 2 * Nat.totient 2 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 2)
    _ = 2 := by rw [tot_2]
private theorem tot_5 : Nat.totient 5 = 4 := by
  calc
    Nat.totient 5 = Nat.totient (5*1) := by rw [show (5*1 : ℕ) = 5 by decide]
    _ = (5-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 1)
    _ = 4 := by rw [tot_1]
private theorem tot_6 : Nat.totient 6 = 2 := by
  calc
    Nat.totient 6 = Nat.totient (2*3) := by rw [show (2*3 : ℕ) = 6 by decide]
    _ = (2-1) * Nat.totient 3 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 3)
    _ = 2 := by rw [tot_3]
private theorem tot_7 : Nat.totient 7 = 6 := by
  calc
    Nat.totient 7 = Nat.totient (7*1) := by rw [show (7*1 : ℕ) = 7 by decide]
    _ = (7-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) (by decide : ¬ 7 ∣ 1)
    _ = 6 := by rw [tot_1]
private theorem tot_8 : Nat.totient 8 = 4 := by
  calc
    Nat.totient 8 = Nat.totient (2*4) := by rw [show (2*4 : ℕ) = 8 by decide]
    _ = 2 * Nat.totient 4 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 4)
    _ = 4 := by rw [tot_4]
private theorem tot_9 : Nat.totient 9 = 6 := by
  calc
    Nat.totient 9 = Nat.totient (3*3) := by rw [show (3*3 : ℕ) = 9 by decide]
    _ = 3 * Nat.totient 3 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 3)
    _ = 6 := by rw [tot_3]
private theorem tot_10 : Nat.totient 10 = 4 := by
  calc
    Nat.totient 10 = Nat.totient (2*5) := by rw [show (2*5 : ℕ) = 10 by decide]
    _ = (2-1) * Nat.totient 5 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 5)
    _ = 4 := by rw [tot_5]
private theorem tot_11 : Nat.totient 11 = 10 := by
  calc
    Nat.totient 11 = Nat.totient (11*1) := by rw [show (11*1 : ℕ) = 11 by decide]
    _ = (11-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 11) (by decide : ¬ 11 ∣ 1)
    _ = 10 := by rw [tot_1]
private theorem tot_12 : Nat.totient 12 = 4 := by
  calc
    Nat.totient 12 = Nat.totient (2*6) := by rw [show (2*6 : ℕ) = 12 by decide]
    _ = 2 * Nat.totient 6 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 6)
    _ = 4 := by rw [tot_6]
private theorem tot_13 : Nat.totient 13 = 12 := by
  calc
    Nat.totient 13 = Nat.totient (13*1) := by rw [show (13*1 : ℕ) = 13 by decide]
    _ = (13-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 13) (by decide : ¬ 13 ∣ 1)
    _ = 12 := by rw [tot_1]
private theorem tot_14 : Nat.totient 14 = 6 := by
  calc
    Nat.totient 14 = Nat.totient (2*7) := by rw [show (2*7 : ℕ) = 14 by decide]
    _ = (2-1) * Nat.totient 7 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 7)
    _ = 6 := by rw [tot_7]
private theorem tot_15 : Nat.totient 15 = 8 := by
  calc
    Nat.totient 15 = Nat.totient (3*5) := by rw [show (3*5 : ℕ) = 15 by decide]
    _ = (3-1) * Nat.totient 5 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 5)
    _ = 8 := by rw [tot_5]
private theorem tot_16 : Nat.totient 16 = 8 := by
  calc
    Nat.totient 16 = Nat.totient (2*8) := by rw [show (2*8 : ℕ) = 16 by decide]
    _ = 2 * Nat.totient 8 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 8)
    _ = 8 := by rw [tot_8]
private theorem tot_17 : Nat.totient 17 = 16 := by
  calc
    Nat.totient 17 = Nat.totient (17*1) := by rw [show (17*1 : ℕ) = 17 by decide]
    _ = (17-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 17) (by decide : ¬ 17 ∣ 1)
    _ = 16 := by rw [tot_1]
private theorem tot_18 : Nat.totient 18 = 6 := by
  calc
    Nat.totient 18 = Nat.totient (2*9) := by rw [show (2*9 : ℕ) = 18 by decide]
    _ = (2-1) * Nat.totient 9 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 9)
    _ = 6 := by rw [tot_9]
private theorem tot_19 : Nat.totient 19 = 18 := by
  calc
    Nat.totient 19 = Nat.totient (19*1) := by rw [show (19*1 : ℕ) = 19 by decide]
    _ = (19-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 19) (by decide : ¬ 19 ∣ 1)
    _ = 18 := by rw [tot_1]
private theorem tot_20 : Nat.totient 20 = 8 := by
  calc
    Nat.totient 20 = Nat.totient (2*10) := by rw [show (2*10 : ℕ) = 20 by decide]
    _ = 2 * Nat.totient 10 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 10)
    _ = 8 := by rw [tot_10]
private theorem tot_21 : Nat.totient 21 = 12 := by
  calc
    Nat.totient 21 = Nat.totient (3*7) := by rw [show (3*7 : ℕ) = 21 by decide]
    _ = (3-1) * Nat.totient 7 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 7)
    _ = 12 := by rw [tot_7]
private theorem tot_22 : Nat.totient 22 = 10 := by
  calc
    Nat.totient 22 = Nat.totient (2*11) := by rw [show (2*11 : ℕ) = 22 by decide]
    _ = (2-1) * Nat.totient 11 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 11)
    _ = 10 := by rw [tot_11]
private theorem tot_23 : Nat.totient 23 = 22 := by
  calc
    Nat.totient 23 = Nat.totient (23*1) := by rw [show (23*1 : ℕ) = 23 by decide]
    _ = (23-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 23) (by decide : ¬ 23 ∣ 1)
    _ = 22 := by rw [tot_1]
private theorem tot_24 : Nat.totient 24 = 8 := by
  calc
    Nat.totient 24 = Nat.totient (2*12) := by rw [show (2*12 : ℕ) = 24 by decide]
    _ = 2 * Nat.totient 12 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 12)
    _ = 8 := by rw [tot_12]
private theorem tot_25 : Nat.totient 25 = 20 := by
  calc
    Nat.totient 25 = Nat.totient (5*5) := by rw [show (5*5 : ℕ) = 25 by decide]
    _ = 5 * Nat.totient 5 := Nat.totient_mul_of_dvd (by decide : 5 ∣ 5)
    _ = 20 := by rw [tot_5]
private theorem tot_26 : Nat.totient 26 = 12 := by
  calc
    Nat.totient 26 = Nat.totient (2*13) := by rw [show (2*13 : ℕ) = 26 by decide]
    _ = (2-1) * Nat.totient 13 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 13)
    _ = 12 := by rw [tot_13]
private theorem tot_27 : Nat.totient 27 = 18 := by
  calc
    Nat.totient 27 = Nat.totient (3*9) := by rw [show (3*9 : ℕ) = 27 by decide]
    _ = 3 * Nat.totient 9 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 9)
    _ = 18 := by rw [tot_9]
private theorem tot_28 : Nat.totient 28 = 12 := by
  calc
    Nat.totient 28 = Nat.totient (2*14) := by rw [show (2*14 : ℕ) = 28 by decide]
    _ = 2 * Nat.totient 14 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 14)
    _ = 12 := by rw [tot_14]
private theorem tot_29 : Nat.totient 29 = 28 := by
  calc
    Nat.totient 29 = Nat.totient (29*1) := by rw [show (29*1 : ℕ) = 29 by decide]
    _ = (29-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 29) (by decide : ¬ 29 ∣ 1)
    _ = 28 := by rw [tot_1]
private theorem tot_30 : Nat.totient 30 = 8 := by
  calc
    Nat.totient 30 = Nat.totient (2*15) := by rw [show (2*15 : ℕ) = 30 by decide]
    _ = (2-1) * Nat.totient 15 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 15)
    _ = 8 := by rw [tot_15]
private theorem tot_31 : Nat.totient 31 = 30 := by
  calc
    Nat.totient 31 = Nat.totient (31*1) := by rw [show (31*1 : ℕ) = 31 by decide]
    _ = (31-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 31) (by decide : ¬ 31 ∣ 1)
    _ = 30 := by rw [tot_1]
private theorem tot_32 : Nat.totient 32 = 16 := by
  calc
    Nat.totient 32 = Nat.totient (2*16) := by rw [show (2*16 : ℕ) = 32 by decide]
    _ = 2 * Nat.totient 16 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 16)
    _ = 16 := by rw [tot_16]
private theorem tot_33 : Nat.totient 33 = 20 := by
  calc
    Nat.totient 33 = Nat.totient (3*11) := by rw [show (3*11 : ℕ) = 33 by decide]
    _ = (3-1) * Nat.totient 11 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 11)
    _ = 20 := by rw [tot_11]
private theorem tot_34 : Nat.totient 34 = 16 := by
  calc
    Nat.totient 34 = Nat.totient (2*17) := by rw [show (2*17 : ℕ) = 34 by decide]
    _ = (2-1) * Nat.totient 17 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 17)
    _ = 16 := by rw [tot_17]
private theorem tot_35 : Nat.totient 35 = 24 := by
  calc
    Nat.totient 35 = Nat.totient (5*7) := by rw [show (5*7 : ℕ) = 35 by decide]
    _ = (5-1) * Nat.totient 7 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 7)
    _ = 24 := by rw [tot_7]
private theorem tot_36 : Nat.totient 36 = 12 := by
  calc
    Nat.totient 36 = Nat.totient (2*18) := by rw [show (2*18 : ℕ) = 36 by decide]
    _ = 2 * Nat.totient 18 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 18)
    _ = 12 := by rw [tot_18]
private theorem tot_37 : Nat.totient 37 = 36 := by
  calc
    Nat.totient 37 = Nat.totient (37*1) := by rw [show (37*1 : ℕ) = 37 by decide]
    _ = (37-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 37) (by decide : ¬ 37 ∣ 1)
    _ = 36 := by rw [tot_1]
private theorem tot_38 : Nat.totient 38 = 18 := by
  calc
    Nat.totient 38 = Nat.totient (2*19) := by rw [show (2*19 : ℕ) = 38 by decide]
    _ = (2-1) * Nat.totient 19 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 19)
    _ = 18 := by rw [tot_19]
private theorem tot_39 : Nat.totient 39 = 24 := by
  calc
    Nat.totient 39 = Nat.totient (3*13) := by rw [show (3*13 : ℕ) = 39 by decide]
    _ = (3-1) * Nat.totient 13 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 13)
    _ = 24 := by rw [tot_13]
private theorem tot_40 : Nat.totient 40 = 16 := by
  calc
    Nat.totient 40 = Nat.totient (2*20) := by rw [show (2*20 : ℕ) = 40 by decide]
    _ = 2 * Nat.totient 20 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 20)
    _ = 16 := by rw [tot_20]
private theorem tot_41 : Nat.totient 41 = 40 := by
  calc
    Nat.totient 41 = Nat.totient (41*1) := by rw [show (41*1 : ℕ) = 41 by decide]
    _ = (41-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 41) (by decide : ¬ 41 ∣ 1)
    _ = 40 := by rw [tot_1]
private theorem tot_42 : Nat.totient 42 = 12 := by
  calc
    Nat.totient 42 = Nat.totient (2*21) := by rw [show (2*21 : ℕ) = 42 by decide]
    _ = (2-1) * Nat.totient 21 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 21)
    _ = 12 := by rw [tot_21]
private theorem tot_43 : Nat.totient 43 = 42 := by
  calc
    Nat.totient 43 = Nat.totient (43*1) := by rw [show (43*1 : ℕ) = 43 by decide]
    _ = (43-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 43) (by decide : ¬ 43 ∣ 1)
    _ = 42 := by rw [tot_1]
private theorem tot_44 : Nat.totient 44 = 20 := by
  calc
    Nat.totient 44 = Nat.totient (2*22) := by rw [show (2*22 : ℕ) = 44 by decide]
    _ = 2 * Nat.totient 22 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 22)
    _ = 20 := by rw [tot_22]
private theorem tot_45 : Nat.totient 45 = 24 := by
  calc
    Nat.totient 45 = Nat.totient (3*15) := by rw [show (3*15 : ℕ) = 45 by decide]
    _ = 3 * Nat.totient 15 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 15)
    _ = 24 := by rw [tot_15]
private theorem tot_46 : Nat.totient 46 = 22 := by
  calc
    Nat.totient 46 = Nat.totient (2*23) := by rw [show (2*23 : ℕ) = 46 by decide]
    _ = (2-1) * Nat.totient 23 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 23)
    _ = 22 := by rw [tot_23]
private theorem tot_47 : Nat.totient 47 = 46 := by
  calc
    Nat.totient 47 = Nat.totient (47*1) := by rw [show (47*1 : ℕ) = 47 by decide]
    _ = (47-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 47) (by decide : ¬ 47 ∣ 1)
    _ = 46 := by rw [tot_1]
private theorem tot_48 : Nat.totient 48 = 16 := by
  calc
    Nat.totient 48 = Nat.totient (2*24) := by rw [show (2*24 : ℕ) = 48 by decide]
    _ = 2 * Nat.totient 24 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 24)
    _ = 16 := by rw [tot_24]
private theorem tot_49 : Nat.totient 49 = 42 := by
  calc
    Nat.totient 49 = Nat.totient (7*7) := by rw [show (7*7 : ℕ) = 49 by decide]
    _ = 7 * Nat.totient 7 := Nat.totient_mul_of_dvd (by decide : 7 ∣ 7)
    _ = 42 := by rw [tot_7]
private theorem tot_50 : Nat.totient 50 = 20 := by
  calc
    Nat.totient 50 = Nat.totient (2*25) := by rw [show (2*25 : ℕ) = 50 by decide]
    _ = (2-1) * Nat.totient 25 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 25)
    _ = 20 := by rw [tot_25]
private theorem tot_51 : Nat.totient 51 = 32 := by
  calc
    Nat.totient 51 = Nat.totient (3*17) := by rw [show (3*17 : ℕ) = 51 by decide]
    _ = (3-1) * Nat.totient 17 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 17)
    _ = 32 := by rw [tot_17]
private theorem tot_52 : Nat.totient 52 = 24 := by
  calc
    Nat.totient 52 = Nat.totient (2*26) := by rw [show (2*26 : ℕ) = 52 by decide]
    _ = 2 * Nat.totient 26 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 26)
    _ = 24 := by rw [tot_26]
private theorem tot_53 : Nat.totient 53 = 52 := by
  calc
    Nat.totient 53 = Nat.totient (53*1) := by rw [show (53*1 : ℕ) = 53 by decide]
    _ = (53-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 53) (by decide : ¬ 53 ∣ 1)
    _ = 52 := by rw [tot_1]
private theorem tot_54 : Nat.totient 54 = 18 := by
  calc
    Nat.totient 54 = Nat.totient (2*27) := by rw [show (2*27 : ℕ) = 54 by decide]
    _ = (2-1) * Nat.totient 27 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 27)
    _ = 18 := by rw [tot_27]
private theorem tot_55 : Nat.totient 55 = 40 := by
  calc
    Nat.totient 55 = Nat.totient (5*11) := by rw [show (5*11 : ℕ) = 55 by decide]
    _ = (5-1) * Nat.totient 11 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 11)
    _ = 40 := by rw [tot_11]
private theorem tot_56 : Nat.totient 56 = 24 := by
  calc
    Nat.totient 56 = Nat.totient (2*28) := by rw [show (2*28 : ℕ) = 56 by decide]
    _ = 2 * Nat.totient 28 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 28)
    _ = 24 := by rw [tot_28]
private theorem tot_57 : Nat.totient 57 = 36 := by
  calc
    Nat.totient 57 = Nat.totient (3*19) := by rw [show (3*19 : ℕ) = 57 by decide]
    _ = (3-1) * Nat.totient 19 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 19)
    _ = 36 := by rw [tot_19]
private theorem tot_58 : Nat.totient 58 = 28 := by
  calc
    Nat.totient 58 = Nat.totient (2*29) := by rw [show (2*29 : ℕ) = 58 by decide]
    _ = (2-1) * Nat.totient 29 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 29)
    _ = 28 := by rw [tot_29]
private theorem tot_59 : Nat.totient 59 = 58 := by
  calc
    Nat.totient 59 = Nat.totient (59*1) := by rw [show (59*1 : ℕ) = 59 by decide]
    _ = (59-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 59) (by decide : ¬ 59 ∣ 1)
    _ = 58 := by rw [tot_1]
private theorem tot_60 : Nat.totient 60 = 16 := by
  calc
    Nat.totient 60 = Nat.totient (2*30) := by rw [show (2*30 : ℕ) = 60 by decide]
    _ = 2 * Nat.totient 30 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 30)
    _ = 16 := by rw [tot_30]
private theorem tot_61 : Nat.totient 61 = 60 := by
  calc
    Nat.totient 61 = Nat.totient (61*1) := by rw [show (61*1 : ℕ) = 61 by decide]
    _ = (61-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 61) (by decide : ¬ 61 ∣ 1)
    _ = 60 := by rw [tot_1]
private theorem tot_62 : Nat.totient 62 = 30 := by
  calc
    Nat.totient 62 = Nat.totient (2*31) := by rw [show (2*31 : ℕ) = 62 by decide]
    _ = (2-1) * Nat.totient 31 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 31)
    _ = 30 := by rw [tot_31]
private theorem tot_63 : Nat.totient 63 = 36 := by
  calc
    Nat.totient 63 = Nat.totient (3*21) := by rw [show (3*21 : ℕ) = 63 by decide]
    _ = 3 * Nat.totient 21 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 21)
    _ = 36 := by rw [tot_21]
private theorem tot_64 : Nat.totient 64 = 32 := by
  calc
    Nat.totient 64 = Nat.totient (2*32) := by rw [show (2*32 : ℕ) = 64 by decide]
    _ = 2 * Nat.totient 32 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 32)
    _ = 32 := by rw [tot_32]
private theorem tot_65 : Nat.totient 65 = 48 := by
  calc
    Nat.totient 65 = Nat.totient (5*13) := by rw [show (5*13 : ℕ) = 65 by decide]
    _ = (5-1) * Nat.totient 13 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 13)
    _ = 48 := by rw [tot_13]
private theorem tot_66 : Nat.totient 66 = 20 := by
  calc
    Nat.totient 66 = Nat.totient (2*33) := by rw [show (2*33 : ℕ) = 66 by decide]
    _ = (2-1) * Nat.totient 33 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 33)
    _ = 20 := by rw [tot_33]
private theorem tot_67 : Nat.totient 67 = 66 := by
  calc
    Nat.totient 67 = Nat.totient (67*1) := by rw [show (67*1 : ℕ) = 67 by decide]
    _ = (67-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 67) (by decide : ¬ 67 ∣ 1)
    _ = 66 := by rw [tot_1]
private theorem tot_68 : Nat.totient 68 = 32 := by
  calc
    Nat.totient 68 = Nat.totient (2*34) := by rw [show (2*34 : ℕ) = 68 by decide]
    _ = 2 * Nat.totient 34 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 34)
    _ = 32 := by rw [tot_34]
private theorem tot_69 : Nat.totient 69 = 44 := by
  calc
    Nat.totient 69 = Nat.totient (3*23) := by rw [show (3*23 : ℕ) = 69 by decide]
    _ = (3-1) * Nat.totient 23 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 23)
    _ = 44 := by rw [tot_23]
private theorem tot_70 : Nat.totient 70 = 24 := by
  calc
    Nat.totient 70 = Nat.totient (2*35) := by rw [show (2*35 : ℕ) = 70 by decide]
    _ = (2-1) * Nat.totient 35 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 35)
    _ = 24 := by rw [tot_35]
private theorem tot_71 : Nat.totient 71 = 70 := by
  calc
    Nat.totient 71 = Nat.totient (71*1) := by rw [show (71*1 : ℕ) = 71 by decide]
    _ = (71-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 71) (by decide : ¬ 71 ∣ 1)
    _ = 70 := by rw [tot_1]
private theorem tot_72 : Nat.totient 72 = 24 := by
  calc
    Nat.totient 72 = Nat.totient (2*36) := by rw [show (2*36 : ℕ) = 72 by decide]
    _ = 2 * Nat.totient 36 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 36)
    _ = 24 := by rw [tot_36]
private theorem tot_73 : Nat.totient 73 = 72 := by
  calc
    Nat.totient 73 = Nat.totient (73*1) := by rw [show (73*1 : ℕ) = 73 by decide]
    _ = (73-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 73) (by decide : ¬ 73 ∣ 1)
    _ = 72 := by rw [tot_1]
private theorem tot_74 : Nat.totient 74 = 36 := by
  calc
    Nat.totient 74 = Nat.totient (2*37) := by rw [show (2*37 : ℕ) = 74 by decide]
    _ = (2-1) * Nat.totient 37 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 37)
    _ = 36 := by rw [tot_37]
private theorem tot_75 : Nat.totient 75 = 40 := by
  calc
    Nat.totient 75 = Nat.totient (3*25) := by rw [show (3*25 : ℕ) = 75 by decide]
    _ = (3-1) * Nat.totient 25 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 25)
    _ = 40 := by rw [tot_25]
private theorem tot_76 : Nat.totient 76 = 36 := by
  calc
    Nat.totient 76 = Nat.totient (2*38) := by rw [show (2*38 : ℕ) = 76 by decide]
    _ = 2 * Nat.totient 38 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 38)
    _ = 36 := by rw [tot_38]
private theorem tot_77 : Nat.totient 77 = 60 := by
  calc
    Nat.totient 77 = Nat.totient (7*11) := by rw [show (7*11 : ℕ) = 77 by decide]
    _ = (7-1) * Nat.totient 11 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) (by decide : ¬ 7 ∣ 11)
    _ = 60 := by rw [tot_11]
private theorem tot_78 : Nat.totient 78 = 24 := by
  calc
    Nat.totient 78 = Nat.totient (2*39) := by rw [show (2*39 : ℕ) = 78 by decide]
    _ = (2-1) * Nat.totient 39 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 39)
    _ = 24 := by rw [tot_39]
private theorem tot_79 : Nat.totient 79 = 78 := by
  calc
    Nat.totient 79 = Nat.totient (79*1) := by rw [show (79*1 : ℕ) = 79 by decide]
    _ = (79-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 79) (by decide : ¬ 79 ∣ 1)
    _ = 78 := by rw [tot_1]
private theorem tot_80 : Nat.totient 80 = 32 := by
  calc
    Nat.totient 80 = Nat.totient (2*40) := by rw [show (2*40 : ℕ) = 80 by decide]
    _ = 2 * Nat.totient 40 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 40)
    _ = 32 := by rw [tot_40]
private theorem tot_81 : Nat.totient 81 = 54 := by
  calc
    Nat.totient 81 = Nat.totient (3*27) := by rw [show (3*27 : ℕ) = 81 by decide]
    _ = 3 * Nat.totient 27 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 27)
    _ = 54 := by rw [tot_27]
private theorem tot_82 : Nat.totient 82 = 40 := by
  calc
    Nat.totient 82 = Nat.totient (2*41) := by rw [show (2*41 : ℕ) = 82 by decide]
    _ = (2-1) * Nat.totient 41 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 41)
    _ = 40 := by rw [tot_41]
private theorem tot_83 : Nat.totient 83 = 82 := by
  calc
    Nat.totient 83 = Nat.totient (83*1) := by rw [show (83*1 : ℕ) = 83 by decide]
    _ = (83-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 83) (by decide : ¬ 83 ∣ 1)
    _ = 82 := by rw [tot_1]
private theorem tot_84 : Nat.totient 84 = 24 := by
  calc
    Nat.totient 84 = Nat.totient (2*42) := by rw [show (2*42 : ℕ) = 84 by decide]
    _ = 2 * Nat.totient 42 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 42)
    _ = 24 := by rw [tot_42]
private theorem tot_85 : Nat.totient 85 = 64 := by
  calc
    Nat.totient 85 = Nat.totient (5*17) := by rw [show (5*17 : ℕ) = 85 by decide]
    _ = (5-1) * Nat.totient 17 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 17)
    _ = 64 := by rw [tot_17]
private theorem tot_86 : Nat.totient 86 = 42 := by
  calc
    Nat.totient 86 = Nat.totient (2*43) := by rw [show (2*43 : ℕ) = 86 by decide]
    _ = (2-1) * Nat.totient 43 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 43)
    _ = 42 := by rw [tot_43]
private theorem tot_87 : Nat.totient 87 = 56 := by
  calc
    Nat.totient 87 = Nat.totient (3*29) := by rw [show (3*29 : ℕ) = 87 by decide]
    _ = (3-1) * Nat.totient 29 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 29)
    _ = 56 := by rw [tot_29]
private theorem tot_88 : Nat.totient 88 = 40 := by
  calc
    Nat.totient 88 = Nat.totient (2*44) := by rw [show (2*44 : ℕ) = 88 by decide]
    _ = 2 * Nat.totient 44 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 44)
    _ = 40 := by rw [tot_44]
private theorem tot_89 : Nat.totient 89 = 88 := by
  calc
    Nat.totient 89 = Nat.totient (89*1) := by rw [show (89*1 : ℕ) = 89 by decide]
    _ = (89-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 89) (by decide : ¬ 89 ∣ 1)
    _ = 88 := by rw [tot_1]
private theorem tot_90 : Nat.totient 90 = 24 := by
  calc
    Nat.totient 90 = Nat.totient (2*45) := by rw [show (2*45 : ℕ) = 90 by decide]
    _ = (2-1) * Nat.totient 45 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 45)
    _ = 24 := by rw [tot_45]
private theorem tot_91 : Nat.totient 91 = 72 := by
  calc
    Nat.totient 91 = Nat.totient (7*13) := by rw [show (7*13 : ℕ) = 91 by decide]
    _ = (7-1) * Nat.totient 13 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) (by decide : ¬ 7 ∣ 13)
    _ = 72 := by rw [tot_13]
private theorem tot_92 : Nat.totient 92 = 44 := by
  calc
    Nat.totient 92 = Nat.totient (2*46) := by rw [show (2*46 : ℕ) = 92 by decide]
    _ = 2 * Nat.totient 46 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 46)
    _ = 44 := by rw [tot_46]
private theorem tot_93 : Nat.totient 93 = 60 := by
  calc
    Nat.totient 93 = Nat.totient (3*31) := by rw [show (3*31 : ℕ) = 93 by decide]
    _ = (3-1) * Nat.totient 31 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 31)
    _ = 60 := by rw [tot_31]
private theorem tot_94 : Nat.totient 94 = 46 := by
  calc
    Nat.totient 94 = Nat.totient (2*47) := by rw [show (2*47 : ℕ) = 94 by decide]
    _ = (2-1) * Nat.totient 47 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 47)
    _ = 46 := by rw [tot_47]
private theorem tot_95 : Nat.totient 95 = 72 := by
  calc
    Nat.totient 95 = Nat.totient (5*19) := by rw [show (5*19 : ℕ) = 95 by decide]
    _ = (5-1) * Nat.totient 19 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 19)
    _ = 72 := by rw [tot_19]
private theorem tot_96 : Nat.totient 96 = 32 := by
  calc
    Nat.totient 96 = Nat.totient (2*48) := by rw [show (2*48 : ℕ) = 96 by decide]
    _ = 2 * Nat.totient 48 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 48)
    _ = 32 := by rw [tot_48]
private theorem tot_97 : Nat.totient 97 = 96 := by
  calc
    Nat.totient 97 = Nat.totient (97*1) := by rw [show (97*1 : ℕ) = 97 by decide]
    _ = (97-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 97) (by decide : ¬ 97 ∣ 1)
    _ = 96 := by rw [tot_1]
private theorem tot_98 : Nat.totient 98 = 42 := by
  calc
    Nat.totient 98 = Nat.totient (2*49) := by rw [show (2*49 : ℕ) = 98 by decide]
    _ = (2-1) * Nat.totient 49 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 49)
    _ = 42 := by rw [tot_49]
private theorem tot_99 : Nat.totient 99 = 60 := by
  calc
    Nat.totient 99 = Nat.totient (3*33) := by rw [show (3*33 : ℕ) = 99 by decide]
    _ = 3 * Nat.totient 33 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 33)
    _ = 60 := by rw [tot_33]
private theorem tot_100 : Nat.totient 100 = 40 := by
  calc
    Nat.totient 100 = Nat.totient (2*50) := by rw [show (2*50 : ℕ) = 100 by decide]
    _ = 2 * Nat.totient 50 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 50)
    _ = 40 := by rw [tot_50]
private theorem tot_101 : Nat.totient 101 = 100 := by
  calc
    Nat.totient 101 = Nat.totient (101*1) := by rw [show (101*1 : ℕ) = 101 by decide]
    _ = (101-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 101) (by decide : ¬ 101 ∣ 1)
    _ = 100 := by rw [tot_1]
private theorem tot_102 : Nat.totient 102 = 32 := by
  calc
    Nat.totient 102 = Nat.totient (2*51) := by rw [show (2*51 : ℕ) = 102 by decide]
    _ = (2-1) * Nat.totient 51 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 51)
    _ = 32 := by rw [tot_51]
private theorem tot_103 : Nat.totient 103 = 102 := by
  calc
    Nat.totient 103 = Nat.totient (103*1) := by rw [show (103*1 : ℕ) = 103 by decide]
    _ = (103-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 103) (by decide : ¬ 103 ∣ 1)
    _ = 102 := by rw [tot_1]
private theorem tot_104 : Nat.totient 104 = 48 := by
  calc
    Nat.totient 104 = Nat.totient (2*52) := by rw [show (2*52 : ℕ) = 104 by decide]
    _ = 2 * Nat.totient 52 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 52)
    _ = 48 := by rw [tot_52]
private theorem tot_105 : Nat.totient 105 = 48 := by
  calc
    Nat.totient 105 = Nat.totient (3*35) := by rw [show (3*35 : ℕ) = 105 by decide]
    _ = (3-1) * Nat.totient 35 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 35)
    _ = 48 := by rw [tot_35]
private theorem tot_106 : Nat.totient 106 = 52 := by
  calc
    Nat.totient 106 = Nat.totient (2*53) := by rw [show (2*53 : ℕ) = 106 by decide]
    _ = (2-1) * Nat.totient 53 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 53)
    _ = 52 := by rw [tot_53]
private theorem tot_107 : Nat.totient 107 = 106 := by
  calc
    Nat.totient 107 = Nat.totient (107*1) := by rw [show (107*1 : ℕ) = 107 by decide]
    _ = (107-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 107) (by decide : ¬ 107 ∣ 1)
    _ = 106 := by rw [tot_1]
private theorem tot_108 : Nat.totient 108 = 36 := by
  calc
    Nat.totient 108 = Nat.totient (2*54) := by rw [show (2*54 : ℕ) = 108 by decide]
    _ = 2 * Nat.totient 54 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 54)
    _ = 36 := by rw [tot_54]
private theorem tot_109 : Nat.totient 109 = 108 := by
  calc
    Nat.totient 109 = Nat.totient (109*1) := by rw [show (109*1 : ℕ) = 109 by decide]
    _ = (109-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 109) (by decide : ¬ 109 ∣ 1)
    _ = 108 := by rw [tot_1]
private theorem tot_110 : Nat.totient 110 = 40 := by
  calc
    Nat.totient 110 = Nat.totient (2*55) := by rw [show (2*55 : ℕ) = 110 by decide]
    _ = (2-1) * Nat.totient 55 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 55)
    _ = 40 := by rw [tot_55]
private theorem tot_111 : Nat.totient 111 = 72 := by
  calc
    Nat.totient 111 = Nat.totient (3*37) := by rw [show (3*37 : ℕ) = 111 by decide]
    _ = (3-1) * Nat.totient 37 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 37)
    _ = 72 := by rw [tot_37]
private theorem tot_112 : Nat.totient 112 = 48 := by
  calc
    Nat.totient 112 = Nat.totient (2*56) := by rw [show (2*56 : ℕ) = 112 by decide]
    _ = 2 * Nat.totient 56 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 56)
    _ = 48 := by rw [tot_56]
private theorem tot_113 : Nat.totient 113 = 112 := by
  calc
    Nat.totient 113 = Nat.totient (113*1) := by rw [show (113*1 : ℕ) = 113 by decide]
    _ = (113-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 113) (by decide : ¬ 113 ∣ 1)
    _ = 112 := by rw [tot_1]
private theorem tot_114 : Nat.totient 114 = 36 := by
  calc
    Nat.totient 114 = Nat.totient (2*57) := by rw [show (2*57 : ℕ) = 114 by decide]
    _ = (2-1) * Nat.totient 57 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 57)
    _ = 36 := by rw [tot_57]
private theorem tot_115 : Nat.totient 115 = 88 := by
  calc
    Nat.totient 115 = Nat.totient (5*23) := by rw [show (5*23 : ℕ) = 115 by decide]
    _ = (5-1) * Nat.totient 23 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 23)
    _ = 88 := by rw [tot_23]
private theorem tot_116 : Nat.totient 116 = 56 := by
  calc
    Nat.totient 116 = Nat.totient (2*58) := by rw [show (2*58 : ℕ) = 116 by decide]
    _ = 2 * Nat.totient 58 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 58)
    _ = 56 := by rw [tot_58]
private theorem tot_117 : Nat.totient 117 = 72 := by
  calc
    Nat.totient 117 = Nat.totient (3*39) := by rw [show (3*39 : ℕ) = 117 by decide]
    _ = 3 * Nat.totient 39 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 39)
    _ = 72 := by rw [tot_39]
private theorem tot_118 : Nat.totient 118 = 58 := by
  calc
    Nat.totient 118 = Nat.totient (2*59) := by rw [show (2*59 : ℕ) = 118 by decide]
    _ = (2-1) * Nat.totient 59 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 59)
    _ = 58 := by rw [tot_59]
private theorem tot_119 : Nat.totient 119 = 96 := by
  calc
    Nat.totient 119 = Nat.totient (7*17) := by rw [show (7*17 : ℕ) = 119 by decide]
    _ = (7-1) * Nat.totient 17 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) (by decide : ¬ 7 ∣ 17)
    _ = 96 := by rw [tot_17]
private theorem tot_120 : Nat.totient 120 = 32 := by
  calc
    Nat.totient 120 = Nat.totient (2*60) := by rw [show (2*60 : ℕ) = 120 by decide]
    _ = 2 * Nat.totient 60 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 60)
    _ = 32 := by rw [tot_60]
private theorem tot_121 : Nat.totient 121 = 110 := by
  calc
    Nat.totient 121 = Nat.totient (11*11) := by rw [show (11*11 : ℕ) = 121 by decide]
    _ = 11 * Nat.totient 11 := Nat.totient_mul_of_dvd (by decide : 11 ∣ 11)
    _ = 110 := by rw [tot_11]
private theorem tot_122 : Nat.totient 122 = 60 := by
  calc
    Nat.totient 122 = Nat.totient (2*61) := by rw [show (2*61 : ℕ) = 122 by decide]
    _ = (2-1) * Nat.totient 61 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 61)
    _ = 60 := by rw [tot_61]
private theorem tot_123 : Nat.totient 123 = 80 := by
  calc
    Nat.totient 123 = Nat.totient (3*41) := by rw [show (3*41 : ℕ) = 123 by decide]
    _ = (3-1) * Nat.totient 41 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 41)
    _ = 80 := by rw [tot_41]
private theorem tot_124 : Nat.totient 124 = 60 := by
  calc
    Nat.totient 124 = Nat.totient (2*62) := by rw [show (2*62 : ℕ) = 124 by decide]
    _ = 2 * Nat.totient 62 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 62)
    _ = 60 := by rw [tot_62]
private theorem tot_125 : Nat.totient 125 = 100 := by
  calc
    Nat.totient 125 = Nat.totient (5*25) := by rw [show (5*25 : ℕ) = 125 by decide]
    _ = 5 * Nat.totient 25 := Nat.totient_mul_of_dvd (by decide : 5 ∣ 25)
    _ = 100 := by rw [tot_25]
private theorem tot_126 : Nat.totient 126 = 36 := by
  calc
    Nat.totient 126 = Nat.totient (2*63) := by rw [show (2*63 : ℕ) = 126 by decide]
    _ = (2-1) * Nat.totient 63 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 63)
    _ = 36 := by rw [tot_63]
private theorem tot_127 : Nat.totient 127 = 126 := by
  calc
    Nat.totient 127 = Nat.totient (127*1) := by rw [show (127*1 : ℕ) = 127 by decide]
    _ = (127-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 127) (by decide : ¬ 127 ∣ 1)
    _ = 126 := by rw [tot_1]
private theorem tot_128 : Nat.totient 128 = 64 := by
  calc
    Nat.totient 128 = Nat.totient (2*64) := by rw [show (2*64 : ℕ) = 128 by decide]
    _ = 2 * Nat.totient 64 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 64)
    _ = 64 := by rw [tot_64]
private theorem tot_129 : Nat.totient 129 = 84 := by
  calc
    Nat.totient 129 = Nat.totient (3*43) := by rw [show (3*43 : ℕ) = 129 by decide]
    _ = (3-1) * Nat.totient 43 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 43)
    _ = 84 := by rw [tot_43]
private theorem tot_130 : Nat.totient 130 = 48 := by
  calc
    Nat.totient 130 = Nat.totient (2*65) := by rw [show (2*65 : ℕ) = 130 by decide]
    _ = (2-1) * Nat.totient 65 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 65)
    _ = 48 := by rw [tot_65]
private theorem tot_131 : Nat.totient 131 = 130 := by
  calc
    Nat.totient 131 = Nat.totient (131*1) := by rw [show (131*1 : ℕ) = 131 by decide]
    _ = (131-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 131) (by decide : ¬ 131 ∣ 1)
    _ = 130 := by rw [tot_1]
private theorem tot_132 : Nat.totient 132 = 40 := by
  calc
    Nat.totient 132 = Nat.totient (2*66) := by rw [show (2*66 : ℕ) = 132 by decide]
    _ = 2 * Nat.totient 66 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 66)
    _ = 40 := by rw [tot_66]
private theorem tot_133 : Nat.totient 133 = 108 := by
  calc
    Nat.totient 133 = Nat.totient (7*19) := by rw [show (7*19 : ℕ) = 133 by decide]
    _ = (7-1) * Nat.totient 19 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) (by decide : ¬ 7 ∣ 19)
    _ = 108 := by rw [tot_19]
private theorem tot_134 : Nat.totient 134 = 66 := by
  calc
    Nat.totient 134 = Nat.totient (2*67) := by rw [show (2*67 : ℕ) = 134 by decide]
    _ = (2-1) * Nat.totient 67 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 67)
    _ = 66 := by rw [tot_67]
private theorem tot_135 : Nat.totient 135 = 72 := by
  calc
    Nat.totient 135 = Nat.totient (3*45) := by rw [show (3*45 : ℕ) = 135 by decide]
    _ = 3 * Nat.totient 45 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 45)
    _ = 72 := by rw [tot_45]
private theorem tot_136 : Nat.totient 136 = 64 := by
  calc
    Nat.totient 136 = Nat.totient (2*68) := by rw [show (2*68 : ℕ) = 136 by decide]
    _ = 2 * Nat.totient 68 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 68)
    _ = 64 := by rw [tot_68]
private theorem tot_137 : Nat.totient 137 = 136 := by
  calc
    Nat.totient 137 = Nat.totient (137*1) := by rw [show (137*1 : ℕ) = 137 by decide]
    _ = (137-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 137) (by decide : ¬ 137 ∣ 1)
    _ = 136 := by rw [tot_1]
private theorem tot_138 : Nat.totient 138 = 44 := by
  calc
    Nat.totient 138 = Nat.totient (2*69) := by rw [show (2*69 : ℕ) = 138 by decide]
    _ = (2-1) * Nat.totient 69 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 69)
    _ = 44 := by rw [tot_69]
private theorem tot_139 : Nat.totient 139 = 138 := by
  calc
    Nat.totient 139 = Nat.totient (139*1) := by rw [show (139*1 : ℕ) = 139 by decide]
    _ = (139-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 139) (by decide : ¬ 139 ∣ 1)
    _ = 138 := by rw [tot_1]
private theorem tot_140 : Nat.totient 140 = 48 := by
  calc
    Nat.totient 140 = Nat.totient (2*70) := by rw [show (2*70 : ℕ) = 140 by decide]
    _ = 2 * Nat.totient 70 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 70)
    _ = 48 := by rw [tot_70]
private theorem tot_141 : Nat.totient 141 = 92 := by
  calc
    Nat.totient 141 = Nat.totient (3*47) := by rw [show (3*47 : ℕ) = 141 by decide]
    _ = (3-1) * Nat.totient 47 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 47)
    _ = 92 := by rw [tot_47]
private theorem tot_142 : Nat.totient 142 = 70 := by
  calc
    Nat.totient 142 = Nat.totient (2*71) := by rw [show (2*71 : ℕ) = 142 by decide]
    _ = (2-1) * Nat.totient 71 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 71)
    _ = 70 := by rw [tot_71]
private theorem tot_143 : Nat.totient 143 = 120 := by
  calc
    Nat.totient 143 = Nat.totient (11*13) := by rw [show (11*13 : ℕ) = 143 by decide]
    _ = (11-1) * Nat.totient 13 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 11) (by decide : ¬ 11 ∣ 13)
    _ = 120 := by rw [tot_13]
private theorem tot_144 : Nat.totient 144 = 48 := by
  calc
    Nat.totient 144 = Nat.totient (2*72) := by rw [show (2*72 : ℕ) = 144 by decide]
    _ = 2 * Nat.totient 72 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 72)
    _ = 48 := by rw [tot_72]
private theorem tot_145 : Nat.totient 145 = 112 := by
  calc
    Nat.totient 145 = Nat.totient (5*29) := by rw [show (5*29 : ℕ) = 145 by decide]
    _ = (5-1) * Nat.totient 29 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 29)
    _ = 112 := by rw [tot_29]
private theorem tot_146 : Nat.totient 146 = 72 := by
  calc
    Nat.totient 146 = Nat.totient (2*73) := by rw [show (2*73 : ℕ) = 146 by decide]
    _ = (2-1) * Nat.totient 73 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 73)
    _ = 72 := by rw [tot_73]
private theorem tot_147 : Nat.totient 147 = 84 := by
  calc
    Nat.totient 147 = Nat.totient (3*49) := by rw [show (3*49 : ℕ) = 147 by decide]
    _ = (3-1) * Nat.totient 49 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 49)
    _ = 84 := by rw [tot_49]
private theorem tot_148 : Nat.totient 148 = 72 := by
  calc
    Nat.totient 148 = Nat.totient (2*74) := by rw [show (2*74 : ℕ) = 148 by decide]
    _ = 2 * Nat.totient 74 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 74)
    _ = 72 := by rw [tot_74]
private theorem tot_149 : Nat.totient 149 = 148 := by
  calc
    Nat.totient 149 = Nat.totient (149*1) := by rw [show (149*1 : ℕ) = 149 by decide]
    _ = (149-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 149) (by decide : ¬ 149 ∣ 1)
    _ = 148 := by rw [tot_1]
private theorem tot_150 : Nat.totient 150 = 40 := by
  calc
    Nat.totient 150 = Nat.totient (2*75) := by rw [show (2*75 : ℕ) = 150 by decide]
    _ = (2-1) * Nat.totient 75 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 75)
    _ = 40 := by rw [tot_75]
private theorem tot_151 : Nat.totient 151 = 150 := by
  calc
    Nat.totient 151 = Nat.totient (151*1) := by rw [show (151*1 : ℕ) = 151 by decide]
    _ = (151-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 151) (by decide : ¬ 151 ∣ 1)
    _ = 150 := by rw [tot_1]
private theorem tot_152 : Nat.totient 152 = 72 := by
  calc
    Nat.totient 152 = Nat.totient (2*76) := by rw [show (2*76 : ℕ) = 152 by decide]
    _ = 2 * Nat.totient 76 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 76)
    _ = 72 := by rw [tot_76]
private theorem tot_153 : Nat.totient 153 = 96 := by
  calc
    Nat.totient 153 = Nat.totient (3*51) := by rw [show (3*51 : ℕ) = 153 by decide]
    _ = 3 * Nat.totient 51 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 51)
    _ = 96 := by rw [tot_51]
private theorem tot_154 : Nat.totient 154 = 60 := by
  calc
    Nat.totient 154 = Nat.totient (2*77) := by rw [show (2*77 : ℕ) = 154 by decide]
    _ = (2-1) * Nat.totient 77 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 77)
    _ = 60 := by rw [tot_77]
private theorem tot_155 : Nat.totient 155 = 120 := by
  calc
    Nat.totient 155 = Nat.totient (5*31) := by rw [show (5*31 : ℕ) = 155 by decide]
    _ = (5-1) * Nat.totient 31 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 31)
    _ = 120 := by rw [tot_31]
private theorem tot_156 : Nat.totient 156 = 48 := by
  calc
    Nat.totient 156 = Nat.totient (2*78) := by rw [show (2*78 : ℕ) = 156 by decide]
    _ = 2 * Nat.totient 78 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 78)
    _ = 48 := by rw [tot_78]
private theorem tot_157 : Nat.totient 157 = 156 := by
  calc
    Nat.totient 157 = Nat.totient (157*1) := by rw [show (157*1 : ℕ) = 157 by decide]
    _ = (157-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 157) (by decide : ¬ 157 ∣ 1)
    _ = 156 := by rw [tot_1]
private theorem tot_158 : Nat.totient 158 = 78 := by
  calc
    Nat.totient 158 = Nat.totient (2*79) := by rw [show (2*79 : ℕ) = 158 by decide]
    _ = (2-1) * Nat.totient 79 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 79)
    _ = 78 := by rw [tot_79]
private theorem tot_159 : Nat.totient 159 = 104 := by
  calc
    Nat.totient 159 = Nat.totient (3*53) := by rw [show (3*53 : ℕ) = 159 by decide]
    _ = (3-1) * Nat.totient 53 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 53)
    _ = 104 := by rw [tot_53]
private theorem tot_160 : Nat.totient 160 = 64 := by
  calc
    Nat.totient 160 = Nat.totient (2*80) := by rw [show (2*80 : ℕ) = 160 by decide]
    _ = 2 * Nat.totient 80 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 80)
    _ = 64 := by rw [tot_80]
private theorem tot_161 : Nat.totient 161 = 132 := by
  calc
    Nat.totient 161 = Nat.totient (7*23) := by rw [show (7*23 : ℕ) = 161 by decide]
    _ = (7-1) * Nat.totient 23 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) (by decide : ¬ 7 ∣ 23)
    _ = 132 := by rw [tot_23]
private theorem tot_162 : Nat.totient 162 = 54 := by
  calc
    Nat.totient 162 = Nat.totient (2*81) := by rw [show (2*81 : ℕ) = 162 by decide]
    _ = (2-1) * Nat.totient 81 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 81)
    _ = 54 := by rw [tot_81]
private theorem tot_163 : Nat.totient 163 = 162 := by
  calc
    Nat.totient 163 = Nat.totient (163*1) := by rw [show (163*1 : ℕ) = 163 by decide]
    _ = (163-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 163) (by decide : ¬ 163 ∣ 1)
    _ = 162 := by rw [tot_1]
private theorem tot_164 : Nat.totient 164 = 80 := by
  calc
    Nat.totient 164 = Nat.totient (2*82) := by rw [show (2*82 : ℕ) = 164 by decide]
    _ = 2 * Nat.totient 82 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 82)
    _ = 80 := by rw [tot_82]
private theorem tot_165 : Nat.totient 165 = 80 := by
  calc
    Nat.totient 165 = Nat.totient (3*55) := by rw [show (3*55 : ℕ) = 165 by decide]
    _ = (3-1) * Nat.totient 55 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 55)
    _ = 80 := by rw [tot_55]
private theorem tot_166 : Nat.totient 166 = 82 := by
  calc
    Nat.totient 166 = Nat.totient (2*83) := by rw [show (2*83 : ℕ) = 166 by decide]
    _ = (2-1) * Nat.totient 83 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 83)
    _ = 82 := by rw [tot_83]
private theorem tot_167 : Nat.totient 167 = 166 := by
  calc
    Nat.totient 167 = Nat.totient (167*1) := by rw [show (167*1 : ℕ) = 167 by decide]
    _ = (167-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 167) (by decide : ¬ 167 ∣ 1)
    _ = 166 := by rw [tot_1]
private theorem tot_168 : Nat.totient 168 = 48 := by
  calc
    Nat.totient 168 = Nat.totient (2*84) := by rw [show (2*84 : ℕ) = 168 by decide]
    _ = 2 * Nat.totient 84 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 84)
    _ = 48 := by rw [tot_84]
private theorem tot_169 : Nat.totient 169 = 156 := by
  calc
    Nat.totient 169 = Nat.totient (13*13) := by rw [show (13*13 : ℕ) = 169 by decide]
    _ = 13 * Nat.totient 13 := Nat.totient_mul_of_dvd (by decide : 13 ∣ 13)
    _ = 156 := by rw [tot_13]
private theorem tot_170 : Nat.totient 170 = 64 := by
  calc
    Nat.totient 170 = Nat.totient (2*85) := by rw [show (2*85 : ℕ) = 170 by decide]
    _ = (2-1) * Nat.totient 85 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 85)
    _ = 64 := by rw [tot_85]
private theorem tot_171 : Nat.totient 171 = 108 := by
  calc
    Nat.totient 171 = Nat.totient (3*57) := by rw [show (3*57 : ℕ) = 171 by decide]
    _ = 3 * Nat.totient 57 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 57)
    _ = 108 := by rw [tot_57]
private theorem tot_172 : Nat.totient 172 = 84 := by
  calc
    Nat.totient 172 = Nat.totient (2*86) := by rw [show (2*86 : ℕ) = 172 by decide]
    _ = 2 * Nat.totient 86 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 86)
    _ = 84 := by rw [tot_86]
private theorem tot_173 : Nat.totient 173 = 172 := by
  calc
    Nat.totient 173 = Nat.totient (173*1) := by rw [show (173*1 : ℕ) = 173 by decide]
    _ = (173-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 173) (by decide : ¬ 173 ∣ 1)
    _ = 172 := by rw [tot_1]
private theorem tot_174 : Nat.totient 174 = 56 := by
  calc
    Nat.totient 174 = Nat.totient (2*87) := by rw [show (2*87 : ℕ) = 174 by decide]
    _ = (2-1) * Nat.totient 87 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 87)
    _ = 56 := by rw [tot_87]
private theorem tot_175 : Nat.totient 175 = 120 := by
  calc
    Nat.totient 175 = Nat.totient (5*35) := by rw [show (5*35 : ℕ) = 175 by decide]
    _ = 5 * Nat.totient 35 := Nat.totient_mul_of_dvd (by decide : 5 ∣ 35)
    _ = 120 := by rw [tot_35]
private theorem tot_176 : Nat.totient 176 = 80 := by
  calc
    Nat.totient 176 = Nat.totient (2*88) := by rw [show (2*88 : ℕ) = 176 by decide]
    _ = 2 * Nat.totient 88 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 88)
    _ = 80 := by rw [tot_88]
private theorem tot_177 : Nat.totient 177 = 116 := by
  calc
    Nat.totient 177 = Nat.totient (3*59) := by rw [show (3*59 : ℕ) = 177 by decide]
    _ = (3-1) * Nat.totient 59 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 59)
    _ = 116 := by rw [tot_59]
private theorem tot_178 : Nat.totient 178 = 88 := by
  calc
    Nat.totient 178 = Nat.totient (2*89) := by rw [show (2*89 : ℕ) = 178 by decide]
    _ = (2-1) * Nat.totient 89 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 89)
    _ = 88 := by rw [tot_89]
private theorem tot_179 : Nat.totient 179 = 178 := by
  calc
    Nat.totient 179 = Nat.totient (179*1) := by rw [show (179*1 : ℕ) = 179 by decide]
    _ = (179-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 179) (by decide : ¬ 179 ∣ 1)
    _ = 178 := by rw [tot_1]
private theorem tot_180 : Nat.totient 180 = 48 := by
  calc
    Nat.totient 180 = Nat.totient (2*90) := by rw [show (2*90 : ℕ) = 180 by decide]
    _ = 2 * Nat.totient 90 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 90)
    _ = 48 := by rw [tot_90]
private theorem tot_181 : Nat.totient 181 = 180 := by
  calc
    Nat.totient 181 = Nat.totient (181*1) := by rw [show (181*1 : ℕ) = 181 by decide]
    _ = (181-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 181) (by decide : ¬ 181 ∣ 1)
    _ = 180 := by rw [tot_1]
private theorem tot_182 : Nat.totient 182 = 72 := by
  calc
    Nat.totient 182 = Nat.totient (2*91) := by rw [show (2*91 : ℕ) = 182 by decide]
    _ = (2-1) * Nat.totient 91 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 91)
    _ = 72 := by rw [tot_91]
private theorem tot_183 : Nat.totient 183 = 120 := by
  calc
    Nat.totient 183 = Nat.totient (3*61) := by rw [show (3*61 : ℕ) = 183 by decide]
    _ = (3-1) * Nat.totient 61 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 61)
    _ = 120 := by rw [tot_61]
private theorem tot_184 : Nat.totient 184 = 88 := by
  calc
    Nat.totient 184 = Nat.totient (2*92) := by rw [show (2*92 : ℕ) = 184 by decide]
    _ = 2 * Nat.totient 92 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 92)
    _ = 88 := by rw [tot_92]
private theorem tot_185 : Nat.totient 185 = 144 := by
  calc
    Nat.totient 185 = Nat.totient (5*37) := by rw [show (5*37 : ℕ) = 185 by decide]
    _ = (5-1) * Nat.totient 37 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 37)
    _ = 144 := by rw [tot_37]
private theorem tot_186 : Nat.totient 186 = 60 := by
  calc
    Nat.totient 186 = Nat.totient (2*93) := by rw [show (2*93 : ℕ) = 186 by decide]
    _ = (2-1) * Nat.totient 93 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 93)
    _ = 60 := by rw [tot_93]
private theorem tot_187 : Nat.totient 187 = 160 := by
  calc
    Nat.totient 187 = Nat.totient (11*17) := by rw [show (11*17 : ℕ) = 187 by decide]
    _ = (11-1) * Nat.totient 17 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 11) (by decide : ¬ 11 ∣ 17)
    _ = 160 := by rw [tot_17]
private theorem tot_188 : Nat.totient 188 = 92 := by
  calc
    Nat.totient 188 = Nat.totient (2*94) := by rw [show (2*94 : ℕ) = 188 by decide]
    _ = 2 * Nat.totient 94 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 94)
    _ = 92 := by rw [tot_94]
private theorem tot_189 : Nat.totient 189 = 108 := by
  calc
    Nat.totient 189 = Nat.totient (3*63) := by rw [show (3*63 : ℕ) = 189 by decide]
    _ = 3 * Nat.totient 63 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 63)
    _ = 108 := by rw [tot_63]
private theorem tot_190 : Nat.totient 190 = 72 := by
  calc
    Nat.totient 190 = Nat.totient (2*95) := by rw [show (2*95 : ℕ) = 190 by decide]
    _ = (2-1) * Nat.totient 95 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 95)
    _ = 72 := by rw [tot_95]
private theorem tot_191 : Nat.totient 191 = 190 := by
  calc
    Nat.totient 191 = Nat.totient (191*1) := by rw [show (191*1 : ℕ) = 191 by decide]
    _ = (191-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 191) (by decide : ¬ 191 ∣ 1)
    _ = 190 := by rw [tot_1]
private theorem tot_192 : Nat.totient 192 = 64 := by
  calc
    Nat.totient 192 = Nat.totient (2*96) := by rw [show (2*96 : ℕ) = 192 by decide]
    _ = 2 * Nat.totient 96 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 96)
    _ = 64 := by rw [tot_96]
private theorem tot_193 : Nat.totient 193 = 192 := by
  calc
    Nat.totient 193 = Nat.totient (193*1) := by rw [show (193*1 : ℕ) = 193 by decide]
    _ = (193-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 193) (by decide : ¬ 193 ∣ 1)
    _ = 192 := by rw [tot_1]
private theorem tot_194 : Nat.totient 194 = 96 := by
  calc
    Nat.totient 194 = Nat.totient (2*97) := by rw [show (2*97 : ℕ) = 194 by decide]
    _ = (2-1) * Nat.totient 97 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 97)
    _ = 96 := by rw [tot_97]
private theorem tot_195 : Nat.totient 195 = 96 := by
  calc
    Nat.totient 195 = Nat.totient (3*65) := by rw [show (3*65 : ℕ) = 195 by decide]
    _ = (3-1) * Nat.totient 65 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 65)
    _ = 96 := by rw [tot_65]
private theorem tot_196 : Nat.totient 196 = 84 := by
  calc
    Nat.totient 196 = Nat.totient (2*98) := by rw [show (2*98 : ℕ) = 196 by decide]
    _ = 2 * Nat.totient 98 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 98)
    _ = 84 := by rw [tot_98]
private theorem tot_197 : Nat.totient 197 = 196 := by
  calc
    Nat.totient 197 = Nat.totient (197*1) := by rw [show (197*1 : ℕ) = 197 by decide]
    _ = (197-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 197) (by decide : ¬ 197 ∣ 1)
    _ = 196 := by rw [tot_1]
private theorem tot_198 : Nat.totient 198 = 60 := by
  calc
    Nat.totient 198 = Nat.totient (2*99) := by rw [show (2*99 : ℕ) = 198 by decide]
    _ = (2-1) * Nat.totient 99 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 99)
    _ = 60 := by rw [tot_99]
private theorem tot_199 : Nat.totient 199 = 198 := by
  calc
    Nat.totient 199 = Nat.totient (199*1) := by rw [show (199*1 : ℕ) = 199 by decide]
    _ = (199-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 199) (by decide : ¬ 199 ∣ 1)
    _ = 198 := by rw [tot_1]
private theorem tot_200 : Nat.totient 200 = 80 := by
  calc
    Nat.totient 200 = Nat.totient (2*100) := by rw [show (2*100 : ℕ) = 200 by decide]
    _ = 2 * Nat.totient 100 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 100)
    _ = 80 := by rw [tot_100]
private theorem tot_201 : Nat.totient 201 = 132 := by
  calc
    Nat.totient 201 = Nat.totient (3*67) := by rw [show (3*67 : ℕ) = 201 by decide]
    _ = (3-1) * Nat.totient 67 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 67)
    _ = 132 := by rw [tot_67]
private theorem tot_202 : Nat.totient 202 = 100 := by
  calc
    Nat.totient 202 = Nat.totient (2*101) := by rw [show (2*101 : ℕ) = 202 by decide]
    _ = (2-1) * Nat.totient 101 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 101)
    _ = 100 := by rw [tot_101]
private theorem tot_203 : Nat.totient 203 = 168 := by
  calc
    Nat.totient 203 = Nat.totient (7*29) := by rw [show (7*29 : ℕ) = 203 by decide]
    _ = (7-1) * Nat.totient 29 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) (by decide : ¬ 7 ∣ 29)
    _ = 168 := by rw [tot_29]
private theorem tot_204 : Nat.totient 204 = 64 := by
  calc
    Nat.totient 204 = Nat.totient (2*102) := by rw [show (2*102 : ℕ) = 204 by decide]
    _ = 2 * Nat.totient 102 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 102)
    _ = 64 := by rw [tot_102]
private theorem tot_205 : Nat.totient 205 = 160 := by
  calc
    Nat.totient 205 = Nat.totient (5*41) := by rw [show (5*41 : ℕ) = 205 by decide]
    _ = (5-1) * Nat.totient 41 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 41)
    _ = 160 := by rw [tot_41]
private theorem tot_206 : Nat.totient 206 = 102 := by
  calc
    Nat.totient 206 = Nat.totient (2*103) := by rw [show (2*103 : ℕ) = 206 by decide]
    _ = (2-1) * Nat.totient 103 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 103)
    _ = 102 := by rw [tot_103]
private theorem tot_207 : Nat.totient 207 = 132 := by
  calc
    Nat.totient 207 = Nat.totient (3*69) := by rw [show (3*69 : ℕ) = 207 by decide]
    _ = 3 * Nat.totient 69 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 69)
    _ = 132 := by rw [tot_69]
private theorem tot_208 : Nat.totient 208 = 96 := by
  calc
    Nat.totient 208 = Nat.totient (2*104) := by rw [show (2*104 : ℕ) = 208 by decide]
    _ = 2 * Nat.totient 104 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 104)
    _ = 96 := by rw [tot_104]
private theorem tot_209 : Nat.totient 209 = 180 := by
  calc
    Nat.totient 209 = Nat.totient (11*19) := by rw [show (11*19 : ℕ) = 209 by decide]
    _ = (11-1) * Nat.totient 19 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 11) (by decide : ¬ 11 ∣ 19)
    _ = 180 := by rw [tot_19]
private theorem tot_210 : Nat.totient 210 = 48 := by
  calc
    Nat.totient 210 = Nat.totient (2*105) := by rw [show (2*105 : ℕ) = 210 by decide]
    _ = (2-1) * Nat.totient 105 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 105)
    _ = 48 := by rw [tot_105]
private theorem tot_211 : Nat.totient 211 = 210 := by
  calc
    Nat.totient 211 = Nat.totient (211*1) := by rw [show (211*1 : ℕ) = 211 by decide]
    _ = (211-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 211) (by decide : ¬ 211 ∣ 1)
    _ = 210 := by rw [tot_1]
private theorem tot_212 : Nat.totient 212 = 104 := by
  calc
    Nat.totient 212 = Nat.totient (2*106) := by rw [show (2*106 : ℕ) = 212 by decide]
    _ = 2 * Nat.totient 106 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 106)
    _ = 104 := by rw [tot_106]
private theorem tot_213 : Nat.totient 213 = 140 := by
  calc
    Nat.totient 213 = Nat.totient (3*71) := by rw [show (3*71 : ℕ) = 213 by decide]
    _ = (3-1) * Nat.totient 71 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 71)
    _ = 140 := by rw [tot_71]
private theorem tot_214 : Nat.totient 214 = 106 := by
  calc
    Nat.totient 214 = Nat.totient (2*107) := by rw [show (2*107 : ℕ) = 214 by decide]
    _ = (2-1) * Nat.totient 107 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 107)
    _ = 106 := by rw [tot_107]
private theorem tot_215 : Nat.totient 215 = 168 := by
  calc
    Nat.totient 215 = Nat.totient (5*43) := by rw [show (5*43 : ℕ) = 215 by decide]
    _ = (5-1) * Nat.totient 43 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 43)
    _ = 168 := by rw [tot_43]
private theorem tot_216 : Nat.totient 216 = 72 := by
  calc
    Nat.totient 216 = Nat.totient (2*108) := by rw [show (2*108 : ℕ) = 216 by decide]
    _ = 2 * Nat.totient 108 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 108)
    _ = 72 := by rw [tot_108]
private theorem tot_217 : Nat.totient 217 = 180 := by
  calc
    Nat.totient 217 = Nat.totient (7*31) := by rw [show (7*31 : ℕ) = 217 by decide]
    _ = (7-1) * Nat.totient 31 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) (by decide : ¬ 7 ∣ 31)
    _ = 180 := by rw [tot_31]
private theorem tot_218 : Nat.totient 218 = 108 := by
  calc
    Nat.totient 218 = Nat.totient (2*109) := by rw [show (2*109 : ℕ) = 218 by decide]
    _ = (2-1) * Nat.totient 109 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 109)
    _ = 108 := by rw [tot_109]
private theorem tot_219 : Nat.totient 219 = 144 := by
  calc
    Nat.totient 219 = Nat.totient (3*73) := by rw [show (3*73 : ℕ) = 219 by decide]
    _ = (3-1) * Nat.totient 73 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 73)
    _ = 144 := by rw [tot_73]
private theorem tot_220 : Nat.totient 220 = 80 := by
  calc
    Nat.totient 220 = Nat.totient (2*110) := by rw [show (2*110 : ℕ) = 220 by decide]
    _ = 2 * Nat.totient 110 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 110)
    _ = 80 := by rw [tot_110]
private theorem tot_221 : Nat.totient 221 = 192 := by
  calc
    Nat.totient 221 = Nat.totient (13*17) := by rw [show (13*17 : ℕ) = 221 by decide]
    _ = (13-1) * Nat.totient 17 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 13) (by decide : ¬ 13 ∣ 17)
    _ = 192 := by rw [tot_17]
private theorem tot_222 : Nat.totient 222 = 72 := by
  calc
    Nat.totient 222 = Nat.totient (2*111) := by rw [show (2*111 : ℕ) = 222 by decide]
    _ = (2-1) * Nat.totient 111 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 111)
    _ = 72 := by rw [tot_111]
private theorem tot_223 : Nat.totient 223 = 222 := by
  calc
    Nat.totient 223 = Nat.totient (223*1) := by rw [show (223*1 : ℕ) = 223 by decide]
    _ = (223-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 223) (by decide : ¬ 223 ∣ 1)
    _ = 222 := by rw [tot_1]
private theorem tot_224 : Nat.totient 224 = 96 := by
  calc
    Nat.totient 224 = Nat.totient (2*112) := by rw [show (2*112 : ℕ) = 224 by decide]
    _ = 2 * Nat.totient 112 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 112)
    _ = 96 := by rw [tot_112]
private theorem tot_225 : Nat.totient 225 = 120 := by
  calc
    Nat.totient 225 = Nat.totient (3*75) := by rw [show (3*75 : ℕ) = 225 by decide]
    _ = 3 * Nat.totient 75 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 75)
    _ = 120 := by rw [tot_75]
private theorem tot_226 : Nat.totient 226 = 112 := by
  calc
    Nat.totient 226 = Nat.totient (2*113) := by rw [show (2*113 : ℕ) = 226 by decide]
    _ = (2-1) * Nat.totient 113 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 113)
    _ = 112 := by rw [tot_113]
private theorem tot_227 : Nat.totient 227 = 226 := by
  calc
    Nat.totient 227 = Nat.totient (227*1) := by rw [show (227*1 : ℕ) = 227 by decide]
    _ = (227-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 227) (by decide : ¬ 227 ∣ 1)
    _ = 226 := by rw [tot_1]
private theorem tot_228 : Nat.totient 228 = 72 := by
  calc
    Nat.totient 228 = Nat.totient (2*114) := by rw [show (2*114 : ℕ) = 228 by decide]
    _ = 2 * Nat.totient 114 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 114)
    _ = 72 := by rw [tot_114]
private theorem tot_229 : Nat.totient 229 = 228 := by
  calc
    Nat.totient 229 = Nat.totient (229*1) := by rw [show (229*1 : ℕ) = 229 by decide]
    _ = (229-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 229) (by decide : ¬ 229 ∣ 1)
    _ = 228 := by rw [tot_1]
private theorem tot_230 : Nat.totient 230 = 88 := by
  calc
    Nat.totient 230 = Nat.totient (2*115) := by rw [show (2*115 : ℕ) = 230 by decide]
    _ = (2-1) * Nat.totient 115 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 115)
    _ = 88 := by rw [tot_115]
private theorem tot_231 : Nat.totient 231 = 120 := by
  calc
    Nat.totient 231 = Nat.totient (3*77) := by rw [show (3*77 : ℕ) = 231 by decide]
    _ = (3-1) * Nat.totient 77 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 77)
    _ = 120 := by rw [tot_77]
private theorem tot_232 : Nat.totient 232 = 112 := by
  calc
    Nat.totient 232 = Nat.totient (2*116) := by rw [show (2*116 : ℕ) = 232 by decide]
    _ = 2 * Nat.totient 116 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 116)
    _ = 112 := by rw [tot_116]
private theorem tot_233 : Nat.totient 233 = 232 := by
  calc
    Nat.totient 233 = Nat.totient (233*1) := by rw [show (233*1 : ℕ) = 233 by decide]
    _ = (233-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 233) (by decide : ¬ 233 ∣ 1)
    _ = 232 := by rw [tot_1]
private theorem tot_234 : Nat.totient 234 = 72 := by
  calc
    Nat.totient 234 = Nat.totient (2*117) := by rw [show (2*117 : ℕ) = 234 by decide]
    _ = (2-1) * Nat.totient 117 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 117)
    _ = 72 := by rw [tot_117]
private theorem tot_235 : Nat.totient 235 = 184 := by
  calc
    Nat.totient 235 = Nat.totient (5*47) := by rw [show (5*47 : ℕ) = 235 by decide]
    _ = (5-1) * Nat.totient 47 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 47)
    _ = 184 := by rw [tot_47]
private theorem tot_236 : Nat.totient 236 = 116 := by
  calc
    Nat.totient 236 = Nat.totient (2*118) := by rw [show (2*118 : ℕ) = 236 by decide]
    _ = 2 * Nat.totient 118 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 118)
    _ = 116 := by rw [tot_118]
private theorem tot_237 : Nat.totient 237 = 156 := by
  calc
    Nat.totient 237 = Nat.totient (3*79) := by rw [show (3*79 : ℕ) = 237 by decide]
    _ = (3-1) * Nat.totient 79 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 79)
    _ = 156 := by rw [tot_79]
private theorem tot_238 : Nat.totient 238 = 96 := by
  calc
    Nat.totient 238 = Nat.totient (2*119) := by rw [show (2*119 : ℕ) = 238 by decide]
    _ = (2-1) * Nat.totient 119 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 119)
    _ = 96 := by rw [tot_119]
private theorem tot_239 : Nat.totient 239 = 238 := by
  calc
    Nat.totient 239 = Nat.totient (239*1) := by rw [show (239*1 : ℕ) = 239 by decide]
    _ = (239-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 239) (by decide : ¬ 239 ∣ 1)
    _ = 238 := by rw [tot_1]
private theorem tot_240 : Nat.totient 240 = 64 := by
  calc
    Nat.totient 240 = Nat.totient (2*120) := by rw [show (2*120 : ℕ) = 240 by decide]
    _ = 2 * Nat.totient 120 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 120)
    _ = 64 := by rw [tot_120]
private theorem tot_241 : Nat.totient 241 = 240 := by
  calc
    Nat.totient 241 = Nat.totient (241*1) := by rw [show (241*1 : ℕ) = 241 by decide]
    _ = (241-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 241) (by decide : ¬ 241 ∣ 1)
    _ = 240 := by rw [tot_1]
private theorem tot_242 : Nat.totient 242 = 110 := by
  calc
    Nat.totient 242 = Nat.totient (2*121) := by rw [show (2*121 : ℕ) = 242 by decide]
    _ = (2-1) * Nat.totient 121 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 121)
    _ = 110 := by rw [tot_121]
private theorem tot_243 : Nat.totient 243 = 162 := by
  calc
    Nat.totient 243 = Nat.totient (3*81) := by rw [show (3*81 : ℕ) = 243 by decide]
    _ = 3 * Nat.totient 81 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 81)
    _ = 162 := by rw [tot_81]
private theorem tot_244 : Nat.totient 244 = 120 := by
  calc
    Nat.totient 244 = Nat.totient (2*122) := by rw [show (2*122 : ℕ) = 244 by decide]
    _ = 2 * Nat.totient 122 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 122)
    _ = 120 := by rw [tot_122]
private theorem tot_245 : Nat.totient 245 = 168 := by
  calc
    Nat.totient 245 = Nat.totient (5*49) := by rw [show (5*49 : ℕ) = 245 by decide]
    _ = (5-1) * Nat.totient 49 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 49)
    _ = 168 := by rw [tot_49]
private theorem tot_246 : Nat.totient 246 = 80 := by
  calc
    Nat.totient 246 = Nat.totient (2*123) := by rw [show (2*123 : ℕ) = 246 by decide]
    _ = (2-1) * Nat.totient 123 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 123)
    _ = 80 := by rw [tot_123]
private theorem tot_247 : Nat.totient 247 = 216 := by
  calc
    Nat.totient 247 = Nat.totient (13*19) := by rw [show (13*19 : ℕ) = 247 by decide]
    _ = (13-1) * Nat.totient 19 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 13) (by decide : ¬ 13 ∣ 19)
    _ = 216 := by rw [tot_19]
private theorem tot_248 : Nat.totient 248 = 120 := by
  calc
    Nat.totient 248 = Nat.totient (2*124) := by rw [show (2*124 : ℕ) = 248 by decide]
    _ = 2 * Nat.totient 124 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 124)
    _ = 120 := by rw [tot_124]
private theorem tot_249 : Nat.totient 249 = 164 := by
  calc
    Nat.totient 249 = Nat.totient (3*83) := by rw [show (3*83 : ℕ) = 249 by decide]
    _ = (3-1) * Nat.totient 83 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 83)
    _ = 164 := by rw [tot_83]
private theorem tot_250 : Nat.totient 250 = 100 := by
  calc
    Nat.totient 250 = Nat.totient (2*125) := by rw [show (2*125 : ℕ) = 250 by decide]
    _ = (2-1) * Nat.totient 125 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 125)
    _ = 100 := by rw [tot_125]
private theorem tot_251 : Nat.totient 251 = 250 := by
  calc
    Nat.totient 251 = Nat.totient (251*1) := by rw [show (251*1 : ℕ) = 251 by decide]
    _ = (251-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 251) (by decide : ¬ 251 ∣ 1)
    _ = 250 := by rw [tot_1]
private theorem tot_252 : Nat.totient 252 = 72 := by
  calc
    Nat.totient 252 = Nat.totient (2*126) := by rw [show (2*126 : ℕ) = 252 by decide]
    _ = 2 * Nat.totient 126 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 126)
    _ = 72 := by rw [tot_126]
private theorem tot_253 : Nat.totient 253 = 220 := by
  calc
    Nat.totient 253 = Nat.totient (11*23) := by rw [show (11*23 : ℕ) = 253 by decide]
    _ = (11-1) * Nat.totient 23 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 11) (by decide : ¬ 11 ∣ 23)
    _ = 220 := by rw [tot_23]
private theorem tot_254 : Nat.totient 254 = 126 := by
  calc
    Nat.totient 254 = Nat.totient (2*127) := by rw [show (2*127 : ℕ) = 254 by decide]
    _ = (2-1) * Nat.totient 127 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 127)
    _ = 126 := by rw [tot_127]
private theorem tot_255 : Nat.totient 255 = 128 := by
  calc
    Nat.totient 255 = Nat.totient (3*85) := by rw [show (3*85 : ℕ) = 255 by decide]
    _ = (3-1) * Nat.totient 85 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 85)
    _ = 128 := by rw [tot_85]
private theorem tot_256 : Nat.totient 256 = 128 := by
  calc
    Nat.totient 256 = Nat.totient (2*128) := by rw [show (2*128 : ℕ) = 256 by decide]
    _ = 2 * Nat.totient 128 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 128)
    _ = 128 := by rw [tot_128]
private theorem tot_257 : Nat.totient 257 = 256 := by
  calc
    Nat.totient 257 = Nat.totient (257*1) := by rw [show (257*1 : ℕ) = 257 by decide]
    _ = (257-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 257) (by decide : ¬ 257 ∣ 1)
    _ = 256 := by rw [tot_1]
private theorem tot_258 : Nat.totient 258 = 84 := by
  calc
    Nat.totient 258 = Nat.totient (2*129) := by rw [show (2*129 : ℕ) = 258 by decide]
    _ = (2-1) * Nat.totient 129 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 129)
    _ = 84 := by rw [tot_129]
private theorem tot_259 : Nat.totient 259 = 216 := by
  calc
    Nat.totient 259 = Nat.totient (7*37) := by rw [show (7*37 : ℕ) = 259 by decide]
    _ = (7-1) * Nat.totient 37 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) (by decide : ¬ 7 ∣ 37)
    _ = 216 := by rw [tot_37]
private theorem tot_260 : Nat.totient 260 = 96 := by
  calc
    Nat.totient 260 = Nat.totient (2*130) := by rw [show (2*130 : ℕ) = 260 by decide]
    _ = 2 * Nat.totient 130 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 130)
    _ = 96 := by rw [tot_130]
private theorem tot_261 : Nat.totient 261 = 168 := by
  calc
    Nat.totient 261 = Nat.totient (3*87) := by rw [show (3*87 : ℕ) = 261 by decide]
    _ = 3 * Nat.totient 87 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 87)
    _ = 168 := by rw [tot_87]
private theorem tot_262 : Nat.totient 262 = 130 := by
  calc
    Nat.totient 262 = Nat.totient (2*131) := by rw [show (2*131 : ℕ) = 262 by decide]
    _ = (2-1) * Nat.totient 131 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 131)
    _ = 130 := by rw [tot_131]
private theorem tot_263 : Nat.totient 263 = 262 := by
  calc
    Nat.totient 263 = Nat.totient (263*1) := by rw [show (263*1 : ℕ) = 263 by decide]
    _ = (263-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 263) (by decide : ¬ 263 ∣ 1)
    _ = 262 := by rw [tot_1]
private theorem tot_264 : Nat.totient 264 = 80 := by
  calc
    Nat.totient 264 = Nat.totient (2*132) := by rw [show (2*132 : ℕ) = 264 by decide]
    _ = 2 * Nat.totient 132 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 132)
    _ = 80 := by rw [tot_132]
private theorem tot_265 : Nat.totient 265 = 208 := by
  calc
    Nat.totient 265 = Nat.totient (5*53) := by rw [show (5*53 : ℕ) = 265 by decide]
    _ = (5-1) * Nat.totient 53 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 53)
    _ = 208 := by rw [tot_53]
private theorem tot_266 : Nat.totient 266 = 108 := by
  calc
    Nat.totient 266 = Nat.totient (2*133) := by rw [show (2*133 : ℕ) = 266 by decide]
    _ = (2-1) * Nat.totient 133 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 133)
    _ = 108 := by rw [tot_133]
private theorem tot_267 : Nat.totient 267 = 176 := by
  calc
    Nat.totient 267 = Nat.totient (3*89) := by rw [show (3*89 : ℕ) = 267 by decide]
    _ = (3-1) * Nat.totient 89 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 89)
    _ = 176 := by rw [tot_89]
private theorem tot_268 : Nat.totient 268 = 132 := by
  calc
    Nat.totient 268 = Nat.totient (2*134) := by rw [show (2*134 : ℕ) = 268 by decide]
    _ = 2 * Nat.totient 134 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 134)
    _ = 132 := by rw [tot_134]
private theorem tot_269 : Nat.totient 269 = 268 := by
  calc
    Nat.totient 269 = Nat.totient (269*1) := by rw [show (269*1 : ℕ) = 269 by decide]
    _ = (269-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 269) (by decide : ¬ 269 ∣ 1)
    _ = 268 := by rw [tot_1]
private theorem tot_270 : Nat.totient 270 = 72 := by
  calc
    Nat.totient 270 = Nat.totient (2*135) := by rw [show (2*135 : ℕ) = 270 by decide]
    _ = (2-1) * Nat.totient 135 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 135)
    _ = 72 := by rw [tot_135]
private theorem tot_271 : Nat.totient 271 = 270 := by
  calc
    Nat.totient 271 = Nat.totient (271*1) := by rw [show (271*1 : ℕ) = 271 by decide]
    _ = (271-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 271) (by decide : ¬ 271 ∣ 1)
    _ = 270 := by rw [tot_1]
private theorem tot_272 : Nat.totient 272 = 128 := by
  calc
    Nat.totient 272 = Nat.totient (2*136) := by rw [show (2*136 : ℕ) = 272 by decide]
    _ = 2 * Nat.totient 136 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 136)
    _ = 128 := by rw [tot_136]
private theorem tot_273 : Nat.totient 273 = 144 := by
  calc
    Nat.totient 273 = Nat.totient (3*91) := by rw [show (3*91 : ℕ) = 273 by decide]
    _ = (3-1) * Nat.totient 91 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 91)
    _ = 144 := by rw [tot_91]
private theorem tot_274 : Nat.totient 274 = 136 := by
  calc
    Nat.totient 274 = Nat.totient (2*137) := by rw [show (2*137 : ℕ) = 274 by decide]
    _ = (2-1) * Nat.totient 137 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 137)
    _ = 136 := by rw [tot_137]
private theorem tot_275 : Nat.totient 275 = 200 := by
  calc
    Nat.totient 275 = Nat.totient (5*55) := by rw [show (5*55 : ℕ) = 275 by decide]
    _ = 5 * Nat.totient 55 := Nat.totient_mul_of_dvd (by decide : 5 ∣ 55)
    _ = 200 := by rw [tot_55]
private theorem tot_276 : Nat.totient 276 = 88 := by
  calc
    Nat.totient 276 = Nat.totient (2*138) := by rw [show (2*138 : ℕ) = 276 by decide]
    _ = 2 * Nat.totient 138 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 138)
    _ = 88 := by rw [tot_138]
private theorem tot_277 : Nat.totient 277 = 276 := by
  calc
    Nat.totient 277 = Nat.totient (277*1) := by rw [show (277*1 : ℕ) = 277 by decide]
    _ = (277-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 277) (by decide : ¬ 277 ∣ 1)
    _ = 276 := by rw [tot_1]
private theorem tot_278 : Nat.totient 278 = 138 := by
  calc
    Nat.totient 278 = Nat.totient (2*139) := by rw [show (2*139 : ℕ) = 278 by decide]
    _ = (2-1) * Nat.totient 139 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 139)
    _ = 138 := by rw [tot_139]
private theorem tot_279 : Nat.totient 279 = 180 := by
  calc
    Nat.totient 279 = Nat.totient (3*93) := by rw [show (3*93 : ℕ) = 279 by decide]
    _ = 3 * Nat.totient 93 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 93)
    _ = 180 := by rw [tot_93]
private theorem tot_280 : Nat.totient 280 = 96 := by
  calc
    Nat.totient 280 = Nat.totient (2*140) := by rw [show (2*140 : ℕ) = 280 by decide]
    _ = 2 * Nat.totient 140 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 140)
    _ = 96 := by rw [tot_140]
private theorem tot_281 : Nat.totient 281 = 280 := by
  calc
    Nat.totient 281 = Nat.totient (281*1) := by rw [show (281*1 : ℕ) = 281 by decide]
    _ = (281-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 281) (by decide : ¬ 281 ∣ 1)
    _ = 280 := by rw [tot_1]
private theorem tot_282 : Nat.totient 282 = 92 := by
  calc
    Nat.totient 282 = Nat.totient (2*141) := by rw [show (2*141 : ℕ) = 282 by decide]
    _ = (2-1) * Nat.totient 141 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 141)
    _ = 92 := by rw [tot_141]
private theorem tot_283 : Nat.totient 283 = 282 := by
  calc
    Nat.totient 283 = Nat.totient (283*1) := by rw [show (283*1 : ℕ) = 283 by decide]
    _ = (283-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 283) (by decide : ¬ 283 ∣ 1)
    _ = 282 := by rw [tot_1]
private theorem tot_284 : Nat.totient 284 = 140 := by
  calc
    Nat.totient 284 = Nat.totient (2*142) := by rw [show (2*142 : ℕ) = 284 by decide]
    _ = 2 * Nat.totient 142 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 142)
    _ = 140 := by rw [tot_142]
private theorem tot_285 : Nat.totient 285 = 144 := by
  calc
    Nat.totient 285 = Nat.totient (3*95) := by rw [show (3*95 : ℕ) = 285 by decide]
    _ = (3-1) * Nat.totient 95 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 95)
    _ = 144 := by rw [tot_95]
private theorem tot_286 : Nat.totient 286 = 120 := by
  calc
    Nat.totient 286 = Nat.totient (2*143) := by rw [show (2*143 : ℕ) = 286 by decide]
    _ = (2-1) * Nat.totient 143 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 143)
    _ = 120 := by rw [tot_143]
private theorem tot_287 : Nat.totient 287 = 240 := by
  calc
    Nat.totient 287 = Nat.totient (7*41) := by rw [show (7*41 : ℕ) = 287 by decide]
    _ = (7-1) * Nat.totient 41 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) (by decide : ¬ 7 ∣ 41)
    _ = 240 := by rw [tot_41]
private theorem tot_288 : Nat.totient 288 = 96 := by
  calc
    Nat.totient 288 = Nat.totient (2*144) := by rw [show (2*144 : ℕ) = 288 by decide]
    _ = 2 * Nat.totient 144 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 144)
    _ = 96 := by rw [tot_144]
private theorem tot_289 : Nat.totient 289 = 272 := by
  calc
    Nat.totient 289 = Nat.totient (17*17) := by rw [show (17*17 : ℕ) = 289 by decide]
    _ = 17 * Nat.totient 17 := Nat.totient_mul_of_dvd (by decide : 17 ∣ 17)
    _ = 272 := by rw [tot_17]
private theorem tot_290 : Nat.totient 290 = 112 := by
  calc
    Nat.totient 290 = Nat.totient (2*145) := by rw [show (2*145 : ℕ) = 290 by decide]
    _ = (2-1) * Nat.totient 145 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 145)
    _ = 112 := by rw [tot_145]
private theorem tot_291 : Nat.totient 291 = 192 := by
  calc
    Nat.totient 291 = Nat.totient (3*97) := by rw [show (3*97 : ℕ) = 291 by decide]
    _ = (3-1) * Nat.totient 97 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 97)
    _ = 192 := by rw [tot_97]
private theorem tot_292 : Nat.totient 292 = 144 := by
  calc
    Nat.totient 292 = Nat.totient (2*146) := by rw [show (2*146 : ℕ) = 292 by decide]
    _ = 2 * Nat.totient 146 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 146)
    _ = 144 := by rw [tot_146]
private theorem tot_293 : Nat.totient 293 = 292 := by
  calc
    Nat.totient 293 = Nat.totient (293*1) := by rw [show (293*1 : ℕ) = 293 by decide]
    _ = (293-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 293) (by decide : ¬ 293 ∣ 1)
    _ = 292 := by rw [tot_1]
private theorem tot_294 : Nat.totient 294 = 84 := by
  calc
    Nat.totient 294 = Nat.totient (2*147) := by rw [show (2*147 : ℕ) = 294 by decide]
    _ = (2-1) * Nat.totient 147 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 147)
    _ = 84 := by rw [tot_147]
private theorem tot_295 : Nat.totient 295 = 232 := by
  calc
    Nat.totient 295 = Nat.totient (5*59) := by rw [show (5*59 : ℕ) = 295 by decide]
    _ = (5-1) * Nat.totient 59 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 59)
    _ = 232 := by rw [tot_59]
private theorem tot_296 : Nat.totient 296 = 144 := by
  calc
    Nat.totient 296 = Nat.totient (2*148) := by rw [show (2*148 : ℕ) = 296 by decide]
    _ = 2 * Nat.totient 148 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 148)
    _ = 144 := by rw [tot_148]
private theorem tot_297 : Nat.totient 297 = 180 := by
  calc
    Nat.totient 297 = Nat.totient (3*99) := by rw [show (3*99 : ℕ) = 297 by decide]
    _ = 3 * Nat.totient 99 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 99)
    _ = 180 := by rw [tot_99]
private theorem tot_298 : Nat.totient 298 = 148 := by
  calc
    Nat.totient 298 = Nat.totient (2*149) := by rw [show (2*149 : ℕ) = 298 by decide]
    _ = (2-1) * Nat.totient 149 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 149)
    _ = 148 := by rw [tot_149]
private theorem tot_299 : Nat.totient 299 = 264 := by
  calc
    Nat.totient 299 = Nat.totient (13*23) := by rw [show (13*23 : ℕ) = 299 by decide]
    _ = (13-1) * Nat.totient 23 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 13) (by decide : ¬ 13 ∣ 23)
    _ = 264 := by rw [tot_23]
private theorem tot_300 : Nat.totient 300 = 80 := by
  calc
    Nat.totient 300 = Nat.totient (2*150) := by rw [show (2*150 : ℕ) = 300 by decide]
    _ = 2 * Nat.totient 150 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 150)
    _ = 80 := by rw [tot_150]
private theorem tot_301 : Nat.totient 301 = 252 := by
  calc
    Nat.totient 301 = Nat.totient (7*43) := by rw [show (7*43 : ℕ) = 301 by decide]
    _ = (7-1) * Nat.totient 43 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) (by decide : ¬ 7 ∣ 43)
    _ = 252 := by rw [tot_43]
private theorem tot_302 : Nat.totient 302 = 150 := by
  calc
    Nat.totient 302 = Nat.totient (2*151) := by rw [show (2*151 : ℕ) = 302 by decide]
    _ = (2-1) * Nat.totient 151 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 151)
    _ = 150 := by rw [tot_151]
private theorem tot_303 : Nat.totient 303 = 200 := by
  calc
    Nat.totient 303 = Nat.totient (3*101) := by rw [show (3*101 : ℕ) = 303 by decide]
    _ = (3-1) * Nat.totient 101 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 101)
    _ = 200 := by rw [tot_101]
private theorem tot_304 : Nat.totient 304 = 144 := by
  calc
    Nat.totient 304 = Nat.totient (2*152) := by rw [show (2*152 : ℕ) = 304 by decide]
    _ = 2 * Nat.totient 152 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 152)
    _ = 144 := by rw [tot_152]
private theorem tot_305 : Nat.totient 305 = 240 := by
  calc
    Nat.totient 305 = Nat.totient (5*61) := by rw [show (5*61 : ℕ) = 305 by decide]
    _ = (5-1) * Nat.totient 61 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 61)
    _ = 240 := by rw [tot_61]
private theorem tot_306 : Nat.totient 306 = 96 := by
  calc
    Nat.totient 306 = Nat.totient (2*153) := by rw [show (2*153 : ℕ) = 306 by decide]
    _ = (2-1) * Nat.totient 153 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 153)
    _ = 96 := by rw [tot_153]
private theorem tot_307 : Nat.totient 307 = 306 := by
  calc
    Nat.totient 307 = Nat.totient (307*1) := by rw [show (307*1 : ℕ) = 307 by decide]
    _ = (307-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 307) (by decide : ¬ 307 ∣ 1)
    _ = 306 := by rw [tot_1]
private theorem tot_308 : Nat.totient 308 = 120 := by
  calc
    Nat.totient 308 = Nat.totient (2*154) := by rw [show (2*154 : ℕ) = 308 by decide]
    _ = 2 * Nat.totient 154 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 154)
    _ = 120 := by rw [tot_154]
private theorem tot_309 : Nat.totient 309 = 204 := by
  calc
    Nat.totient 309 = Nat.totient (3*103) := by rw [show (3*103 : ℕ) = 309 by decide]
    _ = (3-1) * Nat.totient 103 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 103)
    _ = 204 := by rw [tot_103]
private theorem tot_310 : Nat.totient 310 = 120 := by
  calc
    Nat.totient 310 = Nat.totient (2*155) := by rw [show (2*155 : ℕ) = 310 by decide]
    _ = (2-1) * Nat.totient 155 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 155)
    _ = 120 := by rw [tot_155]
private theorem tot_311 : Nat.totient 311 = 310 := by
  calc
    Nat.totient 311 = Nat.totient (311*1) := by rw [show (311*1 : ℕ) = 311 by decide]
    _ = (311-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 311) (by decide : ¬ 311 ∣ 1)
    _ = 310 := by rw [tot_1]
private theorem tot_312 : Nat.totient 312 = 96 := by
  calc
    Nat.totient 312 = Nat.totient (2*156) := by rw [show (2*156 : ℕ) = 312 by decide]
    _ = 2 * Nat.totient 156 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 156)
    _ = 96 := by rw [tot_156]
private theorem tot_313 : Nat.totient 313 = 312 := by
  calc
    Nat.totient 313 = Nat.totient (313*1) := by rw [show (313*1 : ℕ) = 313 by decide]
    _ = (313-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 313) (by decide : ¬ 313 ∣ 1)
    _ = 312 := by rw [tot_1]
private theorem tot_314 : Nat.totient 314 = 156 := by
  calc
    Nat.totient 314 = Nat.totient (2*157) := by rw [show (2*157 : ℕ) = 314 by decide]
    _ = (2-1) * Nat.totient 157 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 157)
    _ = 156 := by rw [tot_157]
private theorem tot_315 : Nat.totient 315 = 144 := by
  calc
    Nat.totient 315 = Nat.totient (3*105) := by rw [show (3*105 : ℕ) = 315 by decide]
    _ = 3 * Nat.totient 105 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 105)
    _ = 144 := by rw [tot_105]
private theorem tot_316 : Nat.totient 316 = 156 := by
  calc
    Nat.totient 316 = Nat.totient (2*158) := by rw [show (2*158 : ℕ) = 316 by decide]
    _ = 2 * Nat.totient 158 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 158)
    _ = 156 := by rw [tot_158]
private theorem tot_317 : Nat.totient 317 = 316 := by
  calc
    Nat.totient 317 = Nat.totient (317*1) := by rw [show (317*1 : ℕ) = 317 by decide]
    _ = (317-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 317) (by decide : ¬ 317 ∣ 1)
    _ = 316 := by rw [tot_1]
private theorem tot_318 : Nat.totient 318 = 104 := by
  calc
    Nat.totient 318 = Nat.totient (2*159) := by rw [show (2*159 : ℕ) = 318 by decide]
    _ = (2-1) * Nat.totient 159 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 159)
    _ = 104 := by rw [tot_159]
private theorem tot_319 : Nat.totient 319 = 280 := by
  calc
    Nat.totient 319 = Nat.totient (11*29) := by rw [show (11*29 : ℕ) = 319 by decide]
    _ = (11-1) * Nat.totient 29 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 11) (by decide : ¬ 11 ∣ 29)
    _ = 280 := by rw [tot_29]
private theorem tot_320 : Nat.totient 320 = 128 := by
  calc
    Nat.totient 320 = Nat.totient (2*160) := by rw [show (2*160 : ℕ) = 320 by decide]
    _ = 2 * Nat.totient 160 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 160)
    _ = 128 := by rw [tot_160]
private theorem tot_321 : Nat.totient 321 = 212 := by
  calc
    Nat.totient 321 = Nat.totient (3*107) := by rw [show (3*107 : ℕ) = 321 by decide]
    _ = (3-1) * Nat.totient 107 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 107)
    _ = 212 := by rw [tot_107]
private theorem tot_322 : Nat.totient 322 = 132 := by
  calc
    Nat.totient 322 = Nat.totient (2*161) := by rw [show (2*161 : ℕ) = 322 by decide]
    _ = (2-1) * Nat.totient 161 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 161)
    _ = 132 := by rw [tot_161]
private theorem tot_323 : Nat.totient 323 = 288 := by
  calc
    Nat.totient 323 = Nat.totient (17*19) := by rw [show (17*19 : ℕ) = 323 by decide]
    _ = (17-1) * Nat.totient 19 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 17) (by decide : ¬ 17 ∣ 19)
    _ = 288 := by rw [tot_19]
private theorem tot_324 : Nat.totient 324 = 108 := by
  calc
    Nat.totient 324 = Nat.totient (2*162) := by rw [show (2*162 : ℕ) = 324 by decide]
    _ = 2 * Nat.totient 162 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 162)
    _ = 108 := by rw [tot_162]
private theorem tot_325 : Nat.totient 325 = 240 := by
  calc
    Nat.totient 325 = Nat.totient (5*65) := by rw [show (5*65 : ℕ) = 325 by decide]
    _ = 5 * Nat.totient 65 := Nat.totient_mul_of_dvd (by decide : 5 ∣ 65)
    _ = 240 := by rw [tot_65]
private theorem tot_326 : Nat.totient 326 = 162 := by
  calc
    Nat.totient 326 = Nat.totient (2*163) := by rw [show (2*163 : ℕ) = 326 by decide]
    _ = (2-1) * Nat.totient 163 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 163)
    _ = 162 := by rw [tot_163]
private theorem tot_327 : Nat.totient 327 = 216 := by
  calc
    Nat.totient 327 = Nat.totient (3*109) := by rw [show (3*109 : ℕ) = 327 by decide]
    _ = (3-1) * Nat.totient 109 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 109)
    _ = 216 := by rw [tot_109]
private theorem tot_328 : Nat.totient 328 = 160 := by
  calc
    Nat.totient 328 = Nat.totient (2*164) := by rw [show (2*164 : ℕ) = 328 by decide]
    _ = 2 * Nat.totient 164 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 164)
    _ = 160 := by rw [tot_164]
private theorem tot_329 : Nat.totient 329 = 276 := by
  calc
    Nat.totient 329 = Nat.totient (7*47) := by rw [show (7*47 : ℕ) = 329 by decide]
    _ = (7-1) * Nat.totient 47 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) (by decide : ¬ 7 ∣ 47)
    _ = 276 := by rw [tot_47]
private theorem tot_330 : Nat.totient 330 = 80 := by
  calc
    Nat.totient 330 = Nat.totient (2*165) := by rw [show (2*165 : ℕ) = 330 by decide]
    _ = (2-1) * Nat.totient 165 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 165)
    _ = 80 := by rw [tot_165]
private theorem tot_331 : Nat.totient 331 = 330 := by
  calc
    Nat.totient 331 = Nat.totient (331*1) := by rw [show (331*1 : ℕ) = 331 by decide]
    _ = (331-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 331) (by decide : ¬ 331 ∣ 1)
    _ = 330 := by rw [tot_1]
private theorem tot_332 : Nat.totient 332 = 164 := by
  calc
    Nat.totient 332 = Nat.totient (2*166) := by rw [show (2*166 : ℕ) = 332 by decide]
    _ = 2 * Nat.totient 166 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 166)
    _ = 164 := by rw [tot_166]
private theorem tot_333 : Nat.totient 333 = 216 := by
  calc
    Nat.totient 333 = Nat.totient (3*111) := by rw [show (3*111 : ℕ) = 333 by decide]
    _ = 3 * Nat.totient 111 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 111)
    _ = 216 := by rw [tot_111]
private theorem tot_334 : Nat.totient 334 = 166 := by
  calc
    Nat.totient 334 = Nat.totient (2*167) := by rw [show (2*167 : ℕ) = 334 by decide]
    _ = (2-1) * Nat.totient 167 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 167)
    _ = 166 := by rw [tot_167]
private theorem tot_335 : Nat.totient 335 = 264 := by
  calc
    Nat.totient 335 = Nat.totient (5*67) := by rw [show (5*67 : ℕ) = 335 by decide]
    _ = (5-1) * Nat.totient 67 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 67)
    _ = 264 := by rw [tot_67]
private theorem tot_336 : Nat.totient 336 = 96 := by
  calc
    Nat.totient 336 = Nat.totient (2*168) := by rw [show (2*168 : ℕ) = 336 by decide]
    _ = 2 * Nat.totient 168 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 168)
    _ = 96 := by rw [tot_168]
private theorem tot_337 : Nat.totient 337 = 336 := by
  calc
    Nat.totient 337 = Nat.totient (337*1) := by rw [show (337*1 : ℕ) = 337 by decide]
    _ = (337-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 337) (by decide : ¬ 337 ∣ 1)
    _ = 336 := by rw [tot_1]
private theorem tot_338 : Nat.totient 338 = 156 := by
  calc
    Nat.totient 338 = Nat.totient (2*169) := by rw [show (2*169 : ℕ) = 338 by decide]
    _ = (2-1) * Nat.totient 169 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 169)
    _ = 156 := by rw [tot_169]
private theorem tot_339 : Nat.totient 339 = 224 := by
  calc
    Nat.totient 339 = Nat.totient (3*113) := by rw [show (3*113 : ℕ) = 339 by decide]
    _ = (3-1) * Nat.totient 113 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 113)
    _ = 224 := by rw [tot_113]
private theorem tot_340 : Nat.totient 340 = 128 := by
  calc
    Nat.totient 340 = Nat.totient (2*170) := by rw [show (2*170 : ℕ) = 340 by decide]
    _ = 2 * Nat.totient 170 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 170)
    _ = 128 := by rw [tot_170]
private theorem tot_341 : Nat.totient 341 = 300 := by
  calc
    Nat.totient 341 = Nat.totient (11*31) := by rw [show (11*31 : ℕ) = 341 by decide]
    _ = (11-1) * Nat.totient 31 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 11) (by decide : ¬ 11 ∣ 31)
    _ = 300 := by rw [tot_31]
private theorem tot_342 : Nat.totient 342 = 108 := by
  calc
    Nat.totient 342 = Nat.totient (2*171) := by rw [show (2*171 : ℕ) = 342 by decide]
    _ = (2-1) * Nat.totient 171 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 171)
    _ = 108 := by rw [tot_171]
private theorem tot_343 : Nat.totient 343 = 294 := by
  calc
    Nat.totient 343 = Nat.totient (7*49) := by rw [show (7*49 : ℕ) = 343 by decide]
    _ = 7 * Nat.totient 49 := Nat.totient_mul_of_dvd (by decide : 7 ∣ 49)
    _ = 294 := by rw [tot_49]
private theorem tot_344 : Nat.totient 344 = 168 := by
  calc
    Nat.totient 344 = Nat.totient (2*172) := by rw [show (2*172 : ℕ) = 344 by decide]
    _ = 2 * Nat.totient 172 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 172)
    _ = 168 := by rw [tot_172]
private theorem tot_345 : Nat.totient 345 = 176 := by
  calc
    Nat.totient 345 = Nat.totient (3*115) := by rw [show (3*115 : ℕ) = 345 by decide]
    _ = (3-1) * Nat.totient 115 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 115)
    _ = 176 := by rw [tot_115]
private theorem tot_346 : Nat.totient 346 = 172 := by
  calc
    Nat.totient 346 = Nat.totient (2*173) := by rw [show (2*173 : ℕ) = 346 by decide]
    _ = (2-1) * Nat.totient 173 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 173)
    _ = 172 := by rw [tot_173]
private theorem tot_347 : Nat.totient 347 = 346 := by
  calc
    Nat.totient 347 = Nat.totient (347*1) := by rw [show (347*1 : ℕ) = 347 by decide]
    _ = (347-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 347) (by decide : ¬ 347 ∣ 1)
    _ = 346 := by rw [tot_1]
private theorem tot_348 : Nat.totient 348 = 112 := by
  calc
    Nat.totient 348 = Nat.totient (2*174) := by rw [show (2*174 : ℕ) = 348 by decide]
    _ = 2 * Nat.totient 174 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 174)
    _ = 112 := by rw [tot_174]
private theorem tot_349 : Nat.totient 349 = 348 := by
  calc
    Nat.totient 349 = Nat.totient (349*1) := by rw [show (349*1 : ℕ) = 349 by decide]
    _ = (349-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 349) (by decide : ¬ 349 ∣ 1)
    _ = 348 := by rw [tot_1]
private theorem tot_350 : Nat.totient 350 = 120 := by
  calc
    Nat.totient 350 = Nat.totient (2*175) := by rw [show (2*175 : ℕ) = 350 by decide]
    _ = (2-1) * Nat.totient 175 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 175)
    _ = 120 := by rw [tot_175]
private theorem tot_351 : Nat.totient 351 = 216 := by
  calc
    Nat.totient 351 = Nat.totient (3*117) := by rw [show (3*117 : ℕ) = 351 by decide]
    _ = 3 * Nat.totient 117 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 117)
    _ = 216 := by rw [tot_117]
private theorem tot_352 : Nat.totient 352 = 160 := by
  calc
    Nat.totient 352 = Nat.totient (2*176) := by rw [show (2*176 : ℕ) = 352 by decide]
    _ = 2 * Nat.totient 176 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 176)
    _ = 160 := by rw [tot_176]
private theorem tot_353 : Nat.totient 353 = 352 := by
  calc
    Nat.totient 353 = Nat.totient (353*1) := by rw [show (353*1 : ℕ) = 353 by decide]
    _ = (353-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 353) (by decide : ¬ 353 ∣ 1)
    _ = 352 := by rw [tot_1]
private theorem tot_354 : Nat.totient 354 = 116 := by
  calc
    Nat.totient 354 = Nat.totient (2*177) := by rw [show (2*177 : ℕ) = 354 by decide]
    _ = (2-1) * Nat.totient 177 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 177)
    _ = 116 := by rw [tot_177]
private theorem tot_355 : Nat.totient 355 = 280 := by
  calc
    Nat.totient 355 = Nat.totient (5*71) := by rw [show (5*71 : ℕ) = 355 by decide]
    _ = (5-1) * Nat.totient 71 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 71)
    _ = 280 := by rw [tot_71]
private theorem tot_356 : Nat.totient 356 = 176 := by
  calc
    Nat.totient 356 = Nat.totient (2*178) := by rw [show (2*178 : ℕ) = 356 by decide]
    _ = 2 * Nat.totient 178 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 178)
    _ = 176 := by rw [tot_178]
private theorem tot_357 : Nat.totient 357 = 192 := by
  calc
    Nat.totient 357 = Nat.totient (3*119) := by rw [show (3*119 : ℕ) = 357 by decide]
    _ = (3-1) * Nat.totient 119 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 119)
    _ = 192 := by rw [tot_119]
private theorem tot_358 : Nat.totient 358 = 178 := by
  calc
    Nat.totient 358 = Nat.totient (2*179) := by rw [show (2*179 : ℕ) = 358 by decide]
    _ = (2-1) * Nat.totient 179 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 179)
    _ = 178 := by rw [tot_179]
private theorem tot_359 : Nat.totient 359 = 358 := by
  calc
    Nat.totient 359 = Nat.totient (359*1) := by rw [show (359*1 : ℕ) = 359 by decide]
    _ = (359-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 359) (by decide : ¬ 359 ∣ 1)
    _ = 358 := by rw [tot_1]
private theorem tot_360 : Nat.totient 360 = 96 := by
  calc
    Nat.totient 360 = Nat.totient (2*180) := by rw [show (2*180 : ℕ) = 360 by decide]
    _ = 2 * Nat.totient 180 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 180)
    _ = 96 := by rw [tot_180]
private theorem tot_361 : Nat.totient 361 = 342 := by
  calc
    Nat.totient 361 = Nat.totient (19*19) := by rw [show (19*19 : ℕ) = 361 by decide]
    _ = 19 * Nat.totient 19 := Nat.totient_mul_of_dvd (by decide : 19 ∣ 19)
    _ = 342 := by rw [tot_19]
private theorem tot_362 : Nat.totient 362 = 180 := by
  calc
    Nat.totient 362 = Nat.totient (2*181) := by rw [show (2*181 : ℕ) = 362 by decide]
    _ = (2-1) * Nat.totient 181 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 181)
    _ = 180 := by rw [tot_181]
private theorem tot_363 : Nat.totient 363 = 220 := by
  calc
    Nat.totient 363 = Nat.totient (3*121) := by rw [show (3*121 : ℕ) = 363 by decide]
    _ = (3-1) * Nat.totient 121 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 121)
    _ = 220 := by rw [tot_121]
private theorem tot_364 : Nat.totient 364 = 144 := by
  calc
    Nat.totient 364 = Nat.totient (2*182) := by rw [show (2*182 : ℕ) = 364 by decide]
    _ = 2 * Nat.totient 182 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 182)
    _ = 144 := by rw [tot_182]
private theorem tot_365 : Nat.totient 365 = 288 := by
  calc
    Nat.totient 365 = Nat.totient (5*73) := by rw [show (5*73 : ℕ) = 365 by decide]
    _ = (5-1) * Nat.totient 73 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 73)
    _ = 288 := by rw [tot_73]
private theorem tot_366 : Nat.totient 366 = 120 := by
  calc
    Nat.totient 366 = Nat.totient (2*183) := by rw [show (2*183 : ℕ) = 366 by decide]
    _ = (2-1) * Nat.totient 183 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 183)
    _ = 120 := by rw [tot_183]
private theorem tot_367 : Nat.totient 367 = 366 := by
  calc
    Nat.totient 367 = Nat.totient (367*1) := by rw [show (367*1 : ℕ) = 367 by decide]
    _ = (367-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 367) (by decide : ¬ 367 ∣ 1)
    _ = 366 := by rw [tot_1]
private theorem tot_368 : Nat.totient 368 = 176 := by
  calc
    Nat.totient 368 = Nat.totient (2*184) := by rw [show (2*184 : ℕ) = 368 by decide]
    _ = 2 * Nat.totient 184 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 184)
    _ = 176 := by rw [tot_184]
private theorem tot_369 : Nat.totient 369 = 240 := by
  calc
    Nat.totient 369 = Nat.totient (3*123) := by rw [show (3*123 : ℕ) = 369 by decide]
    _ = 3 * Nat.totient 123 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 123)
    _ = 240 := by rw [tot_123]
private theorem tot_370 : Nat.totient 370 = 144 := by
  calc
    Nat.totient 370 = Nat.totient (2*185) := by rw [show (2*185 : ℕ) = 370 by decide]
    _ = (2-1) * Nat.totient 185 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 185)
    _ = 144 := by rw [tot_185]
private theorem tot_371 : Nat.totient 371 = 312 := by
  calc
    Nat.totient 371 = Nat.totient (7*53) := by rw [show (7*53 : ℕ) = 371 by decide]
    _ = (7-1) * Nat.totient 53 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) (by decide : ¬ 7 ∣ 53)
    _ = 312 := by rw [tot_53]
private theorem tot_372 : Nat.totient 372 = 120 := by
  calc
    Nat.totient 372 = Nat.totient (2*186) := by rw [show (2*186 : ℕ) = 372 by decide]
    _ = 2 * Nat.totient 186 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 186)
    _ = 120 := by rw [tot_186]
private theorem tot_373 : Nat.totient 373 = 372 := by
  calc
    Nat.totient 373 = Nat.totient (373*1) := by rw [show (373*1 : ℕ) = 373 by decide]
    _ = (373-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 373) (by decide : ¬ 373 ∣ 1)
    _ = 372 := by rw [tot_1]
private theorem tot_374 : Nat.totient 374 = 160 := by
  calc
    Nat.totient 374 = Nat.totient (2*187) := by rw [show (2*187 : ℕ) = 374 by decide]
    _ = (2-1) * Nat.totient 187 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 187)
    _ = 160 := by rw [tot_187]
private theorem tot_375 : Nat.totient 375 = 200 := by
  calc
    Nat.totient 375 = Nat.totient (3*125) := by rw [show (3*125 : ℕ) = 375 by decide]
    _ = (3-1) * Nat.totient 125 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 125)
    _ = 200 := by rw [tot_125]
private theorem tot_376 : Nat.totient 376 = 184 := by
  calc
    Nat.totient 376 = Nat.totient (2*188) := by rw [show (2*188 : ℕ) = 376 by decide]
    _ = 2 * Nat.totient 188 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 188)
    _ = 184 := by rw [tot_188]
private theorem tot_377 : Nat.totient 377 = 336 := by
  calc
    Nat.totient 377 = Nat.totient (13*29) := by rw [show (13*29 : ℕ) = 377 by decide]
    _ = (13-1) * Nat.totient 29 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 13) (by decide : ¬ 13 ∣ 29)
    _ = 336 := by rw [tot_29]
private theorem tot_378 : Nat.totient 378 = 108 := by
  calc
    Nat.totient 378 = Nat.totient (2*189) := by rw [show (2*189 : ℕ) = 378 by decide]
    _ = (2-1) * Nat.totient 189 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 189)
    _ = 108 := by rw [tot_189]
private theorem tot_379 : Nat.totient 379 = 378 := by
  calc
    Nat.totient 379 = Nat.totient (379*1) := by rw [show (379*1 : ℕ) = 379 by decide]
    _ = (379-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 379) (by decide : ¬ 379 ∣ 1)
    _ = 378 := by rw [tot_1]
private theorem tot_380 : Nat.totient 380 = 144 := by
  calc
    Nat.totient 380 = Nat.totient (2*190) := by rw [show (2*190 : ℕ) = 380 by decide]
    _ = 2 * Nat.totient 190 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 190)
    _ = 144 := by rw [tot_190]
private theorem tot_381 : Nat.totient 381 = 252 := by
  calc
    Nat.totient 381 = Nat.totient (3*127) := by rw [show (3*127 : ℕ) = 381 by decide]
    _ = (3-1) * Nat.totient 127 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 127)
    _ = 252 := by rw [tot_127]
private theorem tot_382 : Nat.totient 382 = 190 := by
  calc
    Nat.totient 382 = Nat.totient (2*191) := by rw [show (2*191 : ℕ) = 382 by decide]
    _ = (2-1) * Nat.totient 191 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 191)
    _ = 190 := by rw [tot_191]
private theorem tot_383 : Nat.totient 383 = 382 := by
  calc
    Nat.totient 383 = Nat.totient (383*1) := by rw [show (383*1 : ℕ) = 383 by decide]
    _ = (383-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 383) (by decide : ¬ 383 ∣ 1)
    _ = 382 := by rw [tot_1]
private theorem tot_384 : Nat.totient 384 = 128 := by
  calc
    Nat.totient 384 = Nat.totient (2*192) := by rw [show (2*192 : ℕ) = 384 by decide]
    _ = 2 * Nat.totient 192 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 192)
    _ = 128 := by rw [tot_192]
private theorem tot_385 : Nat.totient 385 = 240 := by
  calc
    Nat.totient 385 = Nat.totient (5*77) := by rw [show (5*77 : ℕ) = 385 by decide]
    _ = (5-1) * Nat.totient 77 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 77)
    _ = 240 := by rw [tot_77]
private theorem tot_386 : Nat.totient 386 = 192 := by
  calc
    Nat.totient 386 = Nat.totient (2*193) := by rw [show (2*193 : ℕ) = 386 by decide]
    _ = (2-1) * Nat.totient 193 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 193)
    _ = 192 := by rw [tot_193]
private theorem tot_387 : Nat.totient 387 = 252 := by
  calc
    Nat.totient 387 = Nat.totient (3*129) := by rw [show (3*129 : ℕ) = 387 by decide]
    _ = 3 * Nat.totient 129 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 129)
    _ = 252 := by rw [tot_129]
private theorem tot_388 : Nat.totient 388 = 192 := by
  calc
    Nat.totient 388 = Nat.totient (2*194) := by rw [show (2*194 : ℕ) = 388 by decide]
    _ = 2 * Nat.totient 194 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 194)
    _ = 192 := by rw [tot_194]
private theorem tot_389 : Nat.totient 389 = 388 := by
  calc
    Nat.totient 389 = Nat.totient (389*1) := by rw [show (389*1 : ℕ) = 389 by decide]
    _ = (389-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 389) (by decide : ¬ 389 ∣ 1)
    _ = 388 := by rw [tot_1]
private theorem tot_390 : Nat.totient 390 = 96 := by
  calc
    Nat.totient 390 = Nat.totient (2*195) := by rw [show (2*195 : ℕ) = 390 by decide]
    _ = (2-1) * Nat.totient 195 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 195)
    _ = 96 := by rw [tot_195]
private theorem tot_391 : Nat.totient 391 = 352 := by
  calc
    Nat.totient 391 = Nat.totient (17*23) := by rw [show (17*23 : ℕ) = 391 by decide]
    _ = (17-1) * Nat.totient 23 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 17) (by decide : ¬ 17 ∣ 23)
    _ = 352 := by rw [tot_23]
private theorem tot_392 : Nat.totient 392 = 168 := by
  calc
    Nat.totient 392 = Nat.totient (2*196) := by rw [show (2*196 : ℕ) = 392 by decide]
    _ = 2 * Nat.totient 196 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 196)
    _ = 168 := by rw [tot_196]
private theorem tot_393 : Nat.totient 393 = 260 := by
  calc
    Nat.totient 393 = Nat.totient (3*131) := by rw [show (3*131 : ℕ) = 393 by decide]
    _ = (3-1) * Nat.totient 131 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 131)
    _ = 260 := by rw [tot_131]
private theorem tot_394 : Nat.totient 394 = 196 := by
  calc
    Nat.totient 394 = Nat.totient (2*197) := by rw [show (2*197 : ℕ) = 394 by decide]
    _ = (2-1) * Nat.totient 197 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 197)
    _ = 196 := by rw [tot_197]
private theorem tot_395 : Nat.totient 395 = 312 := by
  calc
    Nat.totient 395 = Nat.totient (5*79) := by rw [show (5*79 : ℕ) = 395 by decide]
    _ = (5-1) * Nat.totient 79 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 79)
    _ = 312 := by rw [tot_79]
private theorem tot_396 : Nat.totient 396 = 120 := by
  calc
    Nat.totient 396 = Nat.totient (2*198) := by rw [show (2*198 : ℕ) = 396 by decide]
    _ = 2 * Nat.totient 198 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 198)
    _ = 120 := by rw [tot_198]
private theorem tot_397 : Nat.totient 397 = 396 := by
  calc
    Nat.totient 397 = Nat.totient (397*1) := by rw [show (397*1 : ℕ) = 397 by decide]
    _ = (397-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 397) (by decide : ¬ 397 ∣ 1)
    _ = 396 := by rw [tot_1]
private theorem tot_398 : Nat.totient 398 = 198 := by
  calc
    Nat.totient 398 = Nat.totient (2*199) := by rw [show (2*199 : ℕ) = 398 by decide]
    _ = (2-1) * Nat.totient 199 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 199)
    _ = 198 := by rw [tot_199]
private theorem tot_399 : Nat.totient 399 = 216 := by
  calc
    Nat.totient 399 = Nat.totient (3*133) := by rw [show (3*133 : ℕ) = 399 by decide]
    _ = (3-1) * Nat.totient 133 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 133)
    _ = 216 := by rw [tot_133]
private theorem tot_400 : Nat.totient 400 = 160 := by
  calc
    Nat.totient 400 = Nat.totient (2*200) := by rw [show (2*200 : ℕ) = 400 by decide]
    _ = 2 * Nat.totient 200 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 200)
    _ = 160 := by rw [tot_200]
private theorem tot_401 : Nat.totient 401 = 400 := by
  calc
    Nat.totient 401 = Nat.totient (401*1) := by rw [show (401*1 : ℕ) = 401 by decide]
    _ = (401-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 401) (by decide : ¬ 401 ∣ 1)
    _ = 400 := by rw [tot_1]
private theorem tot_402 : Nat.totient 402 = 132 := by
  calc
    Nat.totient 402 = Nat.totient (2*201) := by rw [show (2*201 : ℕ) = 402 by decide]
    _ = (2-1) * Nat.totient 201 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 201)
    _ = 132 := by rw [tot_201]
private theorem tot_403 : Nat.totient 403 = 360 := by
  calc
    Nat.totient 403 = Nat.totient (13*31) := by rw [show (13*31 : ℕ) = 403 by decide]
    _ = (13-1) * Nat.totient 31 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 13) (by decide : ¬ 13 ∣ 31)
    _ = 360 := by rw [tot_31]
private theorem tot_404 : Nat.totient 404 = 200 := by
  calc
    Nat.totient 404 = Nat.totient (2*202) := by rw [show (2*202 : ℕ) = 404 by decide]
    _ = 2 * Nat.totient 202 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 202)
    _ = 200 := by rw [tot_202]
private theorem tot_405 : Nat.totient 405 = 216 := by
  calc
    Nat.totient 405 = Nat.totient (3*135) := by rw [show (3*135 : ℕ) = 405 by decide]
    _ = 3 * Nat.totient 135 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 135)
    _ = 216 := by rw [tot_135]
private theorem tot_406 : Nat.totient 406 = 168 := by
  calc
    Nat.totient 406 = Nat.totient (2*203) := by rw [show (2*203 : ℕ) = 406 by decide]
    _ = (2-1) * Nat.totient 203 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 203)
    _ = 168 := by rw [tot_203]
private theorem tot_407 : Nat.totient 407 = 360 := by
  calc
    Nat.totient 407 = Nat.totient (11*37) := by rw [show (11*37 : ℕ) = 407 by decide]
    _ = (11-1) * Nat.totient 37 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 11) (by decide : ¬ 11 ∣ 37)
    _ = 360 := by rw [tot_37]
private theorem tot_408 : Nat.totient 408 = 128 := by
  calc
    Nat.totient 408 = Nat.totient (2*204) := by rw [show (2*204 : ℕ) = 408 by decide]
    _ = 2 * Nat.totient 204 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 204)
    _ = 128 := by rw [tot_204]
private theorem tot_409 : Nat.totient 409 = 408 := by
  calc
    Nat.totient 409 = Nat.totient (409*1) := by rw [show (409*1 : ℕ) = 409 by decide]
    _ = (409-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 409) (by decide : ¬ 409 ∣ 1)
    _ = 408 := by rw [tot_1]
private theorem tot_410 : Nat.totient 410 = 160 := by
  calc
    Nat.totient 410 = Nat.totient (2*205) := by rw [show (2*205 : ℕ) = 410 by decide]
    _ = (2-1) * Nat.totient 205 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 205)
    _ = 160 := by rw [tot_205]
private theorem tot_411 : Nat.totient 411 = 272 := by
  calc
    Nat.totient 411 = Nat.totient (3*137) := by rw [show (3*137 : ℕ) = 411 by decide]
    _ = (3-1) * Nat.totient 137 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 137)
    _ = 272 := by rw [tot_137]
private theorem tot_412 : Nat.totient 412 = 204 := by
  calc
    Nat.totient 412 = Nat.totient (2*206) := by rw [show (2*206 : ℕ) = 412 by decide]
    _ = 2 * Nat.totient 206 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 206)
    _ = 204 := by rw [tot_206]
private theorem tot_413 : Nat.totient 413 = 348 := by
  calc
    Nat.totient 413 = Nat.totient (7*59) := by rw [show (7*59 : ℕ) = 413 by decide]
    _ = (7-1) * Nat.totient 59 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) (by decide : ¬ 7 ∣ 59)
    _ = 348 := by rw [tot_59]
private theorem tot_414 : Nat.totient 414 = 132 := by
  calc
    Nat.totient 414 = Nat.totient (2*207) := by rw [show (2*207 : ℕ) = 414 by decide]
    _ = (2-1) * Nat.totient 207 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 207)
    _ = 132 := by rw [tot_207]
private theorem tot_415 : Nat.totient 415 = 328 := by
  calc
    Nat.totient 415 = Nat.totient (5*83) := by rw [show (5*83 : ℕ) = 415 by decide]
    _ = (5-1) * Nat.totient 83 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 83)
    _ = 328 := by rw [tot_83]
private theorem tot_416 : Nat.totient 416 = 192 := by
  calc
    Nat.totient 416 = Nat.totient (2*208) := by rw [show (2*208 : ℕ) = 416 by decide]
    _ = 2 * Nat.totient 208 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 208)
    _ = 192 := by rw [tot_208]
private theorem tot_417 : Nat.totient 417 = 276 := by
  calc
    Nat.totient 417 = Nat.totient (3*139) := by rw [show (3*139 : ℕ) = 417 by decide]
    _ = (3-1) * Nat.totient 139 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 139)
    _ = 276 := by rw [tot_139]
private theorem tot_418 : Nat.totient 418 = 180 := by
  calc
    Nat.totient 418 = Nat.totient (2*209) := by rw [show (2*209 : ℕ) = 418 by decide]
    _ = (2-1) * Nat.totient 209 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 209)
    _ = 180 := by rw [tot_209]
private theorem tot_419 : Nat.totient 419 = 418 := by
  calc
    Nat.totient 419 = Nat.totient (419*1) := by rw [show (419*1 : ℕ) = 419 by decide]
    _ = (419-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 419) (by decide : ¬ 419 ∣ 1)
    _ = 418 := by rw [tot_1]
private theorem tot_420 : Nat.totient 420 = 96 := by
  calc
    Nat.totient 420 = Nat.totient (2*210) := by rw [show (2*210 : ℕ) = 420 by decide]
    _ = 2 * Nat.totient 210 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 210)
    _ = 96 := by rw [tot_210]
private theorem tot_421 : Nat.totient 421 = 420 := by
  calc
    Nat.totient 421 = Nat.totient (421*1) := by rw [show (421*1 : ℕ) = 421 by decide]
    _ = (421-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 421) (by decide : ¬ 421 ∣ 1)
    _ = 420 := by rw [tot_1]
private theorem tot_422 : Nat.totient 422 = 210 := by
  calc
    Nat.totient 422 = Nat.totient (2*211) := by rw [show (2*211 : ℕ) = 422 by decide]
    _ = (2-1) * Nat.totient 211 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 211)
    _ = 210 := by rw [tot_211]
private theorem tot_423 : Nat.totient 423 = 276 := by
  calc
    Nat.totient 423 = Nat.totient (3*141) := by rw [show (3*141 : ℕ) = 423 by decide]
    _ = 3 * Nat.totient 141 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 141)
    _ = 276 := by rw [tot_141]
private theorem tot_424 : Nat.totient 424 = 208 := by
  calc
    Nat.totient 424 = Nat.totient (2*212) := by rw [show (2*212 : ℕ) = 424 by decide]
    _ = 2 * Nat.totient 212 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 212)
    _ = 208 := by rw [tot_212]
private theorem tot_425 : Nat.totient 425 = 320 := by
  calc
    Nat.totient 425 = Nat.totient (5*85) := by rw [show (5*85 : ℕ) = 425 by decide]
    _ = 5 * Nat.totient 85 := Nat.totient_mul_of_dvd (by decide : 5 ∣ 85)
    _ = 320 := by rw [tot_85]
private theorem tot_426 : Nat.totient 426 = 140 := by
  calc
    Nat.totient 426 = Nat.totient (2*213) := by rw [show (2*213 : ℕ) = 426 by decide]
    _ = (2-1) * Nat.totient 213 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 213)
    _ = 140 := by rw [tot_213]
private theorem tot_427 : Nat.totient 427 = 360 := by
  calc
    Nat.totient 427 = Nat.totient (7*61) := by rw [show (7*61 : ℕ) = 427 by decide]
    _ = (7-1) * Nat.totient 61 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) (by decide : ¬ 7 ∣ 61)
    _ = 360 := by rw [tot_61]
private theorem tot_428 : Nat.totient 428 = 212 := by
  calc
    Nat.totient 428 = Nat.totient (2*214) := by rw [show (2*214 : ℕ) = 428 by decide]
    _ = 2 * Nat.totient 214 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 214)
    _ = 212 := by rw [tot_214]
private theorem tot_429 : Nat.totient 429 = 240 := by
  calc
    Nat.totient 429 = Nat.totient (3*143) := by rw [show (3*143 : ℕ) = 429 by decide]
    _ = (3-1) * Nat.totient 143 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 143)
    _ = 240 := by rw [tot_143]
private theorem tot_430 : Nat.totient 430 = 168 := by
  calc
    Nat.totient 430 = Nat.totient (2*215) := by rw [show (2*215 : ℕ) = 430 by decide]
    _ = (2-1) * Nat.totient 215 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 215)
    _ = 168 := by rw [tot_215]
private theorem tot_431 : Nat.totient 431 = 430 := by
  calc
    Nat.totient 431 = Nat.totient (431*1) := by rw [show (431*1 : ℕ) = 431 by decide]
    _ = (431-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 431) (by decide : ¬ 431 ∣ 1)
    _ = 430 := by rw [tot_1]
private theorem tot_432 : Nat.totient 432 = 144 := by
  calc
    Nat.totient 432 = Nat.totient (2*216) := by rw [show (2*216 : ℕ) = 432 by decide]
    _ = 2 * Nat.totient 216 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 216)
    _ = 144 := by rw [tot_216]
private theorem tot_433 : Nat.totient 433 = 432 := by
  calc
    Nat.totient 433 = Nat.totient (433*1) := by rw [show (433*1 : ℕ) = 433 by decide]
    _ = (433-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 433) (by decide : ¬ 433 ∣ 1)
    _ = 432 := by rw [tot_1]
private theorem tot_434 : Nat.totient 434 = 180 := by
  calc
    Nat.totient 434 = Nat.totient (2*217) := by rw [show (2*217 : ℕ) = 434 by decide]
    _ = (2-1) * Nat.totient 217 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 217)
    _ = 180 := by rw [tot_217]
private theorem tot_435 : Nat.totient 435 = 224 := by
  calc
    Nat.totient 435 = Nat.totient (3*145) := by rw [show (3*145 : ℕ) = 435 by decide]
    _ = (3-1) * Nat.totient 145 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 145)
    _ = 224 := by rw [tot_145]
private theorem tot_436 : Nat.totient 436 = 216 := by
  calc
    Nat.totient 436 = Nat.totient (2*218) := by rw [show (2*218 : ℕ) = 436 by decide]
    _ = 2 * Nat.totient 218 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 218)
    _ = 216 := by rw [tot_218]
private theorem tot_437 : Nat.totient 437 = 396 := by
  calc
    Nat.totient 437 = Nat.totient (19*23) := by rw [show (19*23 : ℕ) = 437 by decide]
    _ = (19-1) * Nat.totient 23 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 19) (by decide : ¬ 19 ∣ 23)
    _ = 396 := by rw [tot_23]
private theorem tot_438 : Nat.totient 438 = 144 := by
  calc
    Nat.totient 438 = Nat.totient (2*219) := by rw [show (2*219 : ℕ) = 438 by decide]
    _ = (2-1) * Nat.totient 219 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 219)
    _ = 144 := by rw [tot_219]
private theorem tot_439 : Nat.totient 439 = 438 := by
  calc
    Nat.totient 439 = Nat.totient (439*1) := by rw [show (439*1 : ℕ) = 439 by decide]
    _ = (439-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 439) (by decide : ¬ 439 ∣ 1)
    _ = 438 := by rw [tot_1]
private theorem tot_440 : Nat.totient 440 = 160 := by
  calc
    Nat.totient 440 = Nat.totient (2*220) := by rw [show (2*220 : ℕ) = 440 by decide]
    _ = 2 * Nat.totient 220 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 220)
    _ = 160 := by rw [tot_220]
private theorem tot_441 : Nat.totient 441 = 252 := by
  calc
    Nat.totient 441 = Nat.totient (3*147) := by rw [show (3*147 : ℕ) = 441 by decide]
    _ = 3 * Nat.totient 147 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 147)
    _ = 252 := by rw [tot_147]
private theorem tot_442 : Nat.totient 442 = 192 := by
  calc
    Nat.totient 442 = Nat.totient (2*221) := by rw [show (2*221 : ℕ) = 442 by decide]
    _ = (2-1) * Nat.totient 221 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 221)
    _ = 192 := by rw [tot_221]
private theorem tot_443 : Nat.totient 443 = 442 := by
  calc
    Nat.totient 443 = Nat.totient (443*1) := by rw [show (443*1 : ℕ) = 443 by decide]
    _ = (443-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 443) (by decide : ¬ 443 ∣ 1)
    _ = 442 := by rw [tot_1]
private theorem tot_444 : Nat.totient 444 = 144 := by
  calc
    Nat.totient 444 = Nat.totient (2*222) := by rw [show (2*222 : ℕ) = 444 by decide]
    _ = 2 * Nat.totient 222 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 222)
    _ = 144 := by rw [tot_222]
private theorem tot_445 : Nat.totient 445 = 352 := by
  calc
    Nat.totient 445 = Nat.totient (5*89) := by rw [show (5*89 : ℕ) = 445 by decide]
    _ = (5-1) * Nat.totient 89 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 89)
    _ = 352 := by rw [tot_89]
private theorem tot_446 : Nat.totient 446 = 222 := by
  calc
    Nat.totient 446 = Nat.totient (2*223) := by rw [show (2*223 : ℕ) = 446 by decide]
    _ = (2-1) * Nat.totient 223 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 223)
    _ = 222 := by rw [tot_223]
private theorem tot_447 : Nat.totient 447 = 296 := by
  calc
    Nat.totient 447 = Nat.totient (3*149) := by rw [show (3*149 : ℕ) = 447 by decide]
    _ = (3-1) * Nat.totient 149 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 149)
    _ = 296 := by rw [tot_149]
private theorem tot_448 : Nat.totient 448 = 192 := by
  calc
    Nat.totient 448 = Nat.totient (2*224) := by rw [show (2*224 : ℕ) = 448 by decide]
    _ = 2 * Nat.totient 224 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 224)
    _ = 192 := by rw [tot_224]
private theorem tot_449 : Nat.totient 449 = 448 := by
  calc
    Nat.totient 449 = Nat.totient (449*1) := by rw [show (449*1 : ℕ) = 449 by decide]
    _ = (449-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 449) (by decide : ¬ 449 ∣ 1)
    _ = 448 := by rw [tot_1]
private theorem tot_450 : Nat.totient 450 = 120 := by
  calc
    Nat.totient 450 = Nat.totient (2*225) := by rw [show (2*225 : ℕ) = 450 by decide]
    _ = (2-1) * Nat.totient 225 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 225)
    _ = 120 := by rw [tot_225]
private theorem tot_451 : Nat.totient 451 = 400 := by
  calc
    Nat.totient 451 = Nat.totient (11*41) := by rw [show (11*41 : ℕ) = 451 by decide]
    _ = (11-1) * Nat.totient 41 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 11) (by decide : ¬ 11 ∣ 41)
    _ = 400 := by rw [tot_41]
private theorem tot_452 : Nat.totient 452 = 224 := by
  calc
    Nat.totient 452 = Nat.totient (2*226) := by rw [show (2*226 : ℕ) = 452 by decide]
    _ = 2 * Nat.totient 226 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 226)
    _ = 224 := by rw [tot_226]
private theorem tot_453 : Nat.totient 453 = 300 := by
  calc
    Nat.totient 453 = Nat.totient (3*151) := by rw [show (3*151 : ℕ) = 453 by decide]
    _ = (3-1) * Nat.totient 151 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 151)
    _ = 300 := by rw [tot_151]
private theorem tot_454 : Nat.totient 454 = 226 := by
  calc
    Nat.totient 454 = Nat.totient (2*227) := by rw [show (2*227 : ℕ) = 454 by decide]
    _ = (2-1) * Nat.totient 227 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 227)
    _ = 226 := by rw [tot_227]
private theorem tot_455 : Nat.totient 455 = 288 := by
  calc
    Nat.totient 455 = Nat.totient (5*91) := by rw [show (5*91 : ℕ) = 455 by decide]
    _ = (5-1) * Nat.totient 91 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 91)
    _ = 288 := by rw [tot_91]
private theorem tot_456 : Nat.totient 456 = 144 := by
  calc
    Nat.totient 456 = Nat.totient (2*228) := by rw [show (2*228 : ℕ) = 456 by decide]
    _ = 2 * Nat.totient 228 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 228)
    _ = 144 := by rw [tot_228]
private theorem tot_457 : Nat.totient 457 = 456 := by
  calc
    Nat.totient 457 = Nat.totient (457*1) := by rw [show (457*1 : ℕ) = 457 by decide]
    _ = (457-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 457) (by decide : ¬ 457 ∣ 1)
    _ = 456 := by rw [tot_1]
private theorem tot_458 : Nat.totient 458 = 228 := by
  calc
    Nat.totient 458 = Nat.totient (2*229) := by rw [show (2*229 : ℕ) = 458 by decide]
    _ = (2-1) * Nat.totient 229 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 229)
    _ = 228 := by rw [tot_229]
private theorem tot_459 : Nat.totient 459 = 288 := by
  calc
    Nat.totient 459 = Nat.totient (3*153) := by rw [show (3*153 : ℕ) = 459 by decide]
    _ = 3 * Nat.totient 153 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 153)
    _ = 288 := by rw [tot_153]
private theorem tot_460 : Nat.totient 460 = 176 := by
  calc
    Nat.totient 460 = Nat.totient (2*230) := by rw [show (2*230 : ℕ) = 460 by decide]
    _ = 2 * Nat.totient 230 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 230)
    _ = 176 := by rw [tot_230]
private theorem tot_461 : Nat.totient 461 = 460 := by
  calc
    Nat.totient 461 = Nat.totient (461*1) := by rw [show (461*1 : ℕ) = 461 by decide]
    _ = (461-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 461) (by decide : ¬ 461 ∣ 1)
    _ = 460 := by rw [tot_1]
private theorem tot_462 : Nat.totient 462 = 120 := by
  calc
    Nat.totient 462 = Nat.totient (2*231) := by rw [show (2*231 : ℕ) = 462 by decide]
    _ = (2-1) * Nat.totient 231 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 231)
    _ = 120 := by rw [tot_231]
private theorem tot_463 : Nat.totient 463 = 462 := by
  calc
    Nat.totient 463 = Nat.totient (463*1) := by rw [show (463*1 : ℕ) = 463 by decide]
    _ = (463-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 463) (by decide : ¬ 463 ∣ 1)
    _ = 462 := by rw [tot_1]
private theorem tot_464 : Nat.totient 464 = 224 := by
  calc
    Nat.totient 464 = Nat.totient (2*232) := by rw [show (2*232 : ℕ) = 464 by decide]
    _ = 2 * Nat.totient 232 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 232)
    _ = 224 := by rw [tot_232]
private theorem tot_465 : Nat.totient 465 = 240 := by
  calc
    Nat.totient 465 = Nat.totient (3*155) := by rw [show (3*155 : ℕ) = 465 by decide]
    _ = (3-1) * Nat.totient 155 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 155)
    _ = 240 := by rw [tot_155]
private theorem tot_466 : Nat.totient 466 = 232 := by
  calc
    Nat.totient 466 = Nat.totient (2*233) := by rw [show (2*233 : ℕ) = 466 by decide]
    _ = (2-1) * Nat.totient 233 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 233)
    _ = 232 := by rw [tot_233]
private theorem tot_467 : Nat.totient 467 = 466 := by
  calc
    Nat.totient 467 = Nat.totient (467*1) := by rw [show (467*1 : ℕ) = 467 by decide]
    _ = (467-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 467) (by decide : ¬ 467 ∣ 1)
    _ = 466 := by rw [tot_1]
private theorem tot_468 : Nat.totient 468 = 144 := by
  calc
    Nat.totient 468 = Nat.totient (2*234) := by rw [show (2*234 : ℕ) = 468 by decide]
    _ = 2 * Nat.totient 234 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 234)
    _ = 144 := by rw [tot_234]
private theorem tot_469 : Nat.totient 469 = 396 := by
  calc
    Nat.totient 469 = Nat.totient (7*67) := by rw [show (7*67 : ℕ) = 469 by decide]
    _ = (7-1) * Nat.totient 67 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) (by decide : ¬ 7 ∣ 67)
    _ = 396 := by rw [tot_67]
private theorem tot_470 : Nat.totient 470 = 184 := by
  calc
    Nat.totient 470 = Nat.totient (2*235) := by rw [show (2*235 : ℕ) = 470 by decide]
    _ = (2-1) * Nat.totient 235 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 235)
    _ = 184 := by rw [tot_235]
private theorem tot_471 : Nat.totient 471 = 312 := by
  calc
    Nat.totient 471 = Nat.totient (3*157) := by rw [show (3*157 : ℕ) = 471 by decide]
    _ = (3-1) * Nat.totient 157 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 157)
    _ = 312 := by rw [tot_157]
private theorem tot_472 : Nat.totient 472 = 232 := by
  calc
    Nat.totient 472 = Nat.totient (2*236) := by rw [show (2*236 : ℕ) = 472 by decide]
    _ = 2 * Nat.totient 236 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 236)
    _ = 232 := by rw [tot_236]
private theorem tot_473 : Nat.totient 473 = 420 := by
  calc
    Nat.totient 473 = Nat.totient (11*43) := by rw [show (11*43 : ℕ) = 473 by decide]
    _ = (11-1) * Nat.totient 43 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 11) (by decide : ¬ 11 ∣ 43)
    _ = 420 := by rw [tot_43]
private theorem tot_474 : Nat.totient 474 = 156 := by
  calc
    Nat.totient 474 = Nat.totient (2*237) := by rw [show (2*237 : ℕ) = 474 by decide]
    _ = (2-1) * Nat.totient 237 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 237)
    _ = 156 := by rw [tot_237]
private theorem tot_475 : Nat.totient 475 = 360 := by
  calc
    Nat.totient 475 = Nat.totient (5*95) := by rw [show (5*95 : ℕ) = 475 by decide]
    _ = 5 * Nat.totient 95 := Nat.totient_mul_of_dvd (by decide : 5 ∣ 95)
    _ = 360 := by rw [tot_95]
private theorem tot_476 : Nat.totient 476 = 192 := by
  calc
    Nat.totient 476 = Nat.totient (2*238) := by rw [show (2*238 : ℕ) = 476 by decide]
    _ = 2 * Nat.totient 238 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 238)
    _ = 192 := by rw [tot_238]
private theorem tot_477 : Nat.totient 477 = 312 := by
  calc
    Nat.totient 477 = Nat.totient (3*159) := by rw [show (3*159 : ℕ) = 477 by decide]
    _ = 3 * Nat.totient 159 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 159)
    _ = 312 := by rw [tot_159]
private theorem tot_478 : Nat.totient 478 = 238 := by
  calc
    Nat.totient 478 = Nat.totient (2*239) := by rw [show (2*239 : ℕ) = 478 by decide]
    _ = (2-1) * Nat.totient 239 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 239)
    _ = 238 := by rw [tot_239]
private theorem tot_479 : Nat.totient 479 = 478 := by
  calc
    Nat.totient 479 = Nat.totient (479*1) := by rw [show (479*1 : ℕ) = 479 by decide]
    _ = (479-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 479) (by decide : ¬ 479 ∣ 1)
    _ = 478 := by rw [tot_1]
private theorem tot_480 : Nat.totient 480 = 128 := by
  calc
    Nat.totient 480 = Nat.totient (2*240) := by rw [show (2*240 : ℕ) = 480 by decide]
    _ = 2 * Nat.totient 240 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 240)
    _ = 128 := by rw [tot_240]
private theorem tot_481 : Nat.totient 481 = 432 := by
  calc
    Nat.totient 481 = Nat.totient (13*37) := by rw [show (13*37 : ℕ) = 481 by decide]
    _ = (13-1) * Nat.totient 37 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 13) (by decide : ¬ 13 ∣ 37)
    _ = 432 := by rw [tot_37]
private theorem tot_482 : Nat.totient 482 = 240 := by
  calc
    Nat.totient 482 = Nat.totient (2*241) := by rw [show (2*241 : ℕ) = 482 by decide]
    _ = (2-1) * Nat.totient 241 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 241)
    _ = 240 := by rw [tot_241]
private theorem tot_483 : Nat.totient 483 = 264 := by
  calc
    Nat.totient 483 = Nat.totient (3*161) := by rw [show (3*161 : ℕ) = 483 by decide]
    _ = (3-1) * Nat.totient 161 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 161)
    _ = 264 := by rw [tot_161]
private theorem tot_484 : Nat.totient 484 = 220 := by
  calc
    Nat.totient 484 = Nat.totient (2*242) := by rw [show (2*242 : ℕ) = 484 by decide]
    _ = 2 * Nat.totient 242 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 242)
    _ = 220 := by rw [tot_242]
private theorem tot_485 : Nat.totient 485 = 384 := by
  calc
    Nat.totient 485 = Nat.totient (5*97) := by rw [show (5*97 : ℕ) = 485 by decide]
    _ = (5-1) * Nat.totient 97 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 97)
    _ = 384 := by rw [tot_97]
private theorem tot_486 : Nat.totient 486 = 162 := by
  calc
    Nat.totient 486 = Nat.totient (2*243) := by rw [show (2*243 : ℕ) = 486 by decide]
    _ = (2-1) * Nat.totient 243 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 243)
    _ = 162 := by rw [tot_243]
private theorem tot_487 : Nat.totient 487 = 486 := by
  calc
    Nat.totient 487 = Nat.totient (487*1) := by rw [show (487*1 : ℕ) = 487 by decide]
    _ = (487-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 487) (by decide : ¬ 487 ∣ 1)
    _ = 486 := by rw [tot_1]
private theorem tot_488 : Nat.totient 488 = 240 := by
  calc
    Nat.totient 488 = Nat.totient (2*244) := by rw [show (2*244 : ℕ) = 488 by decide]
    _ = 2 * Nat.totient 244 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 244)
    _ = 240 := by rw [tot_244]
private theorem tot_489 : Nat.totient 489 = 324 := by
  calc
    Nat.totient 489 = Nat.totient (3*163) := by rw [show (3*163 : ℕ) = 489 by decide]
    _ = (3-1) * Nat.totient 163 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 163)
    _ = 324 := by rw [tot_163]
private theorem tot_490 : Nat.totient 490 = 168 := by
  calc
    Nat.totient 490 = Nat.totient (2*245) := by rw [show (2*245 : ℕ) = 490 by decide]
    _ = (2-1) * Nat.totient 245 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 245)
    _ = 168 := by rw [tot_245]
private theorem tot_491 : Nat.totient 491 = 490 := by
  calc
    Nat.totient 491 = Nat.totient (491*1) := by rw [show (491*1 : ℕ) = 491 by decide]
    _ = (491-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 491) (by decide : ¬ 491 ∣ 1)
    _ = 490 := by rw [tot_1]
private theorem tot_492 : Nat.totient 492 = 160 := by
  calc
    Nat.totient 492 = Nat.totient (2*246) := by rw [show (2*246 : ℕ) = 492 by decide]
    _ = 2 * Nat.totient 246 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 246)
    _ = 160 := by rw [tot_246]
private theorem tot_493 : Nat.totient 493 = 448 := by
  calc
    Nat.totient 493 = Nat.totient (17*29) := by rw [show (17*29 : ℕ) = 493 by decide]
    _ = (17-1) * Nat.totient 29 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 17) (by decide : ¬ 17 ∣ 29)
    _ = 448 := by rw [tot_29]
private theorem tot_494 : Nat.totient 494 = 216 := by
  calc
    Nat.totient 494 = Nat.totient (2*247) := by rw [show (2*247 : ℕ) = 494 by decide]
    _ = (2-1) * Nat.totient 247 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 247)
    _ = 216 := by rw [tot_247]
private theorem tot_495 : Nat.totient 495 = 240 := by
  calc
    Nat.totient 495 = Nat.totient (3*165) := by rw [show (3*165 : ℕ) = 495 by decide]
    _ = 3 * Nat.totient 165 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 165)
    _ = 240 := by rw [tot_165]
private theorem tot_496 : Nat.totient 496 = 240 := by
  calc
    Nat.totient 496 = Nat.totient (2*248) := by rw [show (2*248 : ℕ) = 496 by decide]
    _ = 2 * Nat.totient 248 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 248)
    _ = 240 := by rw [tot_248]
private theorem tot_497 : Nat.totient 497 = 420 := by
  calc
    Nat.totient 497 = Nat.totient (7*71) := by rw [show (7*71 : ℕ) = 497 by decide]
    _ = (7-1) * Nat.totient 71 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) (by decide : ¬ 7 ∣ 71)
    _ = 420 := by rw [tot_71]
private theorem tot_498 : Nat.totient 498 = 164 := by
  calc
    Nat.totient 498 = Nat.totient (2*249) := by rw [show (2*249 : ℕ) = 498 by decide]
    _ = (2-1) * Nat.totient 249 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 249)
    _ = 164 := by rw [tot_249]
private theorem tot_499 : Nat.totient 499 = 498 := by
  calc
    Nat.totient 499 = Nat.totient (499*1) := by rw [show (499*1 : ℕ) = 499 by decide]
    _ = (499-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 499) (by decide : ¬ 499 ∣ 1)
    _ = 498 := by rw [tot_1]
private theorem tot_500 : Nat.totient 500 = 200 := by
  calc
    Nat.totient 500 = Nat.totient (2*250) := by rw [show (2*250 : ℕ) = 500 by decide]
    _ = 2 * Nat.totient 250 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 250)
    _ = 200 := by rw [tot_250]
private theorem tot_501 : Nat.totient 501 = 332 := by
  calc
    Nat.totient 501 = Nat.totient (3*167) := by rw [show (3*167 : ℕ) = 501 by decide]
    _ = (3-1) * Nat.totient 167 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 167)
    _ = 332 := by rw [tot_167]
private theorem tot_502 : Nat.totient 502 = 250 := by
  calc
    Nat.totient 502 = Nat.totient (2*251) := by rw [show (2*251 : ℕ) = 502 by decide]
    _ = (2-1) * Nat.totient 251 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 251)
    _ = 250 := by rw [tot_251]
private theorem tot_503 : Nat.totient 503 = 502 := by
  calc
    Nat.totient 503 = Nat.totient (503*1) := by rw [show (503*1 : ℕ) = 503 by decide]
    _ = (503-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 503) (by decide : ¬ 503 ∣ 1)
    _ = 502 := by rw [tot_1]
private theorem tot_504 : Nat.totient 504 = 144 := by
  calc
    Nat.totient 504 = Nat.totient (2*252) := by rw [show (2*252 : ℕ) = 504 by decide]
    _ = 2 * Nat.totient 252 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 252)
    _ = 144 := by rw [tot_252]
private theorem tot_505 : Nat.totient 505 = 400 := by
  calc
    Nat.totient 505 = Nat.totient (5*101) := by rw [show (5*101 : ℕ) = 505 by decide]
    _ = (5-1) * Nat.totient 101 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 101)
    _ = 400 := by rw [tot_101]
private theorem tot_506 : Nat.totient 506 = 220 := by
  calc
    Nat.totient 506 = Nat.totient (2*253) := by rw [show (2*253 : ℕ) = 506 by decide]
    _ = (2-1) * Nat.totient 253 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 253)
    _ = 220 := by rw [tot_253]
private theorem tot_507 : Nat.totient 507 = 312 := by
  calc
    Nat.totient 507 = Nat.totient (3*169) := by rw [show (3*169 : ℕ) = 507 by decide]
    _ = (3-1) * Nat.totient 169 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 169)
    _ = 312 := by rw [tot_169]
private theorem tot_508 : Nat.totient 508 = 252 := by
  calc
    Nat.totient 508 = Nat.totient (2*254) := by rw [show (2*254 : ℕ) = 508 by decide]
    _ = 2 * Nat.totient 254 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 254)
    _ = 252 := by rw [tot_254]
private theorem tot_509 : Nat.totient 509 = 508 := by
  calc
    Nat.totient 509 = Nat.totient (509*1) := by rw [show (509*1 : ℕ) = 509 by decide]
    _ = (509-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 509) (by decide : ¬ 509 ∣ 1)
    _ = 508 := by rw [tot_1]
private theorem tot_510 : Nat.totient 510 = 128 := by
  calc
    Nat.totient 510 = Nat.totient (2*255) := by rw [show (2*255 : ℕ) = 510 by decide]
    _ = (2-1) * Nat.totient 255 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 255)
    _ = 128 := by rw [tot_255]
private theorem tot_511 : Nat.totient 511 = 432 := by
  calc
    Nat.totient 511 = Nat.totient (7*73) := by rw [show (7*73 : ℕ) = 511 by decide]
    _ = (7-1) * Nat.totient 73 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) (by decide : ¬ 7 ∣ 73)
    _ = 432 := by rw [tot_73]
private theorem tot_512 : Nat.totient 512 = 256 := by
  calc
    Nat.totient 512 = Nat.totient (2*256) := by rw [show (2*256 : ℕ) = 512 by decide]
    _ = 2 * Nat.totient 256 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 256)
    _ = 256 := by rw [tot_256]
private theorem tot_513 : Nat.totient 513 = 324 := by
  calc
    Nat.totient 513 = Nat.totient (3*171) := by rw [show (3*171 : ℕ) = 513 by decide]
    _ = 3 * Nat.totient 171 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 171)
    _ = 324 := by rw [tot_171]
private theorem tot_514 : Nat.totient 514 = 256 := by
  calc
    Nat.totient 514 = Nat.totient (2*257) := by rw [show (2*257 : ℕ) = 514 by decide]
    _ = (2-1) * Nat.totient 257 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 257)
    _ = 256 := by rw [tot_257]
private theorem tot_515 : Nat.totient 515 = 408 := by
  calc
    Nat.totient 515 = Nat.totient (5*103) := by rw [show (5*103 : ℕ) = 515 by decide]
    _ = (5-1) * Nat.totient 103 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 103)
    _ = 408 := by rw [tot_103]
private theorem tot_516 : Nat.totient 516 = 168 := by
  calc
    Nat.totient 516 = Nat.totient (2*258) := by rw [show (2*258 : ℕ) = 516 by decide]
    _ = 2 * Nat.totient 258 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 258)
    _ = 168 := by rw [tot_258]
private theorem tot_517 : Nat.totient 517 = 460 := by
  calc
    Nat.totient 517 = Nat.totient (11*47) := by rw [show (11*47 : ℕ) = 517 by decide]
    _ = (11-1) * Nat.totient 47 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 11) (by decide : ¬ 11 ∣ 47)
    _ = 460 := by rw [tot_47]
private theorem tot_518 : Nat.totient 518 = 216 := by
  calc
    Nat.totient 518 = Nat.totient (2*259) := by rw [show (2*259 : ℕ) = 518 by decide]
    _ = (2-1) * Nat.totient 259 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 259)
    _ = 216 := by rw [tot_259]
private theorem tot_519 : Nat.totient 519 = 344 := by
  calc
    Nat.totient 519 = Nat.totient (3*173) := by rw [show (3*173 : ℕ) = 519 by decide]
    _ = (3-1) * Nat.totient 173 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 173)
    _ = 344 := by rw [tot_173]
private theorem tot_520 : Nat.totient 520 = 192 := by
  calc
    Nat.totient 520 = Nat.totient (2*260) := by rw [show (2*260 : ℕ) = 520 by decide]
    _ = 2 * Nat.totient 260 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 260)
    _ = 192 := by rw [tot_260]
private theorem tot_521 : Nat.totient 521 = 520 := by
  calc
    Nat.totient 521 = Nat.totient (521*1) := by rw [show (521*1 : ℕ) = 521 by decide]
    _ = (521-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 521) (by decide : ¬ 521 ∣ 1)
    _ = 520 := by rw [tot_1]
private theorem tot_522 : Nat.totient 522 = 168 := by
  calc
    Nat.totient 522 = Nat.totient (2*261) := by rw [show (2*261 : ℕ) = 522 by decide]
    _ = (2-1) * Nat.totient 261 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 261)
    _ = 168 := by rw [tot_261]
private theorem tot_523 : Nat.totient 523 = 522 := by
  calc
    Nat.totient 523 = Nat.totient (523*1) := by rw [show (523*1 : ℕ) = 523 by decide]
    _ = (523-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 523) (by decide : ¬ 523 ∣ 1)
    _ = 522 := by rw [tot_1]
private theorem tot_524 : Nat.totient 524 = 260 := by
  calc
    Nat.totient 524 = Nat.totient (2*262) := by rw [show (2*262 : ℕ) = 524 by decide]
    _ = 2 * Nat.totient 262 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 262)
    _ = 260 := by rw [tot_262]
private theorem tot_525 : Nat.totient 525 = 240 := by
  calc
    Nat.totient 525 = Nat.totient (3*175) := by rw [show (3*175 : ℕ) = 525 by decide]
    _ = (3-1) * Nat.totient 175 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 175)
    _ = 240 := by rw [tot_175]
private theorem tot_526 : Nat.totient 526 = 262 := by
  calc
    Nat.totient 526 = Nat.totient (2*263) := by rw [show (2*263 : ℕ) = 526 by decide]
    _ = (2-1) * Nat.totient 263 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 263)
    _ = 262 := by rw [tot_263]
private theorem tot_527 : Nat.totient 527 = 480 := by
  calc
    Nat.totient 527 = Nat.totient (17*31) := by rw [show (17*31 : ℕ) = 527 by decide]
    _ = (17-1) * Nat.totient 31 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 17) (by decide : ¬ 17 ∣ 31)
    _ = 480 := by rw [tot_31]
private theorem tot_528 : Nat.totient 528 = 160 := by
  calc
    Nat.totient 528 = Nat.totient (2*264) := by rw [show (2*264 : ℕ) = 528 by decide]
    _ = 2 * Nat.totient 264 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 264)
    _ = 160 := by rw [tot_264]
private theorem tot_529 : Nat.totient 529 = 506 := by
  calc
    Nat.totient 529 = Nat.totient (23*23) := by rw [show (23*23 : ℕ) = 529 by decide]
    _ = 23 * Nat.totient 23 := Nat.totient_mul_of_dvd (by decide : 23 ∣ 23)
    _ = 506 := by rw [tot_23]
private theorem tot_530 : Nat.totient 530 = 208 := by
  calc
    Nat.totient 530 = Nat.totient (2*265) := by rw [show (2*265 : ℕ) = 530 by decide]
    _ = (2-1) * Nat.totient 265 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 265)
    _ = 208 := by rw [tot_265]
private theorem tot_531 : Nat.totient 531 = 348 := by
  calc
    Nat.totient 531 = Nat.totient (3*177) := by rw [show (3*177 : ℕ) = 531 by decide]
    _ = 3 * Nat.totient 177 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 177)
    _ = 348 := by rw [tot_177]
private theorem tot_532 : Nat.totient 532 = 216 := by
  calc
    Nat.totient 532 = Nat.totient (2*266) := by rw [show (2*266 : ℕ) = 532 by decide]
    _ = 2 * Nat.totient 266 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 266)
    _ = 216 := by rw [tot_266]
private theorem tot_533 : Nat.totient 533 = 480 := by
  calc
    Nat.totient 533 = Nat.totient (13*41) := by rw [show (13*41 : ℕ) = 533 by decide]
    _ = (13-1) * Nat.totient 41 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 13) (by decide : ¬ 13 ∣ 41)
    _ = 480 := by rw [tot_41]
private theorem tot_534 : Nat.totient 534 = 176 := by
  calc
    Nat.totient 534 = Nat.totient (2*267) := by rw [show (2*267 : ℕ) = 534 by decide]
    _ = (2-1) * Nat.totient 267 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 267)
    _ = 176 := by rw [tot_267]
private theorem tot_535 : Nat.totient 535 = 424 := by
  calc
    Nat.totient 535 = Nat.totient (5*107) := by rw [show (5*107 : ℕ) = 535 by decide]
    _ = (5-1) * Nat.totient 107 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 107)
    _ = 424 := by rw [tot_107]
private theorem tot_536 : Nat.totient 536 = 264 := by
  calc
    Nat.totient 536 = Nat.totient (2*268) := by rw [show (2*268 : ℕ) = 536 by decide]
    _ = 2 * Nat.totient 268 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 268)
    _ = 264 := by rw [tot_268]
private theorem tot_537 : Nat.totient 537 = 356 := by
  calc
    Nat.totient 537 = Nat.totient (3*179) := by rw [show (3*179 : ℕ) = 537 by decide]
    _ = (3-1) * Nat.totient 179 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 179)
    _ = 356 := by rw [tot_179]
private theorem tot_538 : Nat.totient 538 = 268 := by
  calc
    Nat.totient 538 = Nat.totient (2*269) := by rw [show (2*269 : ℕ) = 538 by decide]
    _ = (2-1) * Nat.totient 269 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 269)
    _ = 268 := by rw [tot_269]
private theorem tot_539 : Nat.totient 539 = 420 := by
  calc
    Nat.totient 539 = Nat.totient (7*77) := by rw [show (7*77 : ℕ) = 539 by decide]
    _ = 7 * Nat.totient 77 := Nat.totient_mul_of_dvd (by decide : 7 ∣ 77)
    _ = 420 := by rw [tot_77]
private theorem tot_540 : Nat.totient 540 = 144 := by
  calc
    Nat.totient 540 = Nat.totient (2*270) := by rw [show (2*270 : ℕ) = 540 by decide]
    _ = 2 * Nat.totient 270 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 270)
    _ = 144 := by rw [tot_270]
private theorem tot_541 : Nat.totient 541 = 540 := by
  calc
    Nat.totient 541 = Nat.totient (541*1) := by rw [show (541*1 : ℕ) = 541 by decide]
    _ = (541-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 541) (by decide : ¬ 541 ∣ 1)
    _ = 540 := by rw [tot_1]
private theorem tot_542 : Nat.totient 542 = 270 := by
  calc
    Nat.totient 542 = Nat.totient (2*271) := by rw [show (2*271 : ℕ) = 542 by decide]
    _ = (2-1) * Nat.totient 271 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 271)
    _ = 270 := by rw [tot_271]
private theorem tot_543 : Nat.totient 543 = 360 := by
  calc
    Nat.totient 543 = Nat.totient (3*181) := by rw [show (3*181 : ℕ) = 543 by decide]
    _ = (3-1) * Nat.totient 181 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 181)
    _ = 360 := by rw [tot_181]
private theorem tot_544 : Nat.totient 544 = 256 := by
  calc
    Nat.totient 544 = Nat.totient (2*272) := by rw [show (2*272 : ℕ) = 544 by decide]
    _ = 2 * Nat.totient 272 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 272)
    _ = 256 := by rw [tot_272]
private theorem tot_545 : Nat.totient 545 = 432 := by
  calc
    Nat.totient 545 = Nat.totient (5*109) := by rw [show (5*109 : ℕ) = 545 by decide]
    _ = (5-1) * Nat.totient 109 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 109)
    _ = 432 := by rw [tot_109]
private theorem tot_546 : Nat.totient 546 = 144 := by
  calc
    Nat.totient 546 = Nat.totient (2*273) := by rw [show (2*273 : ℕ) = 546 by decide]
    _ = (2-1) * Nat.totient 273 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 273)
    _ = 144 := by rw [tot_273]
private theorem tot_547 : Nat.totient 547 = 546 := by
  calc
    Nat.totient 547 = Nat.totient (547*1) := by rw [show (547*1 : ℕ) = 547 by decide]
    _ = (547-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 547) (by decide : ¬ 547 ∣ 1)
    _ = 546 := by rw [tot_1]
private theorem tot_548 : Nat.totient 548 = 272 := by
  calc
    Nat.totient 548 = Nat.totient (2*274) := by rw [show (2*274 : ℕ) = 548 by decide]
    _ = 2 * Nat.totient 274 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 274)
    _ = 272 := by rw [tot_274]
private theorem tot_549 : Nat.totient 549 = 360 := by
  calc
    Nat.totient 549 = Nat.totient (3*183) := by rw [show (3*183 : ℕ) = 549 by decide]
    _ = 3 * Nat.totient 183 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 183)
    _ = 360 := by rw [tot_183]
private theorem tot_550 : Nat.totient 550 = 200 := by
  calc
    Nat.totient 550 = Nat.totient (2*275) := by rw [show (2*275 : ℕ) = 550 by decide]
    _ = (2-1) * Nat.totient 275 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 275)
    _ = 200 := by rw [tot_275]
private theorem tot_551 : Nat.totient 551 = 504 := by
  calc
    Nat.totient 551 = Nat.totient (19*29) := by rw [show (19*29 : ℕ) = 551 by decide]
    _ = (19-1) * Nat.totient 29 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 19) (by decide : ¬ 19 ∣ 29)
    _ = 504 := by rw [tot_29]
private theorem tot_552 : Nat.totient 552 = 176 := by
  calc
    Nat.totient 552 = Nat.totient (2*276) := by rw [show (2*276 : ℕ) = 552 by decide]
    _ = 2 * Nat.totient 276 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 276)
    _ = 176 := by rw [tot_276]
private theorem tot_553 : Nat.totient 553 = 468 := by
  calc
    Nat.totient 553 = Nat.totient (7*79) := by rw [show (7*79 : ℕ) = 553 by decide]
    _ = (7-1) * Nat.totient 79 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) (by decide : ¬ 7 ∣ 79)
    _ = 468 := by rw [tot_79]
private theorem tot_554 : Nat.totient 554 = 276 := by
  calc
    Nat.totient 554 = Nat.totient (2*277) := by rw [show (2*277 : ℕ) = 554 by decide]
    _ = (2-1) * Nat.totient 277 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 277)
    _ = 276 := by rw [tot_277]
private theorem tot_555 : Nat.totient 555 = 288 := by
  calc
    Nat.totient 555 = Nat.totient (3*185) := by rw [show (3*185 : ℕ) = 555 by decide]
    _ = (3-1) * Nat.totient 185 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 185)
    _ = 288 := by rw [tot_185]
private theorem tot_556 : Nat.totient 556 = 276 := by
  calc
    Nat.totient 556 = Nat.totient (2*278) := by rw [show (2*278 : ℕ) = 556 by decide]
    _ = 2 * Nat.totient 278 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 278)
    _ = 276 := by rw [tot_278]
private theorem tot_557 : Nat.totient 557 = 556 := by
  calc
    Nat.totient 557 = Nat.totient (557*1) := by rw [show (557*1 : ℕ) = 557 by decide]
    _ = (557-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 557) (by decide : ¬ 557 ∣ 1)
    _ = 556 := by rw [tot_1]
private theorem tot_558 : Nat.totient 558 = 180 := by
  calc
    Nat.totient 558 = Nat.totient (2*279) := by rw [show (2*279 : ℕ) = 558 by decide]
    _ = (2-1) * Nat.totient 279 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 279)
    _ = 180 := by rw [tot_279]
private theorem tot_559 : Nat.totient 559 = 504 := by
  calc
    Nat.totient 559 = Nat.totient (13*43) := by rw [show (13*43 : ℕ) = 559 by decide]
    _ = (13-1) * Nat.totient 43 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 13) (by decide : ¬ 13 ∣ 43)
    _ = 504 := by rw [tot_43]
private theorem tot_560 : Nat.totient 560 = 192 := by
  calc
    Nat.totient 560 = Nat.totient (2*280) := by rw [show (2*280 : ℕ) = 560 by decide]
    _ = 2 * Nat.totient 280 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 280)
    _ = 192 := by rw [tot_280]
private theorem tot_561 : Nat.totient 561 = 320 := by
  calc
    Nat.totient 561 = Nat.totient (3*187) := by rw [show (3*187 : ℕ) = 561 by decide]
    _ = (3-1) * Nat.totient 187 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 187)
    _ = 320 := by rw [tot_187]
private theorem tot_562 : Nat.totient 562 = 280 := by
  calc
    Nat.totient 562 = Nat.totient (2*281) := by rw [show (2*281 : ℕ) = 562 by decide]
    _ = (2-1) * Nat.totient 281 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 281)
    _ = 280 := by rw [tot_281]
private theorem tot_563 : Nat.totient 563 = 562 := by
  calc
    Nat.totient 563 = Nat.totient (563*1) := by rw [show (563*1 : ℕ) = 563 by decide]
    _ = (563-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 563) (by decide : ¬ 563 ∣ 1)
    _ = 562 := by rw [tot_1]
private theorem tot_564 : Nat.totient 564 = 184 := by
  calc
    Nat.totient 564 = Nat.totient (2*282) := by rw [show (2*282 : ℕ) = 564 by decide]
    _ = 2 * Nat.totient 282 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 282)
    _ = 184 := by rw [tot_282]
private theorem tot_565 : Nat.totient 565 = 448 := by
  calc
    Nat.totient 565 = Nat.totient (5*113) := by rw [show (5*113 : ℕ) = 565 by decide]
    _ = (5-1) * Nat.totient 113 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 113)
    _ = 448 := by rw [tot_113]
private theorem tot_566 : Nat.totient 566 = 282 := by
  calc
    Nat.totient 566 = Nat.totient (2*283) := by rw [show (2*283 : ℕ) = 566 by decide]
    _ = (2-1) * Nat.totient 283 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 283)
    _ = 282 := by rw [tot_283]
private theorem tot_567 : Nat.totient 567 = 324 := by
  calc
    Nat.totient 567 = Nat.totient (3*189) := by rw [show (3*189 : ℕ) = 567 by decide]
    _ = 3 * Nat.totient 189 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 189)
    _ = 324 := by rw [tot_189]
private theorem tot_568 : Nat.totient 568 = 280 := by
  calc
    Nat.totient 568 = Nat.totient (2*284) := by rw [show (2*284 : ℕ) = 568 by decide]
    _ = 2 * Nat.totient 284 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 284)
    _ = 280 := by rw [tot_284]
private theorem tot_569 : Nat.totient 569 = 568 := by
  calc
    Nat.totient 569 = Nat.totient (569*1) := by rw [show (569*1 : ℕ) = 569 by decide]
    _ = (569-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 569) (by decide : ¬ 569 ∣ 1)
    _ = 568 := by rw [tot_1]
private theorem tot_570 : Nat.totient 570 = 144 := by
  calc
    Nat.totient 570 = Nat.totient (2*285) := by rw [show (2*285 : ℕ) = 570 by decide]
    _ = (2-1) * Nat.totient 285 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 285)
    _ = 144 := by rw [tot_285]
private theorem tot_571 : Nat.totient 571 = 570 := by
  calc
    Nat.totient 571 = Nat.totient (571*1) := by rw [show (571*1 : ℕ) = 571 by decide]
    _ = (571-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 571) (by decide : ¬ 571 ∣ 1)
    _ = 570 := by rw [tot_1]
private theorem tot_572 : Nat.totient 572 = 240 := by
  calc
    Nat.totient 572 = Nat.totient (2*286) := by rw [show (2*286 : ℕ) = 572 by decide]
    _ = 2 * Nat.totient 286 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 286)
    _ = 240 := by rw [tot_286]
private theorem tot_573 : Nat.totient 573 = 380 := by
  calc
    Nat.totient 573 = Nat.totient (3*191) := by rw [show (3*191 : ℕ) = 573 by decide]
    _ = (3-1) * Nat.totient 191 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 191)
    _ = 380 := by rw [tot_191]
private theorem tot_574 : Nat.totient 574 = 240 := by
  calc
    Nat.totient 574 = Nat.totient (2*287) := by rw [show (2*287 : ℕ) = 574 by decide]
    _ = (2-1) * Nat.totient 287 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 287)
    _ = 240 := by rw [tot_287]
private theorem tot_575 : Nat.totient 575 = 440 := by
  calc
    Nat.totient 575 = Nat.totient (5*115) := by rw [show (5*115 : ℕ) = 575 by decide]
    _ = 5 * Nat.totient 115 := Nat.totient_mul_of_dvd (by decide : 5 ∣ 115)
    _ = 440 := by rw [tot_115]
private theorem tot_576 : Nat.totient 576 = 192 := by
  calc
    Nat.totient 576 = Nat.totient (2*288) := by rw [show (2*288 : ℕ) = 576 by decide]
    _ = 2 * Nat.totient 288 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 288)
    _ = 192 := by rw [tot_288]
private theorem tot_577 : Nat.totient 577 = 576 := by
  calc
    Nat.totient 577 = Nat.totient (577*1) := by rw [show (577*1 : ℕ) = 577 by decide]
    _ = (577-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 577) (by decide : ¬ 577 ∣ 1)
    _ = 576 := by rw [tot_1]
private theorem tot_578 : Nat.totient 578 = 272 := by
  calc
    Nat.totient 578 = Nat.totient (2*289) := by rw [show (2*289 : ℕ) = 578 by decide]
    _ = (2-1) * Nat.totient 289 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 289)
    _ = 272 := by rw [tot_289]
private theorem tot_579 : Nat.totient 579 = 384 := by
  calc
    Nat.totient 579 = Nat.totient (3*193) := by rw [show (3*193 : ℕ) = 579 by decide]
    _ = (3-1) * Nat.totient 193 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 193)
    _ = 384 := by rw [tot_193]
private theorem tot_580 : Nat.totient 580 = 224 := by
  calc
    Nat.totient 580 = Nat.totient (2*290) := by rw [show (2*290 : ℕ) = 580 by decide]
    _ = 2 * Nat.totient 290 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 290)
    _ = 224 := by rw [tot_290]
private theorem tot_581 : Nat.totient 581 = 492 := by
  calc
    Nat.totient 581 = Nat.totient (7*83) := by rw [show (7*83 : ℕ) = 581 by decide]
    _ = (7-1) * Nat.totient 83 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) (by decide : ¬ 7 ∣ 83)
    _ = 492 := by rw [tot_83]
private theorem tot_582 : Nat.totient 582 = 192 := by
  calc
    Nat.totient 582 = Nat.totient (2*291) := by rw [show (2*291 : ℕ) = 582 by decide]
    _ = (2-1) * Nat.totient 291 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 291)
    _ = 192 := by rw [tot_291]
private theorem tot_583 : Nat.totient 583 = 520 := by
  calc
    Nat.totient 583 = Nat.totient (11*53) := by rw [show (11*53 : ℕ) = 583 by decide]
    _ = (11-1) * Nat.totient 53 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 11) (by decide : ¬ 11 ∣ 53)
    _ = 520 := by rw [tot_53]
private theorem tot_584 : Nat.totient 584 = 288 := by
  calc
    Nat.totient 584 = Nat.totient (2*292) := by rw [show (2*292 : ℕ) = 584 by decide]
    _ = 2 * Nat.totient 292 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 292)
    _ = 288 := by rw [tot_292]
private theorem tot_585 : Nat.totient 585 = 288 := by
  calc
    Nat.totient 585 = Nat.totient (3*195) := by rw [show (3*195 : ℕ) = 585 by decide]
    _ = 3 * Nat.totient 195 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 195)
    _ = 288 := by rw [tot_195]
private theorem tot_586 : Nat.totient 586 = 292 := by
  calc
    Nat.totient 586 = Nat.totient (2*293) := by rw [show (2*293 : ℕ) = 586 by decide]
    _ = (2-1) * Nat.totient 293 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 293)
    _ = 292 := by rw [tot_293]
private theorem tot_587 : Nat.totient 587 = 586 := by
  calc
    Nat.totient 587 = Nat.totient (587*1) := by rw [show (587*1 : ℕ) = 587 by decide]
    _ = (587-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 587) (by decide : ¬ 587 ∣ 1)
    _ = 586 := by rw [tot_1]
private theorem tot_588 : Nat.totient 588 = 168 := by
  calc
    Nat.totient 588 = Nat.totient (2*294) := by rw [show (2*294 : ℕ) = 588 by decide]
    _ = 2 * Nat.totient 294 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 294)
    _ = 168 := by rw [tot_294]
private theorem tot_589 : Nat.totient 589 = 540 := by
  calc
    Nat.totient 589 = Nat.totient (19*31) := by rw [show (19*31 : ℕ) = 589 by decide]
    _ = (19-1) * Nat.totient 31 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 19) (by decide : ¬ 19 ∣ 31)
    _ = 540 := by rw [tot_31]
private theorem tot_590 : Nat.totient 590 = 232 := by
  calc
    Nat.totient 590 = Nat.totient (2*295) := by rw [show (2*295 : ℕ) = 590 by decide]
    _ = (2-1) * Nat.totient 295 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 295)
    _ = 232 := by rw [tot_295]
private theorem tot_591 : Nat.totient 591 = 392 := by
  calc
    Nat.totient 591 = Nat.totient (3*197) := by rw [show (3*197 : ℕ) = 591 by decide]
    _ = (3-1) * Nat.totient 197 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 197)
    _ = 392 := by rw [tot_197]
private theorem tot_592 : Nat.totient 592 = 288 := by
  calc
    Nat.totient 592 = Nat.totient (2*296) := by rw [show (2*296 : ℕ) = 592 by decide]
    _ = 2 * Nat.totient 296 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 296)
    _ = 288 := by rw [tot_296]
private theorem tot_593 : Nat.totient 593 = 592 := by
  calc
    Nat.totient 593 = Nat.totient (593*1) := by rw [show (593*1 : ℕ) = 593 by decide]
    _ = (593-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 593) (by decide : ¬ 593 ∣ 1)
    _ = 592 := by rw [tot_1]
private theorem tot_594 : Nat.totient 594 = 180 := by
  calc
    Nat.totient 594 = Nat.totient (2*297) := by rw [show (2*297 : ℕ) = 594 by decide]
    _ = (2-1) * Nat.totient 297 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 297)
    _ = 180 := by rw [tot_297]
private theorem tot_595 : Nat.totient 595 = 384 := by
  calc
    Nat.totient 595 = Nat.totient (5*119) := by rw [show (5*119 : ℕ) = 595 by decide]
    _ = (5-1) * Nat.totient 119 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 119)
    _ = 384 := by rw [tot_119]
private theorem tot_596 : Nat.totient 596 = 296 := by
  calc
    Nat.totient 596 = Nat.totient (2*298) := by rw [show (2*298 : ℕ) = 596 by decide]
    _ = 2 * Nat.totient 298 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 298)
    _ = 296 := by rw [tot_298]
private theorem tot_597 : Nat.totient 597 = 396 := by
  calc
    Nat.totient 597 = Nat.totient (3*199) := by rw [show (3*199 : ℕ) = 597 by decide]
    _ = (3-1) * Nat.totient 199 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 199)
    _ = 396 := by rw [tot_199]
private theorem tot_598 : Nat.totient 598 = 264 := by
  calc
    Nat.totient 598 = Nat.totient (2*299) := by rw [show (2*299 : ℕ) = 598 by decide]
    _ = (2-1) * Nat.totient 299 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 299)
    _ = 264 := by rw [tot_299]
private theorem tot_599 : Nat.totient 599 = 598 := by
  calc
    Nat.totient 599 = Nat.totient (599*1) := by rw [show (599*1 : ℕ) = 599 by decide]
    _ = (599-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 599) (by decide : ¬ 599 ∣ 1)
    _ = 598 := by rw [tot_1]
private theorem tot_600 : Nat.totient 600 = 160 := by
  calc
    Nat.totient 600 = Nat.totient (2*300) := by rw [show (2*300 : ℕ) = 600 by decide]
    _ = 2 * Nat.totient 300 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 300)
    _ = 160 := by rw [tot_300]
private theorem tot_601 : Nat.totient 601 = 600 := by
  calc
    Nat.totient 601 = Nat.totient (601*1) := by rw [show (601*1 : ℕ) = 601 by decide]
    _ = (601-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 601) (by decide : ¬ 601 ∣ 1)
    _ = 600 := by rw [tot_1]
private theorem tot_602 : Nat.totient 602 = 252 := by
  calc
    Nat.totient 602 = Nat.totient (2*301) := by rw [show (2*301 : ℕ) = 602 by decide]
    _ = (2-1) * Nat.totient 301 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 301)
    _ = 252 := by rw [tot_301]
private theorem tot_603 : Nat.totient 603 = 396 := by
  calc
    Nat.totient 603 = Nat.totient (3*201) := by rw [show (3*201 : ℕ) = 603 by decide]
    _ = 3 * Nat.totient 201 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 201)
    _ = 396 := by rw [tot_201]
private theorem tot_604 : Nat.totient 604 = 300 := by
  calc
    Nat.totient 604 = Nat.totient (2*302) := by rw [show (2*302 : ℕ) = 604 by decide]
    _ = 2 * Nat.totient 302 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 302)
    _ = 300 := by rw [tot_302]
private theorem tot_605 : Nat.totient 605 = 440 := by
  calc
    Nat.totient 605 = Nat.totient (5*121) := by rw [show (5*121 : ℕ) = 605 by decide]
    _ = (5-1) * Nat.totient 121 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 121)
    _ = 440 := by rw [tot_121]
private theorem tot_606 : Nat.totient 606 = 200 := by
  calc
    Nat.totient 606 = Nat.totient (2*303) := by rw [show (2*303 : ℕ) = 606 by decide]
    _ = (2-1) * Nat.totient 303 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 303)
    _ = 200 := by rw [tot_303]
private theorem tot_607 : Nat.totient 607 = 606 := by
  calc
    Nat.totient 607 = Nat.totient (607*1) := by rw [show (607*1 : ℕ) = 607 by decide]
    _ = (607-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 607) (by decide : ¬ 607 ∣ 1)
    _ = 606 := by rw [tot_1]
private theorem tot_608 : Nat.totient 608 = 288 := by
  calc
    Nat.totient 608 = Nat.totient (2*304) := by rw [show (2*304 : ℕ) = 608 by decide]
    _ = 2 * Nat.totient 304 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 304)
    _ = 288 := by rw [tot_304]
private theorem tot_609 : Nat.totient 609 = 336 := by
  calc
    Nat.totient 609 = Nat.totient (3*203) := by rw [show (3*203 : ℕ) = 609 by decide]
    _ = (3-1) * Nat.totient 203 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 203)
    _ = 336 := by rw [tot_203]
private theorem tot_610 : Nat.totient 610 = 240 := by
  calc
    Nat.totient 610 = Nat.totient (2*305) := by rw [show (2*305 : ℕ) = 610 by decide]
    _ = (2-1) * Nat.totient 305 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 305)
    _ = 240 := by rw [tot_305]
private theorem tot_611 : Nat.totient 611 = 552 := by
  calc
    Nat.totient 611 = Nat.totient (13*47) := by rw [show (13*47 : ℕ) = 611 by decide]
    _ = (13-1) * Nat.totient 47 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 13) (by decide : ¬ 13 ∣ 47)
    _ = 552 := by rw [tot_47]
private theorem tot_612 : Nat.totient 612 = 192 := by
  calc
    Nat.totient 612 = Nat.totient (2*306) := by rw [show (2*306 : ℕ) = 612 by decide]
    _ = 2 * Nat.totient 306 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 306)
    _ = 192 := by rw [tot_306]
private theorem tot_613 : Nat.totient 613 = 612 := by
  calc
    Nat.totient 613 = Nat.totient (613*1) := by rw [show (613*1 : ℕ) = 613 by decide]
    _ = (613-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 613) (by decide : ¬ 613 ∣ 1)
    _ = 612 := by rw [tot_1]
private theorem tot_614 : Nat.totient 614 = 306 := by
  calc
    Nat.totient 614 = Nat.totient (2*307) := by rw [show (2*307 : ℕ) = 614 by decide]
    _ = (2-1) * Nat.totient 307 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 307)
    _ = 306 := by rw [tot_307]
private theorem tot_615 : Nat.totient 615 = 320 := by
  calc
    Nat.totient 615 = Nat.totient (3*205) := by rw [show (3*205 : ℕ) = 615 by decide]
    _ = (3-1) * Nat.totient 205 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 205)
    _ = 320 := by rw [tot_205]
private theorem tot_616 : Nat.totient 616 = 240 := by
  calc
    Nat.totient 616 = Nat.totient (2*308) := by rw [show (2*308 : ℕ) = 616 by decide]
    _ = 2 * Nat.totient 308 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 308)
    _ = 240 := by rw [tot_308]
private theorem tot_617 : Nat.totient 617 = 616 := by
  calc
    Nat.totient 617 = Nat.totient (617*1) := by rw [show (617*1 : ℕ) = 617 by decide]
    _ = (617-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 617) (by decide : ¬ 617 ∣ 1)
    _ = 616 := by rw [tot_1]
private theorem tot_618 : Nat.totient 618 = 204 := by
  calc
    Nat.totient 618 = Nat.totient (2*309) := by rw [show (2*309 : ℕ) = 618 by decide]
    _ = (2-1) * Nat.totient 309 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 309)
    _ = 204 := by rw [tot_309]
private theorem tot_619 : Nat.totient 619 = 618 := by
  calc
    Nat.totient 619 = Nat.totient (619*1) := by rw [show (619*1 : ℕ) = 619 by decide]
    _ = (619-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 619) (by decide : ¬ 619 ∣ 1)
    _ = 618 := by rw [tot_1]
private theorem tot_620 : Nat.totient 620 = 240 := by
  calc
    Nat.totient 620 = Nat.totient (2*310) := by rw [show (2*310 : ℕ) = 620 by decide]
    _ = 2 * Nat.totient 310 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 310)
    _ = 240 := by rw [tot_310]
private theorem tot_621 : Nat.totient 621 = 396 := by
  calc
    Nat.totient 621 = Nat.totient (3*207) := by rw [show (3*207 : ℕ) = 621 by decide]
    _ = 3 * Nat.totient 207 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 207)
    _ = 396 := by rw [tot_207]
private theorem tot_622 : Nat.totient 622 = 310 := by
  calc
    Nat.totient 622 = Nat.totient (2*311) := by rw [show (2*311 : ℕ) = 622 by decide]
    _ = (2-1) * Nat.totient 311 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 311)
    _ = 310 := by rw [tot_311]
private theorem tot_623 : Nat.totient 623 = 528 := by
  calc
    Nat.totient 623 = Nat.totient (7*89) := by rw [show (7*89 : ℕ) = 623 by decide]
    _ = (7-1) * Nat.totient 89 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) (by decide : ¬ 7 ∣ 89)
    _ = 528 := by rw [tot_89]
private theorem tot_624 : Nat.totient 624 = 192 := by
  calc
    Nat.totient 624 = Nat.totient (2*312) := by rw [show (2*312 : ℕ) = 624 by decide]
    _ = 2 * Nat.totient 312 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 312)
    _ = 192 := by rw [tot_312]
private theorem tot_625 : Nat.totient 625 = 500 := by
  calc
    Nat.totient 625 = Nat.totient (5*125) := by rw [show (5*125 : ℕ) = 625 by decide]
    _ = 5 * Nat.totient 125 := Nat.totient_mul_of_dvd (by decide : 5 ∣ 125)
    _ = 500 := by rw [tot_125]
private theorem tot_626 : Nat.totient 626 = 312 := by
  calc
    Nat.totient 626 = Nat.totient (2*313) := by rw [show (2*313 : ℕ) = 626 by decide]
    _ = (2-1) * Nat.totient 313 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 313)
    _ = 312 := by rw [tot_313]
private theorem tot_627 : Nat.totient 627 = 360 := by
  calc
    Nat.totient 627 = Nat.totient (3*209) := by rw [show (3*209 : ℕ) = 627 by decide]
    _ = (3-1) * Nat.totient 209 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 209)
    _ = 360 := by rw [tot_209]
private theorem tot_628 : Nat.totient 628 = 312 := by
  calc
    Nat.totient 628 = Nat.totient (2*314) := by rw [show (2*314 : ℕ) = 628 by decide]
    _ = 2 * Nat.totient 314 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 314)
    _ = 312 := by rw [tot_314]
private theorem tot_629 : Nat.totient 629 = 576 := by
  calc
    Nat.totient 629 = Nat.totient (17*37) := by rw [show (17*37 : ℕ) = 629 by decide]
    _ = (17-1) * Nat.totient 37 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 17) (by decide : ¬ 17 ∣ 37)
    _ = 576 := by rw [tot_37]
private theorem tot_630 : Nat.totient 630 = 144 := by
  calc
    Nat.totient 630 = Nat.totient (2*315) := by rw [show (2*315 : ℕ) = 630 by decide]
    _ = (2-1) * Nat.totient 315 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 315)
    _ = 144 := by rw [tot_315]
private theorem tot_631 : Nat.totient 631 = 630 := by
  calc
    Nat.totient 631 = Nat.totient (631*1) := by rw [show (631*1 : ℕ) = 631 by decide]
    _ = (631-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 631) (by decide : ¬ 631 ∣ 1)
    _ = 630 := by rw [tot_1]
private theorem tot_632 : Nat.totient 632 = 312 := by
  calc
    Nat.totient 632 = Nat.totient (2*316) := by rw [show (2*316 : ℕ) = 632 by decide]
    _ = 2 * Nat.totient 316 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 316)
    _ = 312 := by rw [tot_316]
private theorem tot_633 : Nat.totient 633 = 420 := by
  calc
    Nat.totient 633 = Nat.totient (3*211) := by rw [show (3*211 : ℕ) = 633 by decide]
    _ = (3-1) * Nat.totient 211 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 211)
    _ = 420 := by rw [tot_211]
private theorem tot_634 : Nat.totient 634 = 316 := by
  calc
    Nat.totient 634 = Nat.totient (2*317) := by rw [show (2*317 : ℕ) = 634 by decide]
    _ = (2-1) * Nat.totient 317 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 317)
    _ = 316 := by rw [tot_317]
private theorem tot_635 : Nat.totient 635 = 504 := by
  calc
    Nat.totient 635 = Nat.totient (5*127) := by rw [show (5*127 : ℕ) = 635 by decide]
    _ = (5-1) * Nat.totient 127 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 127)
    _ = 504 := by rw [tot_127]
private theorem tot_636 : Nat.totient 636 = 208 := by
  calc
    Nat.totient 636 = Nat.totient (2*318) := by rw [show (2*318 : ℕ) = 636 by decide]
    _ = 2 * Nat.totient 318 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 318)
    _ = 208 := by rw [tot_318]
private theorem tot_637 : Nat.totient 637 = 504 := by
  calc
    Nat.totient 637 = Nat.totient (7*91) := by rw [show (7*91 : ℕ) = 637 by decide]
    _ = 7 * Nat.totient 91 := Nat.totient_mul_of_dvd (by decide : 7 ∣ 91)
    _ = 504 := by rw [tot_91]
private theorem tot_638 : Nat.totient 638 = 280 := by
  calc
    Nat.totient 638 = Nat.totient (2*319) := by rw [show (2*319 : ℕ) = 638 by decide]
    _ = (2-1) * Nat.totient 319 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 319)
    _ = 280 := by rw [tot_319]
private theorem tot_639 : Nat.totient 639 = 420 := by
  calc
    Nat.totient 639 = Nat.totient (3*213) := by rw [show (3*213 : ℕ) = 639 by decide]
    _ = 3 * Nat.totient 213 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 213)
    _ = 420 := by rw [tot_213]
private theorem tot_640 : Nat.totient 640 = 256 := by
  calc
    Nat.totient 640 = Nat.totient (2*320) := by rw [show (2*320 : ℕ) = 640 by decide]
    _ = 2 * Nat.totient 320 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 320)
    _ = 256 := by rw [tot_320]
private theorem tot_641 : Nat.totient 641 = 640 := by
  calc
    Nat.totient 641 = Nat.totient (641*1) := by rw [show (641*1 : ℕ) = 641 by decide]
    _ = (641-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 641) (by decide : ¬ 641 ∣ 1)
    _ = 640 := by rw [tot_1]
private theorem tot_642 : Nat.totient 642 = 212 := by
  calc
    Nat.totient 642 = Nat.totient (2*321) := by rw [show (2*321 : ℕ) = 642 by decide]
    _ = (2-1) * Nat.totient 321 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 321)
    _ = 212 := by rw [tot_321]
private theorem tot_643 : Nat.totient 643 = 642 := by
  calc
    Nat.totient 643 = Nat.totient (643*1) := by rw [show (643*1 : ℕ) = 643 by decide]
    _ = (643-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 643) (by decide : ¬ 643 ∣ 1)
    _ = 642 := by rw [tot_1]
private theorem tot_644 : Nat.totient 644 = 264 := by
  calc
    Nat.totient 644 = Nat.totient (2*322) := by rw [show (2*322 : ℕ) = 644 by decide]
    _ = 2 * Nat.totient 322 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 322)
    _ = 264 := by rw [tot_322]
private theorem tot_645 : Nat.totient 645 = 336 := by
  calc
    Nat.totient 645 = Nat.totient (3*215) := by rw [show (3*215 : ℕ) = 645 by decide]
    _ = (3-1) * Nat.totient 215 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 215)
    _ = 336 := by rw [tot_215]
private theorem tot_646 : Nat.totient 646 = 288 := by
  calc
    Nat.totient 646 = Nat.totient (2*323) := by rw [show (2*323 : ℕ) = 646 by decide]
    _ = (2-1) * Nat.totient 323 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 323)
    _ = 288 := by rw [tot_323]
private theorem tot_647 : Nat.totient 647 = 646 := by
  calc
    Nat.totient 647 = Nat.totient (647*1) := by rw [show (647*1 : ℕ) = 647 by decide]
    _ = (647-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 647) (by decide : ¬ 647 ∣ 1)
    _ = 646 := by rw [tot_1]
private theorem tot_648 : Nat.totient 648 = 216 := by
  calc
    Nat.totient 648 = Nat.totient (2*324) := by rw [show (2*324 : ℕ) = 648 by decide]
    _ = 2 * Nat.totient 324 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 324)
    _ = 216 := by rw [tot_324]
private theorem tot_649 : Nat.totient 649 = 580 := by
  calc
    Nat.totient 649 = Nat.totient (11*59) := by rw [show (11*59 : ℕ) = 649 by decide]
    _ = (11-1) * Nat.totient 59 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 11) (by decide : ¬ 11 ∣ 59)
    _ = 580 := by rw [tot_59]
private theorem tot_650 : Nat.totient 650 = 240 := by
  calc
    Nat.totient 650 = Nat.totient (2*325) := by rw [show (2*325 : ℕ) = 650 by decide]
    _ = (2-1) * Nat.totient 325 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 325)
    _ = 240 := by rw [tot_325]
private theorem tot_651 : Nat.totient 651 = 360 := by
  calc
    Nat.totient 651 = Nat.totient (3*217) := by rw [show (3*217 : ℕ) = 651 by decide]
    _ = (3-1) * Nat.totient 217 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 217)
    _ = 360 := by rw [tot_217]
private theorem tot_652 : Nat.totient 652 = 324 := by
  calc
    Nat.totient 652 = Nat.totient (2*326) := by rw [show (2*326 : ℕ) = 652 by decide]
    _ = 2 * Nat.totient 326 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 326)
    _ = 324 := by rw [tot_326]
private theorem tot_653 : Nat.totient 653 = 652 := by
  calc
    Nat.totient 653 = Nat.totient (653*1) := by rw [show (653*1 : ℕ) = 653 by decide]
    _ = (653-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 653) (by decide : ¬ 653 ∣ 1)
    _ = 652 := by rw [tot_1]
private theorem tot_654 : Nat.totient 654 = 216 := by
  calc
    Nat.totient 654 = Nat.totient (2*327) := by rw [show (2*327 : ℕ) = 654 by decide]
    _ = (2-1) * Nat.totient 327 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 327)
    _ = 216 := by rw [tot_327]
private theorem tot_655 : Nat.totient 655 = 520 := by
  calc
    Nat.totient 655 = Nat.totient (5*131) := by rw [show (5*131 : ℕ) = 655 by decide]
    _ = (5-1) * Nat.totient 131 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 131)
    _ = 520 := by rw [tot_131]
private theorem tot_656 : Nat.totient 656 = 320 := by
  calc
    Nat.totient 656 = Nat.totient (2*328) := by rw [show (2*328 : ℕ) = 656 by decide]
    _ = 2 * Nat.totient 328 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 328)
    _ = 320 := by rw [tot_328]
private theorem tot_657 : Nat.totient 657 = 432 := by
  calc
    Nat.totient 657 = Nat.totient (3*219) := by rw [show (3*219 : ℕ) = 657 by decide]
    _ = 3 * Nat.totient 219 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 219)
    _ = 432 := by rw [tot_219]
private theorem tot_658 : Nat.totient 658 = 276 := by
  calc
    Nat.totient 658 = Nat.totient (2*329) := by rw [show (2*329 : ℕ) = 658 by decide]
    _ = (2-1) * Nat.totient 329 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 329)
    _ = 276 := by rw [tot_329]
private theorem tot_659 : Nat.totient 659 = 658 := by
  calc
    Nat.totient 659 = Nat.totient (659*1) := by rw [show (659*1 : ℕ) = 659 by decide]
    _ = (659-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 659) (by decide : ¬ 659 ∣ 1)
    _ = 658 := by rw [tot_1]
private theorem tot_660 : Nat.totient 660 = 160 := by
  calc
    Nat.totient 660 = Nat.totient (2*330) := by rw [show (2*330 : ℕ) = 660 by decide]
    _ = 2 * Nat.totient 330 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 330)
    _ = 160 := by rw [tot_330]
private theorem tot_661 : Nat.totient 661 = 660 := by
  calc
    Nat.totient 661 = Nat.totient (661*1) := by rw [show (661*1 : ℕ) = 661 by decide]
    _ = (661-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 661) (by decide : ¬ 661 ∣ 1)
    _ = 660 := by rw [tot_1]
private theorem tot_662 : Nat.totient 662 = 330 := by
  calc
    Nat.totient 662 = Nat.totient (2*331) := by rw [show (2*331 : ℕ) = 662 by decide]
    _ = (2-1) * Nat.totient 331 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 331)
    _ = 330 := by rw [tot_331]
private theorem tot_663 : Nat.totient 663 = 384 := by
  calc
    Nat.totient 663 = Nat.totient (3*221) := by rw [show (3*221 : ℕ) = 663 by decide]
    _ = (3-1) * Nat.totient 221 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 221)
    _ = 384 := by rw [tot_221]
private theorem tot_664 : Nat.totient 664 = 328 := by
  calc
    Nat.totient 664 = Nat.totient (2*332) := by rw [show (2*332 : ℕ) = 664 by decide]
    _ = 2 * Nat.totient 332 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 332)
    _ = 328 := by rw [tot_332]
private theorem tot_665 : Nat.totient 665 = 432 := by
  calc
    Nat.totient 665 = Nat.totient (5*133) := by rw [show (5*133 : ℕ) = 665 by decide]
    _ = (5-1) * Nat.totient 133 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 133)
    _ = 432 := by rw [tot_133]
private theorem tot_666 : Nat.totient 666 = 216 := by
  calc
    Nat.totient 666 = Nat.totient (2*333) := by rw [show (2*333 : ℕ) = 666 by decide]
    _ = (2-1) * Nat.totient 333 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 333)
    _ = 216 := by rw [tot_333]
private theorem tot_667 : Nat.totient 667 = 616 := by
  calc
    Nat.totient 667 = Nat.totient (23*29) := by rw [show (23*29 : ℕ) = 667 by decide]
    _ = (23-1) * Nat.totient 29 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 23) (by decide : ¬ 23 ∣ 29)
    _ = 616 := by rw [tot_29]
private theorem tot_668 : Nat.totient 668 = 332 := by
  calc
    Nat.totient 668 = Nat.totient (2*334) := by rw [show (2*334 : ℕ) = 668 by decide]
    _ = 2 * Nat.totient 334 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 334)
    _ = 332 := by rw [tot_334]
private theorem tot_669 : Nat.totient 669 = 444 := by
  calc
    Nat.totient 669 = Nat.totient (3*223) := by rw [show (3*223 : ℕ) = 669 by decide]
    _ = (3-1) * Nat.totient 223 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 223)
    _ = 444 := by rw [tot_223]
private theorem tot_670 : Nat.totient 670 = 264 := by
  calc
    Nat.totient 670 = Nat.totient (2*335) := by rw [show (2*335 : ℕ) = 670 by decide]
    _ = (2-1) * Nat.totient 335 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 335)
    _ = 264 := by rw [tot_335]
private theorem tot_671 : Nat.totient 671 = 600 := by
  calc
    Nat.totient 671 = Nat.totient (11*61) := by rw [show (11*61 : ℕ) = 671 by decide]
    _ = (11-1) * Nat.totient 61 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 11) (by decide : ¬ 11 ∣ 61)
    _ = 600 := by rw [tot_61]
private theorem tot_672 : Nat.totient 672 = 192 := by
  calc
    Nat.totient 672 = Nat.totient (2*336) := by rw [show (2*336 : ℕ) = 672 by decide]
    _ = 2 * Nat.totient 336 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 336)
    _ = 192 := by rw [tot_336]
private theorem tot_673 : Nat.totient 673 = 672 := by
  calc
    Nat.totient 673 = Nat.totient (673*1) := by rw [show (673*1 : ℕ) = 673 by decide]
    _ = (673-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 673) (by decide : ¬ 673 ∣ 1)
    _ = 672 := by rw [tot_1]
private theorem tot_674 : Nat.totient 674 = 336 := by
  calc
    Nat.totient 674 = Nat.totient (2*337) := by rw [show (2*337 : ℕ) = 674 by decide]
    _ = (2-1) * Nat.totient 337 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 337)
    _ = 336 := by rw [tot_337]
private theorem tot_675 : Nat.totient 675 = 360 := by
  calc
    Nat.totient 675 = Nat.totient (3*225) := by rw [show (3*225 : ℕ) = 675 by decide]
    _ = 3 * Nat.totient 225 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 225)
    _ = 360 := by rw [tot_225]
private theorem tot_676 : Nat.totient 676 = 312 := by
  calc
    Nat.totient 676 = Nat.totient (2*338) := by rw [show (2*338 : ℕ) = 676 by decide]
    _ = 2 * Nat.totient 338 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 338)
    _ = 312 := by rw [tot_338]
private theorem tot_677 : Nat.totient 677 = 676 := by
  calc
    Nat.totient 677 = Nat.totient (677*1) := by rw [show (677*1 : ℕ) = 677 by decide]
    _ = (677-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 677) (by decide : ¬ 677 ∣ 1)
    _ = 676 := by rw [tot_1]
private theorem tot_678 : Nat.totient 678 = 224 := by
  calc
    Nat.totient 678 = Nat.totient (2*339) := by rw [show (2*339 : ℕ) = 678 by decide]
    _ = (2-1) * Nat.totient 339 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 339)
    _ = 224 := by rw [tot_339]
private theorem tot_679 : Nat.totient 679 = 576 := by
  calc
    Nat.totient 679 = Nat.totient (7*97) := by rw [show (7*97 : ℕ) = 679 by decide]
    _ = (7-1) * Nat.totient 97 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) (by decide : ¬ 7 ∣ 97)
    _ = 576 := by rw [tot_97]
private theorem tot_680 : Nat.totient 680 = 256 := by
  calc
    Nat.totient 680 = Nat.totient (2*340) := by rw [show (2*340 : ℕ) = 680 by decide]
    _ = 2 * Nat.totient 340 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 340)
    _ = 256 := by rw [tot_340]
private theorem tot_681 : Nat.totient 681 = 452 := by
  calc
    Nat.totient 681 = Nat.totient (3*227) := by rw [show (3*227 : ℕ) = 681 by decide]
    _ = (3-1) * Nat.totient 227 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 227)
    _ = 452 := by rw [tot_227]
private theorem tot_682 : Nat.totient 682 = 300 := by
  calc
    Nat.totient 682 = Nat.totient (2*341) := by rw [show (2*341 : ℕ) = 682 by decide]
    _ = (2-1) * Nat.totient 341 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 341)
    _ = 300 := by rw [tot_341]
private theorem tot_683 : Nat.totient 683 = 682 := by
  calc
    Nat.totient 683 = Nat.totient (683*1) := by rw [show (683*1 : ℕ) = 683 by decide]
    _ = (683-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 683) (by decide : ¬ 683 ∣ 1)
    _ = 682 := by rw [tot_1]
private theorem tot_684 : Nat.totient 684 = 216 := by
  calc
    Nat.totient 684 = Nat.totient (2*342) := by rw [show (2*342 : ℕ) = 684 by decide]
    _ = 2 * Nat.totient 342 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 342)
    _ = 216 := by rw [tot_342]
private theorem tot_685 : Nat.totient 685 = 544 := by
  calc
    Nat.totient 685 = Nat.totient (5*137) := by rw [show (5*137 : ℕ) = 685 by decide]
    _ = (5-1) * Nat.totient 137 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 137)
    _ = 544 := by rw [tot_137]
private theorem tot_686 : Nat.totient 686 = 294 := by
  calc
    Nat.totient 686 = Nat.totient (2*343) := by rw [show (2*343 : ℕ) = 686 by decide]
    _ = (2-1) * Nat.totient 343 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 343)
    _ = 294 := by rw [tot_343]
private theorem tot_687 : Nat.totient 687 = 456 := by
  calc
    Nat.totient 687 = Nat.totient (3*229) := by rw [show (3*229 : ℕ) = 687 by decide]
    _ = (3-1) * Nat.totient 229 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 229)
    _ = 456 := by rw [tot_229]
private theorem tot_688 : Nat.totient 688 = 336 := by
  calc
    Nat.totient 688 = Nat.totient (2*344) := by rw [show (2*344 : ℕ) = 688 by decide]
    _ = 2 * Nat.totient 344 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 344)
    _ = 336 := by rw [tot_344]
private theorem tot_689 : Nat.totient 689 = 624 := by
  calc
    Nat.totient 689 = Nat.totient (13*53) := by rw [show (13*53 : ℕ) = 689 by decide]
    _ = (13-1) * Nat.totient 53 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 13) (by decide : ¬ 13 ∣ 53)
    _ = 624 := by rw [tot_53]
private theorem tot_690 : Nat.totient 690 = 176 := by
  calc
    Nat.totient 690 = Nat.totient (2*345) := by rw [show (2*345 : ℕ) = 690 by decide]
    _ = (2-1) * Nat.totient 345 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 345)
    _ = 176 := by rw [tot_345]
private theorem tot_691 : Nat.totient 691 = 690 := by
  calc
    Nat.totient 691 = Nat.totient (691*1) := by rw [show (691*1 : ℕ) = 691 by decide]
    _ = (691-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 691) (by decide : ¬ 691 ∣ 1)
    _ = 690 := by rw [tot_1]
private theorem tot_692 : Nat.totient 692 = 344 := by
  calc
    Nat.totient 692 = Nat.totient (2*346) := by rw [show (2*346 : ℕ) = 692 by decide]
    _ = 2 * Nat.totient 346 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 346)
    _ = 344 := by rw [tot_346]
private theorem tot_693 : Nat.totient 693 = 360 := by
  calc
    Nat.totient 693 = Nat.totient (3*231) := by rw [show (3*231 : ℕ) = 693 by decide]
    _ = 3 * Nat.totient 231 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 231)
    _ = 360 := by rw [tot_231]
private theorem tot_694 : Nat.totient 694 = 346 := by
  calc
    Nat.totient 694 = Nat.totient (2*347) := by rw [show (2*347 : ℕ) = 694 by decide]
    _ = (2-1) * Nat.totient 347 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 347)
    _ = 346 := by rw [tot_347]
private theorem tot_695 : Nat.totient 695 = 552 := by
  calc
    Nat.totient 695 = Nat.totient (5*139) := by rw [show (5*139 : ℕ) = 695 by decide]
    _ = (5-1) * Nat.totient 139 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 139)
    _ = 552 := by rw [tot_139]
private theorem tot_696 : Nat.totient 696 = 224 := by
  calc
    Nat.totient 696 = Nat.totient (2*348) := by rw [show (2*348 : ℕ) = 696 by decide]
    _ = 2 * Nat.totient 348 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 348)
    _ = 224 := by rw [tot_348]
private theorem tot_697 : Nat.totient 697 = 640 := by
  calc
    Nat.totient 697 = Nat.totient (17*41) := by rw [show (17*41 : ℕ) = 697 by decide]
    _ = (17-1) * Nat.totient 41 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 17) (by decide : ¬ 17 ∣ 41)
    _ = 640 := by rw [tot_41]
private theorem tot_698 : Nat.totient 698 = 348 := by
  calc
    Nat.totient 698 = Nat.totient (2*349) := by rw [show (2*349 : ℕ) = 698 by decide]
    _ = (2-1) * Nat.totient 349 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 349)
    _ = 348 := by rw [tot_349]
private theorem tot_699 : Nat.totient 699 = 464 := by
  calc
    Nat.totient 699 = Nat.totient (3*233) := by rw [show (3*233 : ℕ) = 699 by decide]
    _ = (3-1) * Nat.totient 233 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 233)
    _ = 464 := by rw [tot_233]
private theorem tot_700 : Nat.totient 700 = 240 := by
  calc
    Nat.totient 700 = Nat.totient (2*350) := by rw [show (2*350 : ℕ) = 700 by decide]
    _ = 2 * Nat.totient 350 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 350)
    _ = 240 := by rw [tot_350]
private theorem tot_701 : Nat.totient 701 = 700 := by
  calc
    Nat.totient 701 = Nat.totient (701*1) := by rw [show (701*1 : ℕ) = 701 by decide]
    _ = (701-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 701) (by decide : ¬ 701 ∣ 1)
    _ = 700 := by rw [tot_1]
private theorem tot_702 : Nat.totient 702 = 216 := by
  calc
    Nat.totient 702 = Nat.totient (2*351) := by rw [show (2*351 : ℕ) = 702 by decide]
    _ = (2-1) * Nat.totient 351 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 351)
    _ = 216 := by rw [tot_351]
private theorem tot_703 : Nat.totient 703 = 648 := by
  calc
    Nat.totient 703 = Nat.totient (19*37) := by rw [show (19*37 : ℕ) = 703 by decide]
    _ = (19-1) * Nat.totient 37 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 19) (by decide : ¬ 19 ∣ 37)
    _ = 648 := by rw [tot_37]
private theorem tot_704 : Nat.totient 704 = 320 := by
  calc
    Nat.totient 704 = Nat.totient (2*352) := by rw [show (2*352 : ℕ) = 704 by decide]
    _ = 2 * Nat.totient 352 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 352)
    _ = 320 := by rw [tot_352]
private theorem tot_705 : Nat.totient 705 = 368 := by
  calc
    Nat.totient 705 = Nat.totient (3*235) := by rw [show (3*235 : ℕ) = 705 by decide]
    _ = (3-1) * Nat.totient 235 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 235)
    _ = 368 := by rw [tot_235]
private theorem tot_706 : Nat.totient 706 = 352 := by
  calc
    Nat.totient 706 = Nat.totient (2*353) := by rw [show (2*353 : ℕ) = 706 by decide]
    _ = (2-1) * Nat.totient 353 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 353)
    _ = 352 := by rw [tot_353]
private theorem tot_707 : Nat.totient 707 = 600 := by
  calc
    Nat.totient 707 = Nat.totient (7*101) := by rw [show (7*101 : ℕ) = 707 by decide]
    _ = (7-1) * Nat.totient 101 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) (by decide : ¬ 7 ∣ 101)
    _ = 600 := by rw [tot_101]
private theorem tot_708 : Nat.totient 708 = 232 := by
  calc
    Nat.totient 708 = Nat.totient (2*354) := by rw [show (2*354 : ℕ) = 708 by decide]
    _ = 2 * Nat.totient 354 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 354)
    _ = 232 := by rw [tot_354]
private theorem tot_709 : Nat.totient 709 = 708 := by
  calc
    Nat.totient 709 = Nat.totient (709*1) := by rw [show (709*1 : ℕ) = 709 by decide]
    _ = (709-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 709) (by decide : ¬ 709 ∣ 1)
    _ = 708 := by rw [tot_1]
private theorem tot_710 : Nat.totient 710 = 280 := by
  calc
    Nat.totient 710 = Nat.totient (2*355) := by rw [show (2*355 : ℕ) = 710 by decide]
    _ = (2-1) * Nat.totient 355 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 355)
    _ = 280 := by rw [tot_355]
private theorem tot_711 : Nat.totient 711 = 468 := by
  calc
    Nat.totient 711 = Nat.totient (3*237) := by rw [show (3*237 : ℕ) = 711 by decide]
    _ = 3 * Nat.totient 237 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 237)
    _ = 468 := by rw [tot_237]
private theorem tot_712 : Nat.totient 712 = 352 := by
  calc
    Nat.totient 712 = Nat.totient (2*356) := by rw [show (2*356 : ℕ) = 712 by decide]
    _ = 2 * Nat.totient 356 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 356)
    _ = 352 := by rw [tot_356]
private theorem tot_713 : Nat.totient 713 = 660 := by
  calc
    Nat.totient 713 = Nat.totient (23*31) := by rw [show (23*31 : ℕ) = 713 by decide]
    _ = (23-1) * Nat.totient 31 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 23) (by decide : ¬ 23 ∣ 31)
    _ = 660 := by rw [tot_31]
private theorem tot_714 : Nat.totient 714 = 192 := by
  calc
    Nat.totient 714 = Nat.totient (2*357) := by rw [show (2*357 : ℕ) = 714 by decide]
    _ = (2-1) * Nat.totient 357 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 357)
    _ = 192 := by rw [tot_357]
private theorem tot_715 : Nat.totient 715 = 480 := by
  calc
    Nat.totient 715 = Nat.totient (5*143) := by rw [show (5*143 : ℕ) = 715 by decide]
    _ = (5-1) * Nat.totient 143 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 143)
    _ = 480 := by rw [tot_143]
private theorem tot_716 : Nat.totient 716 = 356 := by
  calc
    Nat.totient 716 = Nat.totient (2*358) := by rw [show (2*358 : ℕ) = 716 by decide]
    _ = 2 * Nat.totient 358 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 358)
    _ = 356 := by rw [tot_358]
private theorem tot_717 : Nat.totient 717 = 476 := by
  calc
    Nat.totient 717 = Nat.totient (3*239) := by rw [show (3*239 : ℕ) = 717 by decide]
    _ = (3-1) * Nat.totient 239 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 239)
    _ = 476 := by rw [tot_239]
private theorem tot_718 : Nat.totient 718 = 358 := by
  calc
    Nat.totient 718 = Nat.totient (2*359) := by rw [show (2*359 : ℕ) = 718 by decide]
    _ = (2-1) * Nat.totient 359 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 359)
    _ = 358 := by rw [tot_359]
private theorem tot_719 : Nat.totient 719 = 718 := by
  calc
    Nat.totient 719 = Nat.totient (719*1) := by rw [show (719*1 : ℕ) = 719 by decide]
    _ = (719-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 719) (by decide : ¬ 719 ∣ 1)
    _ = 718 := by rw [tot_1]
private theorem tot_720 : Nat.totient 720 = 192 := by
  calc
    Nat.totient 720 = Nat.totient (2*360) := by rw [show (2*360 : ℕ) = 720 by decide]
    _ = 2 * Nat.totient 360 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 360)
    _ = 192 := by rw [tot_360]
private theorem tot_721 : Nat.totient 721 = 612 := by
  calc
    Nat.totient 721 = Nat.totient (7*103) := by rw [show (7*103 : ℕ) = 721 by decide]
    _ = (7-1) * Nat.totient 103 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) (by decide : ¬ 7 ∣ 103)
    _ = 612 := by rw [tot_103]
private theorem tot_722 : Nat.totient 722 = 342 := by
  calc
    Nat.totient 722 = Nat.totient (2*361) := by rw [show (2*361 : ℕ) = 722 by decide]
    _ = (2-1) * Nat.totient 361 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 361)
    _ = 342 := by rw [tot_361]
private theorem tot_723 : Nat.totient 723 = 480 := by
  calc
    Nat.totient 723 = Nat.totient (3*241) := by rw [show (3*241 : ℕ) = 723 by decide]
    _ = (3-1) * Nat.totient 241 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 241)
    _ = 480 := by rw [tot_241]
private theorem tot_724 : Nat.totient 724 = 360 := by
  calc
    Nat.totient 724 = Nat.totient (2*362) := by rw [show (2*362 : ℕ) = 724 by decide]
    _ = 2 * Nat.totient 362 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 362)
    _ = 360 := by rw [tot_362]
private theorem tot_725 : Nat.totient 725 = 560 := by
  calc
    Nat.totient 725 = Nat.totient (5*145) := by rw [show (5*145 : ℕ) = 725 by decide]
    _ = 5 * Nat.totient 145 := Nat.totient_mul_of_dvd (by decide : 5 ∣ 145)
    _ = 560 := by rw [tot_145]
private theorem tot_726 : Nat.totient 726 = 220 := by
  calc
    Nat.totient 726 = Nat.totient (2*363) := by rw [show (2*363 : ℕ) = 726 by decide]
    _ = (2-1) * Nat.totient 363 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 363)
    _ = 220 := by rw [tot_363]
private theorem tot_727 : Nat.totient 727 = 726 := by
  calc
    Nat.totient 727 = Nat.totient (727*1) := by rw [show (727*1 : ℕ) = 727 by decide]
    _ = (727-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 727) (by decide : ¬ 727 ∣ 1)
    _ = 726 := by rw [tot_1]
private theorem tot_728 : Nat.totient 728 = 288 := by
  calc
    Nat.totient 728 = Nat.totient (2*364) := by rw [show (2*364 : ℕ) = 728 by decide]
    _ = 2 * Nat.totient 364 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 364)
    _ = 288 := by rw [tot_364]
private theorem tot_729 : Nat.totient 729 = 486 := by
  calc
    Nat.totient 729 = Nat.totient (3*243) := by rw [show (3*243 : ℕ) = 729 by decide]
    _ = 3 * Nat.totient 243 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 243)
    _ = 486 := by rw [tot_243]
private theorem tot_730 : Nat.totient 730 = 288 := by
  calc
    Nat.totient 730 = Nat.totient (2*365) := by rw [show (2*365 : ℕ) = 730 by decide]
    _ = (2-1) * Nat.totient 365 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 365)
    _ = 288 := by rw [tot_365]
private theorem tot_731 : Nat.totient 731 = 672 := by
  calc
    Nat.totient 731 = Nat.totient (17*43) := by rw [show (17*43 : ℕ) = 731 by decide]
    _ = (17-1) * Nat.totient 43 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 17) (by decide : ¬ 17 ∣ 43)
    _ = 672 := by rw [tot_43]
private theorem tot_732 : Nat.totient 732 = 240 := by
  calc
    Nat.totient 732 = Nat.totient (2*366) := by rw [show (2*366 : ℕ) = 732 by decide]
    _ = 2 * Nat.totient 366 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 366)
    _ = 240 := by rw [tot_366]
private theorem tot_733 : Nat.totient 733 = 732 := by
  calc
    Nat.totient 733 = Nat.totient (733*1) := by rw [show (733*1 : ℕ) = 733 by decide]
    _ = (733-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 733) (by decide : ¬ 733 ∣ 1)
    _ = 732 := by rw [tot_1]
private theorem tot_734 : Nat.totient 734 = 366 := by
  calc
    Nat.totient 734 = Nat.totient (2*367) := by rw [show (2*367 : ℕ) = 734 by decide]
    _ = (2-1) * Nat.totient 367 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 367)
    _ = 366 := by rw [tot_367]
private theorem tot_735 : Nat.totient 735 = 336 := by
  calc
    Nat.totient 735 = Nat.totient (3*245) := by rw [show (3*245 : ℕ) = 735 by decide]
    _ = (3-1) * Nat.totient 245 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 245)
    _ = 336 := by rw [tot_245]
private theorem tot_736 : Nat.totient 736 = 352 := by
  calc
    Nat.totient 736 = Nat.totient (2*368) := by rw [show (2*368 : ℕ) = 736 by decide]
    _ = 2 * Nat.totient 368 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 368)
    _ = 352 := by rw [tot_368]
private theorem tot_737 : Nat.totient 737 = 660 := by
  calc
    Nat.totient 737 = Nat.totient (11*67) := by rw [show (11*67 : ℕ) = 737 by decide]
    _ = (11-1) * Nat.totient 67 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 11) (by decide : ¬ 11 ∣ 67)
    _ = 660 := by rw [tot_67]
private theorem tot_738 : Nat.totient 738 = 240 := by
  calc
    Nat.totient 738 = Nat.totient (2*369) := by rw [show (2*369 : ℕ) = 738 by decide]
    _ = (2-1) * Nat.totient 369 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 369)
    _ = 240 := by rw [tot_369]
private theorem tot_739 : Nat.totient 739 = 738 := by
  calc
    Nat.totient 739 = Nat.totient (739*1) := by rw [show (739*1 : ℕ) = 739 by decide]
    _ = (739-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 739) (by decide : ¬ 739 ∣ 1)
    _ = 738 := by rw [tot_1]
private theorem tot_740 : Nat.totient 740 = 288 := by
  calc
    Nat.totient 740 = Nat.totient (2*370) := by rw [show (2*370 : ℕ) = 740 by decide]
    _ = 2 * Nat.totient 370 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 370)
    _ = 288 := by rw [tot_370]
private theorem tot_741 : Nat.totient 741 = 432 := by
  calc
    Nat.totient 741 = Nat.totient (3*247) := by rw [show (3*247 : ℕ) = 741 by decide]
    _ = (3-1) * Nat.totient 247 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 247)
    _ = 432 := by rw [tot_247]
private theorem tot_742 : Nat.totient 742 = 312 := by
  calc
    Nat.totient 742 = Nat.totient (2*371) := by rw [show (2*371 : ℕ) = 742 by decide]
    _ = (2-1) * Nat.totient 371 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 371)
    _ = 312 := by rw [tot_371]
private theorem tot_743 : Nat.totient 743 = 742 := by
  calc
    Nat.totient 743 = Nat.totient (743*1) := by rw [show (743*1 : ℕ) = 743 by decide]
    _ = (743-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 743) (by decide : ¬ 743 ∣ 1)
    _ = 742 := by rw [tot_1]
private theorem tot_744 : Nat.totient 744 = 240 := by
  calc
    Nat.totient 744 = Nat.totient (2*372) := by rw [show (2*372 : ℕ) = 744 by decide]
    _ = 2 * Nat.totient 372 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 372)
    _ = 240 := by rw [tot_372]
private theorem tot_745 : Nat.totient 745 = 592 := by
  calc
    Nat.totient 745 = Nat.totient (5*149) := by rw [show (5*149 : ℕ) = 745 by decide]
    _ = (5-1) * Nat.totient 149 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 149)
    _ = 592 := by rw [tot_149]
private theorem tot_746 : Nat.totient 746 = 372 := by
  calc
    Nat.totient 746 = Nat.totient (2*373) := by rw [show (2*373 : ℕ) = 746 by decide]
    _ = (2-1) * Nat.totient 373 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 373)
    _ = 372 := by rw [tot_373]
private theorem tot_747 : Nat.totient 747 = 492 := by
  calc
    Nat.totient 747 = Nat.totient (3*249) := by rw [show (3*249 : ℕ) = 747 by decide]
    _ = 3 * Nat.totient 249 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 249)
    _ = 492 := by rw [tot_249]
private theorem tot_748 : Nat.totient 748 = 320 := by
  calc
    Nat.totient 748 = Nat.totient (2*374) := by rw [show (2*374 : ℕ) = 748 by decide]
    _ = 2 * Nat.totient 374 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 374)
    _ = 320 := by rw [tot_374]
private theorem tot_749 : Nat.totient 749 = 636 := by
  calc
    Nat.totient 749 = Nat.totient (7*107) := by rw [show (7*107 : ℕ) = 749 by decide]
    _ = (7-1) * Nat.totient 107 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) (by decide : ¬ 7 ∣ 107)
    _ = 636 := by rw [tot_107]
private theorem tot_750 : Nat.totient 750 = 200 := by
  calc
    Nat.totient 750 = Nat.totient (2*375) := by rw [show (2*375 : ℕ) = 750 by decide]
    _ = (2-1) * Nat.totient 375 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 375)
    _ = 200 := by rw [tot_375]
private theorem tot_751 : Nat.totient 751 = 750 := by
  calc
    Nat.totient 751 = Nat.totient (751*1) := by rw [show (751*1 : ℕ) = 751 by decide]
    _ = (751-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 751) (by decide : ¬ 751 ∣ 1)
    _ = 750 := by rw [tot_1]
private theorem tot_752 : Nat.totient 752 = 368 := by
  calc
    Nat.totient 752 = Nat.totient (2*376) := by rw [show (2*376 : ℕ) = 752 by decide]
    _ = 2 * Nat.totient 376 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 376)
    _ = 368 := by rw [tot_376]
private theorem tot_753 : Nat.totient 753 = 500 := by
  calc
    Nat.totient 753 = Nat.totient (3*251) := by rw [show (3*251 : ℕ) = 753 by decide]
    _ = (3-1) * Nat.totient 251 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 251)
    _ = 500 := by rw [tot_251]
private theorem tot_754 : Nat.totient 754 = 336 := by
  calc
    Nat.totient 754 = Nat.totient (2*377) := by rw [show (2*377 : ℕ) = 754 by decide]
    _ = (2-1) * Nat.totient 377 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 377)
    _ = 336 := by rw [tot_377]
private theorem tot_755 : Nat.totient 755 = 600 := by
  calc
    Nat.totient 755 = Nat.totient (5*151) := by rw [show (5*151 : ℕ) = 755 by decide]
    _ = (5-1) * Nat.totient 151 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 151)
    _ = 600 := by rw [tot_151]
private theorem tot_756 : Nat.totient 756 = 216 := by
  calc
    Nat.totient 756 = Nat.totient (2*378) := by rw [show (2*378 : ℕ) = 756 by decide]
    _ = 2 * Nat.totient 378 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 378)
    _ = 216 := by rw [tot_378]
private theorem tot_757 : Nat.totient 757 = 756 := by
  calc
    Nat.totient 757 = Nat.totient (757*1) := by rw [show (757*1 : ℕ) = 757 by decide]
    _ = (757-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 757) (by decide : ¬ 757 ∣ 1)
    _ = 756 := by rw [tot_1]
private theorem tot_758 : Nat.totient 758 = 378 := by
  calc
    Nat.totient 758 = Nat.totient (2*379) := by rw [show (2*379 : ℕ) = 758 by decide]
    _ = (2-1) * Nat.totient 379 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 379)
    _ = 378 := by rw [tot_379]
private theorem tot_759 : Nat.totient 759 = 440 := by
  calc
    Nat.totient 759 = Nat.totient (3*253) := by rw [show (3*253 : ℕ) = 759 by decide]
    _ = (3-1) * Nat.totient 253 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 253)
    _ = 440 := by rw [tot_253]
private theorem tot_760 : Nat.totient 760 = 288 := by
  calc
    Nat.totient 760 = Nat.totient (2*380) := by rw [show (2*380 : ℕ) = 760 by decide]
    _ = 2 * Nat.totient 380 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 380)
    _ = 288 := by rw [tot_380]
private theorem tot_761 : Nat.totient 761 = 760 := by
  calc
    Nat.totient 761 = Nat.totient (761*1) := by rw [show (761*1 : ℕ) = 761 by decide]
    _ = (761-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 761) (by decide : ¬ 761 ∣ 1)
    _ = 760 := by rw [tot_1]
private theorem tot_762 : Nat.totient 762 = 252 := by
  calc
    Nat.totient 762 = Nat.totient (2*381) := by rw [show (2*381 : ℕ) = 762 by decide]
    _ = (2-1) * Nat.totient 381 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 381)
    _ = 252 := by rw [tot_381]
private theorem tot_763 : Nat.totient 763 = 648 := by
  calc
    Nat.totient 763 = Nat.totient (7*109) := by rw [show (7*109 : ℕ) = 763 by decide]
    _ = (7-1) * Nat.totient 109 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) (by decide : ¬ 7 ∣ 109)
    _ = 648 := by rw [tot_109]
private theorem tot_764 : Nat.totient 764 = 380 := by
  calc
    Nat.totient 764 = Nat.totient (2*382) := by rw [show (2*382 : ℕ) = 764 by decide]
    _ = 2 * Nat.totient 382 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 382)
    _ = 380 := by rw [tot_382]
private theorem tot_765 : Nat.totient 765 = 384 := by
  calc
    Nat.totient 765 = Nat.totient (3*255) := by rw [show (3*255 : ℕ) = 765 by decide]
    _ = 3 * Nat.totient 255 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 255)
    _ = 384 := by rw [tot_255]
private theorem tot_766 : Nat.totient 766 = 382 := by
  calc
    Nat.totient 766 = Nat.totient (2*383) := by rw [show (2*383 : ℕ) = 766 by decide]
    _ = (2-1) * Nat.totient 383 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 383)
    _ = 382 := by rw [tot_383]
private theorem tot_767 : Nat.totient 767 = 696 := by
  calc
    Nat.totient 767 = Nat.totient (13*59) := by rw [show (13*59 : ℕ) = 767 by decide]
    _ = (13-1) * Nat.totient 59 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 13) (by decide : ¬ 13 ∣ 59)
    _ = 696 := by rw [tot_59]
private theorem tot_768 : Nat.totient 768 = 256 := by
  calc
    Nat.totient 768 = Nat.totient (2*384) := by rw [show (2*384 : ℕ) = 768 by decide]
    _ = 2 * Nat.totient 384 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 384)
    _ = 256 := by rw [tot_384]
private theorem tot_769 : Nat.totient 769 = 768 := by
  calc
    Nat.totient 769 = Nat.totient (769*1) := by rw [show (769*1 : ℕ) = 769 by decide]
    _ = (769-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 769) (by decide : ¬ 769 ∣ 1)
    _ = 768 := by rw [tot_1]
private theorem tot_770 : Nat.totient 770 = 240 := by
  calc
    Nat.totient 770 = Nat.totient (2*385) := by rw [show (2*385 : ℕ) = 770 by decide]
    _ = (2-1) * Nat.totient 385 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 385)
    _ = 240 := by rw [tot_385]
private theorem tot_771 : Nat.totient 771 = 512 := by
  calc
    Nat.totient 771 = Nat.totient (3*257) := by rw [show (3*257 : ℕ) = 771 by decide]
    _ = (3-1) * Nat.totient 257 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 257)
    _ = 512 := by rw [tot_257]
private theorem tot_772 : Nat.totient 772 = 384 := by
  calc
    Nat.totient 772 = Nat.totient (2*386) := by rw [show (2*386 : ℕ) = 772 by decide]
    _ = 2 * Nat.totient 386 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 386)
    _ = 384 := by rw [tot_386]
private theorem tot_773 : Nat.totient 773 = 772 := by
  calc
    Nat.totient 773 = Nat.totient (773*1) := by rw [show (773*1 : ℕ) = 773 by decide]
    _ = (773-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 773) (by decide : ¬ 773 ∣ 1)
    _ = 772 := by rw [tot_1]
private theorem tot_774 : Nat.totient 774 = 252 := by
  calc
    Nat.totient 774 = Nat.totient (2*387) := by rw [show (2*387 : ℕ) = 774 by decide]
    _ = (2-1) * Nat.totient 387 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 387)
    _ = 252 := by rw [tot_387]
private theorem tot_775 : Nat.totient 775 = 600 := by
  calc
    Nat.totient 775 = Nat.totient (5*155) := by rw [show (5*155 : ℕ) = 775 by decide]
    _ = 5 * Nat.totient 155 := Nat.totient_mul_of_dvd (by decide : 5 ∣ 155)
    _ = 600 := by rw [tot_155]
private theorem tot_776 : Nat.totient 776 = 384 := by
  calc
    Nat.totient 776 = Nat.totient (2*388) := by rw [show (2*388 : ℕ) = 776 by decide]
    _ = 2 * Nat.totient 388 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 388)
    _ = 384 := by rw [tot_388]
private theorem tot_777 : Nat.totient 777 = 432 := by
  calc
    Nat.totient 777 = Nat.totient (3*259) := by rw [show (3*259 : ℕ) = 777 by decide]
    _ = (3-1) * Nat.totient 259 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 259)
    _ = 432 := by rw [tot_259]
private theorem tot_778 : Nat.totient 778 = 388 := by
  calc
    Nat.totient 778 = Nat.totient (2*389) := by rw [show (2*389 : ℕ) = 778 by decide]
    _ = (2-1) * Nat.totient 389 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 389)
    _ = 388 := by rw [tot_389]
private theorem tot_779 : Nat.totient 779 = 720 := by
  calc
    Nat.totient 779 = Nat.totient (19*41) := by rw [show (19*41 : ℕ) = 779 by decide]
    _ = (19-1) * Nat.totient 41 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 19) (by decide : ¬ 19 ∣ 41)
    _ = 720 := by rw [tot_41]
private theorem tot_780 : Nat.totient 780 = 192 := by
  calc
    Nat.totient 780 = Nat.totient (2*390) := by rw [show (2*390 : ℕ) = 780 by decide]
    _ = 2 * Nat.totient 390 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 390)
    _ = 192 := by rw [tot_390]
private theorem tot_781 : Nat.totient 781 = 700 := by
  calc
    Nat.totient 781 = Nat.totient (11*71) := by rw [show (11*71 : ℕ) = 781 by decide]
    _ = (11-1) * Nat.totient 71 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 11) (by decide : ¬ 11 ∣ 71)
    _ = 700 := by rw [tot_71]
private theorem tot_782 : Nat.totient 782 = 352 := by
  calc
    Nat.totient 782 = Nat.totient (2*391) := by rw [show (2*391 : ℕ) = 782 by decide]
    _ = (2-1) * Nat.totient 391 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 391)
    _ = 352 := by rw [tot_391]
private theorem tot_783 : Nat.totient 783 = 504 := by
  calc
    Nat.totient 783 = Nat.totient (3*261) := by rw [show (3*261 : ℕ) = 783 by decide]
    _ = 3 * Nat.totient 261 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 261)
    _ = 504 := by rw [tot_261]
private theorem tot_784 : Nat.totient 784 = 336 := by
  calc
    Nat.totient 784 = Nat.totient (2*392) := by rw [show (2*392 : ℕ) = 784 by decide]
    _ = 2 * Nat.totient 392 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 392)
    _ = 336 := by rw [tot_392]
private theorem tot_785 : Nat.totient 785 = 624 := by
  calc
    Nat.totient 785 = Nat.totient (5*157) := by rw [show (5*157 : ℕ) = 785 by decide]
    _ = (5-1) * Nat.totient 157 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 157)
    _ = 624 := by rw [tot_157]
private theorem tot_786 : Nat.totient 786 = 260 := by
  calc
    Nat.totient 786 = Nat.totient (2*393) := by rw [show (2*393 : ℕ) = 786 by decide]
    _ = (2-1) * Nat.totient 393 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 393)
    _ = 260 := by rw [tot_393]
private theorem tot_787 : Nat.totient 787 = 786 := by
  calc
    Nat.totient 787 = Nat.totient (787*1) := by rw [show (787*1 : ℕ) = 787 by decide]
    _ = (787-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 787) (by decide : ¬ 787 ∣ 1)
    _ = 786 := by rw [tot_1]
private theorem tot_788 : Nat.totient 788 = 392 := by
  calc
    Nat.totient 788 = Nat.totient (2*394) := by rw [show (2*394 : ℕ) = 788 by decide]
    _ = 2 * Nat.totient 394 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 394)
    _ = 392 := by rw [tot_394]
private theorem tot_789 : Nat.totient 789 = 524 := by
  calc
    Nat.totient 789 = Nat.totient (3*263) := by rw [show (3*263 : ℕ) = 789 by decide]
    _ = (3-1) * Nat.totient 263 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 263)
    _ = 524 := by rw [tot_263]
private theorem tot_790 : Nat.totient 790 = 312 := by
  calc
    Nat.totient 790 = Nat.totient (2*395) := by rw [show (2*395 : ℕ) = 790 by decide]
    _ = (2-1) * Nat.totient 395 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 395)
    _ = 312 := by rw [tot_395]
private theorem tot_791 : Nat.totient 791 = 672 := by
  calc
    Nat.totient 791 = Nat.totient (7*113) := by rw [show (7*113 : ℕ) = 791 by decide]
    _ = (7-1) * Nat.totient 113 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) (by decide : ¬ 7 ∣ 113)
    _ = 672 := by rw [tot_113]
private theorem tot_792 : Nat.totient 792 = 240 := by
  calc
    Nat.totient 792 = Nat.totient (2*396) := by rw [show (2*396 : ℕ) = 792 by decide]
    _ = 2 * Nat.totient 396 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 396)
    _ = 240 := by rw [tot_396]
private theorem tot_793 : Nat.totient 793 = 720 := by
  calc
    Nat.totient 793 = Nat.totient (13*61) := by rw [show (13*61 : ℕ) = 793 by decide]
    _ = (13-1) * Nat.totient 61 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 13) (by decide : ¬ 13 ∣ 61)
    _ = 720 := by rw [tot_61]
private theorem tot_794 : Nat.totient 794 = 396 := by
  calc
    Nat.totient 794 = Nat.totient (2*397) := by rw [show (2*397 : ℕ) = 794 by decide]
    _ = (2-1) * Nat.totient 397 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 397)
    _ = 396 := by rw [tot_397]
private theorem tot_795 : Nat.totient 795 = 416 := by
  calc
    Nat.totient 795 = Nat.totient (3*265) := by rw [show (3*265 : ℕ) = 795 by decide]
    _ = (3-1) * Nat.totient 265 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 265)
    _ = 416 := by rw [tot_265]
private theorem tot_796 : Nat.totient 796 = 396 := by
  calc
    Nat.totient 796 = Nat.totient (2*398) := by rw [show (2*398 : ℕ) = 796 by decide]
    _ = 2 * Nat.totient 398 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 398)
    _ = 396 := by rw [tot_398]
private theorem tot_797 : Nat.totient 797 = 796 := by
  calc
    Nat.totient 797 = Nat.totient (797*1) := by rw [show (797*1 : ℕ) = 797 by decide]
    _ = (797-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 797) (by decide : ¬ 797 ∣ 1)
    _ = 796 := by rw [tot_1]
private theorem tot_798 : Nat.totient 798 = 216 := by
  calc
    Nat.totient 798 = Nat.totient (2*399) := by rw [show (2*399 : ℕ) = 798 by decide]
    _ = (2-1) * Nat.totient 399 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 399)
    _ = 216 := by rw [tot_399]
private theorem tot_799 : Nat.totient 799 = 736 := by
  calc
    Nat.totient 799 = Nat.totient (17*47) := by rw [show (17*47 : ℕ) = 799 by decide]
    _ = (17-1) * Nat.totient 47 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 17) (by decide : ¬ 17 ∣ 47)
    _ = 736 := by rw [tot_47]
private theorem tot_800 : Nat.totient 800 = 320 := by
  calc
    Nat.totient 800 = Nat.totient (2*400) := by rw [show (2*400 : ℕ) = 800 by decide]
    _ = 2 * Nat.totient 400 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 400)
    _ = 320 := by rw [tot_400]
private theorem tot_801 : Nat.totient 801 = 528 := by
  calc
    Nat.totient 801 = Nat.totient (3*267) := by rw [show (3*267 : ℕ) = 801 by decide]
    _ = 3 * Nat.totient 267 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 267)
    _ = 528 := by rw [tot_267]
private theorem tot_802 : Nat.totient 802 = 400 := by
  calc
    Nat.totient 802 = Nat.totient (2*401) := by rw [show (2*401 : ℕ) = 802 by decide]
    _ = (2-1) * Nat.totient 401 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 401)
    _ = 400 := by rw [tot_401]
private theorem tot_803 : Nat.totient 803 = 720 := by
  calc
    Nat.totient 803 = Nat.totient (11*73) := by rw [show (11*73 : ℕ) = 803 by decide]
    _ = (11-1) * Nat.totient 73 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 11) (by decide : ¬ 11 ∣ 73)
    _ = 720 := by rw [tot_73]
private theorem tot_804 : Nat.totient 804 = 264 := by
  calc
    Nat.totient 804 = Nat.totient (2*402) := by rw [show (2*402 : ℕ) = 804 by decide]
    _ = 2 * Nat.totient 402 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 402)
    _ = 264 := by rw [tot_402]
private theorem tot_805 : Nat.totient 805 = 528 := by
  calc
    Nat.totient 805 = Nat.totient (5*161) := by rw [show (5*161 : ℕ) = 805 by decide]
    _ = (5-1) * Nat.totient 161 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 161)
    _ = 528 := by rw [tot_161]
private theorem tot_806 : Nat.totient 806 = 360 := by
  calc
    Nat.totient 806 = Nat.totient (2*403) := by rw [show (2*403 : ℕ) = 806 by decide]
    _ = (2-1) * Nat.totient 403 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 403)
    _ = 360 := by rw [tot_403]
private theorem tot_807 : Nat.totient 807 = 536 := by
  calc
    Nat.totient 807 = Nat.totient (3*269) := by rw [show (3*269 : ℕ) = 807 by decide]
    _ = (3-1) * Nat.totient 269 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 269)
    _ = 536 := by rw [tot_269]
private theorem tot_808 : Nat.totient 808 = 400 := by
  calc
    Nat.totient 808 = Nat.totient (2*404) := by rw [show (2*404 : ℕ) = 808 by decide]
    _ = 2 * Nat.totient 404 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 404)
    _ = 400 := by rw [tot_404]
private theorem tot_809 : Nat.totient 809 = 808 := by
  calc
    Nat.totient 809 = Nat.totient (809*1) := by rw [show (809*1 : ℕ) = 809 by decide]
    _ = (809-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 809) (by decide : ¬ 809 ∣ 1)
    _ = 808 := by rw [tot_1]
private theorem tot_810 : Nat.totient 810 = 216 := by
  calc
    Nat.totient 810 = Nat.totient (2*405) := by rw [show (2*405 : ℕ) = 810 by decide]
    _ = (2-1) * Nat.totient 405 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 405)
    _ = 216 := by rw [tot_405]
private theorem tot_811 : Nat.totient 811 = 810 := by
  calc
    Nat.totient 811 = Nat.totient (811*1) := by rw [show (811*1 : ℕ) = 811 by decide]
    _ = (811-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 811) (by decide : ¬ 811 ∣ 1)
    _ = 810 := by rw [tot_1]
private theorem tot_812 : Nat.totient 812 = 336 := by
  calc
    Nat.totient 812 = Nat.totient (2*406) := by rw [show (2*406 : ℕ) = 812 by decide]
    _ = 2 * Nat.totient 406 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 406)
    _ = 336 := by rw [tot_406]
private theorem tot_813 : Nat.totient 813 = 540 := by
  calc
    Nat.totient 813 = Nat.totient (3*271) := by rw [show (3*271 : ℕ) = 813 by decide]
    _ = (3-1) * Nat.totient 271 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 271)
    _ = 540 := by rw [tot_271]
private theorem tot_814 : Nat.totient 814 = 360 := by
  calc
    Nat.totient 814 = Nat.totient (2*407) := by rw [show (2*407 : ℕ) = 814 by decide]
    _ = (2-1) * Nat.totient 407 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 407)
    _ = 360 := by rw [tot_407]
private theorem tot_815 : Nat.totient 815 = 648 := by
  calc
    Nat.totient 815 = Nat.totient (5*163) := by rw [show (5*163 : ℕ) = 815 by decide]
    _ = (5-1) * Nat.totient 163 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 163)
    _ = 648 := by rw [tot_163]
private theorem tot_816 : Nat.totient 816 = 256 := by
  calc
    Nat.totient 816 = Nat.totient (2*408) := by rw [show (2*408 : ℕ) = 816 by decide]
    _ = 2 * Nat.totient 408 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 408)
    _ = 256 := by rw [tot_408]
private theorem tot_817 : Nat.totient 817 = 756 := by
  calc
    Nat.totient 817 = Nat.totient (19*43) := by rw [show (19*43 : ℕ) = 817 by decide]
    _ = (19-1) * Nat.totient 43 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 19) (by decide : ¬ 19 ∣ 43)
    _ = 756 := by rw [tot_43]
private theorem tot_818 : Nat.totient 818 = 408 := by
  calc
    Nat.totient 818 = Nat.totient (2*409) := by rw [show (2*409 : ℕ) = 818 by decide]
    _ = (2-1) * Nat.totient 409 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 409)
    _ = 408 := by rw [tot_409]
private theorem tot_819 : Nat.totient 819 = 432 := by
  calc
    Nat.totient 819 = Nat.totient (3*273) := by rw [show (3*273 : ℕ) = 819 by decide]
    _ = 3 * Nat.totient 273 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 273)
    _ = 432 := by rw [tot_273]
private theorem tot_820 : Nat.totient 820 = 320 := by
  calc
    Nat.totient 820 = Nat.totient (2*410) := by rw [show (2*410 : ℕ) = 820 by decide]
    _ = 2 * Nat.totient 410 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 410)
    _ = 320 := by rw [tot_410]
private theorem tot_821 : Nat.totient 821 = 820 := by
  calc
    Nat.totient 821 = Nat.totient (821*1) := by rw [show (821*1 : ℕ) = 821 by decide]
    _ = (821-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 821) (by decide : ¬ 821 ∣ 1)
    _ = 820 := by rw [tot_1]
private theorem tot_822 : Nat.totient 822 = 272 := by
  calc
    Nat.totient 822 = Nat.totient (2*411) := by rw [show (2*411 : ℕ) = 822 by decide]
    _ = (2-1) * Nat.totient 411 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 411)
    _ = 272 := by rw [tot_411]
private theorem tot_823 : Nat.totient 823 = 822 := by
  calc
    Nat.totient 823 = Nat.totient (823*1) := by rw [show (823*1 : ℕ) = 823 by decide]
    _ = (823-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 823) (by decide : ¬ 823 ∣ 1)
    _ = 822 := by rw [tot_1]
private theorem tot_824 : Nat.totient 824 = 408 := by
  calc
    Nat.totient 824 = Nat.totient (2*412) := by rw [show (2*412 : ℕ) = 824 by decide]
    _ = 2 * Nat.totient 412 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 412)
    _ = 408 := by rw [tot_412]
private theorem tot_825 : Nat.totient 825 = 400 := by
  calc
    Nat.totient 825 = Nat.totient (3*275) := by rw [show (3*275 : ℕ) = 825 by decide]
    _ = (3-1) * Nat.totient 275 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 275)
    _ = 400 := by rw [tot_275]
private theorem tot_826 : Nat.totient 826 = 348 := by
  calc
    Nat.totient 826 = Nat.totient (2*413) := by rw [show (2*413 : ℕ) = 826 by decide]
    _ = (2-1) * Nat.totient 413 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 413)
    _ = 348 := by rw [tot_413]
private theorem tot_827 : Nat.totient 827 = 826 := by
  calc
    Nat.totient 827 = Nat.totient (827*1) := by rw [show (827*1 : ℕ) = 827 by decide]
    _ = (827-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 827) (by decide : ¬ 827 ∣ 1)
    _ = 826 := by rw [tot_1]
private theorem tot_828 : Nat.totient 828 = 264 := by
  calc
    Nat.totient 828 = Nat.totient (2*414) := by rw [show (2*414 : ℕ) = 828 by decide]
    _ = 2 * Nat.totient 414 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 414)
    _ = 264 := by rw [tot_414]
private theorem tot_829 : Nat.totient 829 = 828 := by
  calc
    Nat.totient 829 = Nat.totient (829*1) := by rw [show (829*1 : ℕ) = 829 by decide]
    _ = (829-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 829) (by decide : ¬ 829 ∣ 1)
    _ = 828 := by rw [tot_1]
private theorem tot_830 : Nat.totient 830 = 328 := by
  calc
    Nat.totient 830 = Nat.totient (2*415) := by rw [show (2*415 : ℕ) = 830 by decide]
    _ = (2-1) * Nat.totient 415 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 415)
    _ = 328 := by rw [tot_415]
private theorem tot_831 : Nat.totient 831 = 552 := by
  calc
    Nat.totient 831 = Nat.totient (3*277) := by rw [show (3*277 : ℕ) = 831 by decide]
    _ = (3-1) * Nat.totient 277 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 277)
    _ = 552 := by rw [tot_277]
private theorem tot_832 : Nat.totient 832 = 384 := by
  calc
    Nat.totient 832 = Nat.totient (2*416) := by rw [show (2*416 : ℕ) = 832 by decide]
    _ = 2 * Nat.totient 416 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 416)
    _ = 384 := by rw [tot_416]
private theorem tot_833 : Nat.totient 833 = 672 := by
  calc
    Nat.totient 833 = Nat.totient (7*119) := by rw [show (7*119 : ℕ) = 833 by decide]
    _ = 7 * Nat.totient 119 := Nat.totient_mul_of_dvd (by decide : 7 ∣ 119)
    _ = 672 := by rw [tot_119]
private theorem tot_834 : Nat.totient 834 = 276 := by
  calc
    Nat.totient 834 = Nat.totient (2*417) := by rw [show (2*417 : ℕ) = 834 by decide]
    _ = (2-1) * Nat.totient 417 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 417)
    _ = 276 := by rw [tot_417]
private theorem tot_835 : Nat.totient 835 = 664 := by
  calc
    Nat.totient 835 = Nat.totient (5*167) := by rw [show (5*167 : ℕ) = 835 by decide]
    _ = (5-1) * Nat.totient 167 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 167)
    _ = 664 := by rw [tot_167]
private theorem tot_836 : Nat.totient 836 = 360 := by
  calc
    Nat.totient 836 = Nat.totient (2*418) := by rw [show (2*418 : ℕ) = 836 by decide]
    _ = 2 * Nat.totient 418 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 418)
    _ = 360 := by rw [tot_418]
private theorem tot_837 : Nat.totient 837 = 540 := by
  calc
    Nat.totient 837 = Nat.totient (3*279) := by rw [show (3*279 : ℕ) = 837 by decide]
    _ = 3 * Nat.totient 279 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 279)
    _ = 540 := by rw [tot_279]
private theorem tot_838 : Nat.totient 838 = 418 := by
  calc
    Nat.totient 838 = Nat.totient (2*419) := by rw [show (2*419 : ℕ) = 838 by decide]
    _ = (2-1) * Nat.totient 419 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 419)
    _ = 418 := by rw [tot_419]
private theorem tot_839 : Nat.totient 839 = 838 := by
  calc
    Nat.totient 839 = Nat.totient (839*1) := by rw [show (839*1 : ℕ) = 839 by decide]
    _ = (839-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 839) (by decide : ¬ 839 ∣ 1)
    _ = 838 := by rw [tot_1]
private theorem tot_840 : Nat.totient 840 = 192 := by
  calc
    Nat.totient 840 = Nat.totient (2*420) := by rw [show (2*420 : ℕ) = 840 by decide]
    _ = 2 * Nat.totient 420 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 420)
    _ = 192 := by rw [tot_420]
private theorem tot_841 : Nat.totient 841 = 812 := by
  calc
    Nat.totient 841 = Nat.totient (29*29) := by rw [show (29*29 : ℕ) = 841 by decide]
    _ = 29 * Nat.totient 29 := Nat.totient_mul_of_dvd (by decide : 29 ∣ 29)
    _ = 812 := by rw [tot_29]
private theorem tot_842 : Nat.totient 842 = 420 := by
  calc
    Nat.totient 842 = Nat.totient (2*421) := by rw [show (2*421 : ℕ) = 842 by decide]
    _ = (2-1) * Nat.totient 421 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 421)
    _ = 420 := by rw [tot_421]
private theorem tot_843 : Nat.totient 843 = 560 := by
  calc
    Nat.totient 843 = Nat.totient (3*281) := by rw [show (3*281 : ℕ) = 843 by decide]
    _ = (3-1) * Nat.totient 281 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 281)
    _ = 560 := by rw [tot_281]
private theorem tot_844 : Nat.totient 844 = 420 := by
  calc
    Nat.totient 844 = Nat.totient (2*422) := by rw [show (2*422 : ℕ) = 844 by decide]
    _ = 2 * Nat.totient 422 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 422)
    _ = 420 := by rw [tot_422]
private theorem tot_845 : Nat.totient 845 = 624 := by
  calc
    Nat.totient 845 = Nat.totient (5*169) := by rw [show (5*169 : ℕ) = 845 by decide]
    _ = (5-1) * Nat.totient 169 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 169)
    _ = 624 := by rw [tot_169]
private theorem tot_846 : Nat.totient 846 = 276 := by
  calc
    Nat.totient 846 = Nat.totient (2*423) := by rw [show (2*423 : ℕ) = 846 by decide]
    _ = (2-1) * Nat.totient 423 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 423)
    _ = 276 := by rw [tot_423]
private theorem tot_847 : Nat.totient 847 = 660 := by
  calc
    Nat.totient 847 = Nat.totient (7*121) := by rw [show (7*121 : ℕ) = 847 by decide]
    _ = (7-1) * Nat.totient 121 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) (by decide : ¬ 7 ∣ 121)
    _ = 660 := by rw [tot_121]
private theorem tot_848 : Nat.totient 848 = 416 := by
  calc
    Nat.totient 848 = Nat.totient (2*424) := by rw [show (2*424 : ℕ) = 848 by decide]
    _ = 2 * Nat.totient 424 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 424)
    _ = 416 := by rw [tot_424]
private theorem tot_849 : Nat.totient 849 = 564 := by
  calc
    Nat.totient 849 = Nat.totient (3*283) := by rw [show (3*283 : ℕ) = 849 by decide]
    _ = (3-1) * Nat.totient 283 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 283)
    _ = 564 := by rw [tot_283]
private theorem tot_850 : Nat.totient 850 = 320 := by
  calc
    Nat.totient 850 = Nat.totient (2*425) := by rw [show (2*425 : ℕ) = 850 by decide]
    _ = (2-1) * Nat.totient 425 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 425)
    _ = 320 := by rw [tot_425]
private theorem tot_851 : Nat.totient 851 = 792 := by
  calc
    Nat.totient 851 = Nat.totient (23*37) := by rw [show (23*37 : ℕ) = 851 by decide]
    _ = (23-1) * Nat.totient 37 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 23) (by decide : ¬ 23 ∣ 37)
    _ = 792 := by rw [tot_37]
private theorem tot_852 : Nat.totient 852 = 280 := by
  calc
    Nat.totient 852 = Nat.totient (2*426) := by rw [show (2*426 : ℕ) = 852 by decide]
    _ = 2 * Nat.totient 426 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 426)
    _ = 280 := by rw [tot_426]
private theorem tot_853 : Nat.totient 853 = 852 := by
  calc
    Nat.totient 853 = Nat.totient (853*1) := by rw [show (853*1 : ℕ) = 853 by decide]
    _ = (853-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 853) (by decide : ¬ 853 ∣ 1)
    _ = 852 := by rw [tot_1]
private theorem tot_854 : Nat.totient 854 = 360 := by
  calc
    Nat.totient 854 = Nat.totient (2*427) := by rw [show (2*427 : ℕ) = 854 by decide]
    _ = (2-1) * Nat.totient 427 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 427)
    _ = 360 := by rw [tot_427]
private theorem tot_855 : Nat.totient 855 = 432 := by
  calc
    Nat.totient 855 = Nat.totient (3*285) := by rw [show (3*285 : ℕ) = 855 by decide]
    _ = 3 * Nat.totient 285 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 285)
    _ = 432 := by rw [tot_285]
private theorem tot_856 : Nat.totient 856 = 424 := by
  calc
    Nat.totient 856 = Nat.totient (2*428) := by rw [show (2*428 : ℕ) = 856 by decide]
    _ = 2 * Nat.totient 428 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 428)
    _ = 424 := by rw [tot_428]
private theorem tot_857 : Nat.totient 857 = 856 := by
  calc
    Nat.totient 857 = Nat.totient (857*1) := by rw [show (857*1 : ℕ) = 857 by decide]
    _ = (857-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 857) (by decide : ¬ 857 ∣ 1)
    _ = 856 := by rw [tot_1]
private theorem tot_858 : Nat.totient 858 = 240 := by
  calc
    Nat.totient 858 = Nat.totient (2*429) := by rw [show (2*429 : ℕ) = 858 by decide]
    _ = (2-1) * Nat.totient 429 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 429)
    _ = 240 := by rw [tot_429]
private theorem tot_859 : Nat.totient 859 = 858 := by
  calc
    Nat.totient 859 = Nat.totient (859*1) := by rw [show (859*1 : ℕ) = 859 by decide]
    _ = (859-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 859) (by decide : ¬ 859 ∣ 1)
    _ = 858 := by rw [tot_1]
private theorem tot_860 : Nat.totient 860 = 336 := by
  calc
    Nat.totient 860 = Nat.totient (2*430) := by rw [show (2*430 : ℕ) = 860 by decide]
    _ = 2 * Nat.totient 430 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 430)
    _ = 336 := by rw [tot_430]
private theorem tot_861 : Nat.totient 861 = 480 := by
  calc
    Nat.totient 861 = Nat.totient (3*287) := by rw [show (3*287 : ℕ) = 861 by decide]
    _ = (3-1) * Nat.totient 287 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 287)
    _ = 480 := by rw [tot_287]
private theorem tot_862 : Nat.totient 862 = 430 := by
  calc
    Nat.totient 862 = Nat.totient (2*431) := by rw [show (2*431 : ℕ) = 862 by decide]
    _ = (2-1) * Nat.totient 431 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 431)
    _ = 430 := by rw [tot_431]
private theorem tot_863 : Nat.totient 863 = 862 := by
  calc
    Nat.totient 863 = Nat.totient (863*1) := by rw [show (863*1 : ℕ) = 863 by decide]
    _ = (863-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 863) (by decide : ¬ 863 ∣ 1)
    _ = 862 := by rw [tot_1]
private theorem tot_864 : Nat.totient 864 = 288 := by
  calc
    Nat.totient 864 = Nat.totient (2*432) := by rw [show (2*432 : ℕ) = 864 by decide]
    _ = 2 * Nat.totient 432 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 432)
    _ = 288 := by rw [tot_432]
private theorem tot_865 : Nat.totient 865 = 688 := by
  calc
    Nat.totient 865 = Nat.totient (5*173) := by rw [show (5*173 : ℕ) = 865 by decide]
    _ = (5-1) * Nat.totient 173 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 173)
    _ = 688 := by rw [tot_173]
private theorem tot_866 : Nat.totient 866 = 432 := by
  calc
    Nat.totient 866 = Nat.totient (2*433) := by rw [show (2*433 : ℕ) = 866 by decide]
    _ = (2-1) * Nat.totient 433 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 433)
    _ = 432 := by rw [tot_433]
private theorem tot_867 : Nat.totient 867 = 544 := by
  calc
    Nat.totient 867 = Nat.totient (3*289) := by rw [show (3*289 : ℕ) = 867 by decide]
    _ = (3-1) * Nat.totient 289 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 289)
    _ = 544 := by rw [tot_289]
private theorem tot_868 : Nat.totient 868 = 360 := by
  calc
    Nat.totient 868 = Nat.totient (2*434) := by rw [show (2*434 : ℕ) = 868 by decide]
    _ = 2 * Nat.totient 434 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 434)
    _ = 360 := by rw [tot_434]
private theorem tot_869 : Nat.totient 869 = 780 := by
  calc
    Nat.totient 869 = Nat.totient (11*79) := by rw [show (11*79 : ℕ) = 869 by decide]
    _ = (11-1) * Nat.totient 79 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 11) (by decide : ¬ 11 ∣ 79)
    _ = 780 := by rw [tot_79]
private theorem tot_870 : Nat.totient 870 = 224 := by
  calc
    Nat.totient 870 = Nat.totient (2*435) := by rw [show (2*435 : ℕ) = 870 by decide]
    _ = (2-1) * Nat.totient 435 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 435)
    _ = 224 := by rw [tot_435]
private theorem tot_871 : Nat.totient 871 = 792 := by
  calc
    Nat.totient 871 = Nat.totient (13*67) := by rw [show (13*67 : ℕ) = 871 by decide]
    _ = (13-1) * Nat.totient 67 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 13) (by decide : ¬ 13 ∣ 67)
    _ = 792 := by rw [tot_67]
private theorem tot_872 : Nat.totient 872 = 432 := by
  calc
    Nat.totient 872 = Nat.totient (2*436) := by rw [show (2*436 : ℕ) = 872 by decide]
    _ = 2 * Nat.totient 436 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 436)
    _ = 432 := by rw [tot_436]
private theorem tot_873 : Nat.totient 873 = 576 := by
  calc
    Nat.totient 873 = Nat.totient (3*291) := by rw [show (3*291 : ℕ) = 873 by decide]
    _ = 3 * Nat.totient 291 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 291)
    _ = 576 := by rw [tot_291]
private theorem tot_874 : Nat.totient 874 = 396 := by
  calc
    Nat.totient 874 = Nat.totient (2*437) := by rw [show (2*437 : ℕ) = 874 by decide]
    _ = (2-1) * Nat.totient 437 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 437)
    _ = 396 := by rw [tot_437]
private theorem tot_875 : Nat.totient 875 = 600 := by
  calc
    Nat.totient 875 = Nat.totient (5*175) := by rw [show (5*175 : ℕ) = 875 by decide]
    _ = 5 * Nat.totient 175 := Nat.totient_mul_of_dvd (by decide : 5 ∣ 175)
    _ = 600 := by rw [tot_175]
private theorem tot_876 : Nat.totient 876 = 288 := by
  calc
    Nat.totient 876 = Nat.totient (2*438) := by rw [show (2*438 : ℕ) = 876 by decide]
    _ = 2 * Nat.totient 438 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 438)
    _ = 288 := by rw [tot_438]
private theorem tot_877 : Nat.totient 877 = 876 := by
  calc
    Nat.totient 877 = Nat.totient (877*1) := by rw [show (877*1 : ℕ) = 877 by decide]
    _ = (877-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 877) (by decide : ¬ 877 ∣ 1)
    _ = 876 := by rw [tot_1]
private theorem tot_878 : Nat.totient 878 = 438 := by
  calc
    Nat.totient 878 = Nat.totient (2*439) := by rw [show (2*439 : ℕ) = 878 by decide]
    _ = (2-1) * Nat.totient 439 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 439)
    _ = 438 := by rw [tot_439]
private theorem tot_879 : Nat.totient 879 = 584 := by
  calc
    Nat.totient 879 = Nat.totient (3*293) := by rw [show (3*293 : ℕ) = 879 by decide]
    _ = (3-1) * Nat.totient 293 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 293)
    _ = 584 := by rw [tot_293]
private theorem tot_880 : Nat.totient 880 = 320 := by
  calc
    Nat.totient 880 = Nat.totient (2*440) := by rw [show (2*440 : ℕ) = 880 by decide]
    _ = 2 * Nat.totient 440 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 440)
    _ = 320 := by rw [tot_440]
private theorem tot_881 : Nat.totient 881 = 880 := by
  calc
    Nat.totient 881 = Nat.totient (881*1) := by rw [show (881*1 : ℕ) = 881 by decide]
    _ = (881-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 881) (by decide : ¬ 881 ∣ 1)
    _ = 880 := by rw [tot_1]
private theorem tot_882 : Nat.totient 882 = 252 := by
  calc
    Nat.totient 882 = Nat.totient (2*441) := by rw [show (2*441 : ℕ) = 882 by decide]
    _ = (2-1) * Nat.totient 441 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 441)
    _ = 252 := by rw [tot_441]
private theorem tot_883 : Nat.totient 883 = 882 := by
  calc
    Nat.totient 883 = Nat.totient (883*1) := by rw [show (883*1 : ℕ) = 883 by decide]
    _ = (883-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 883) (by decide : ¬ 883 ∣ 1)
    _ = 882 := by rw [tot_1]
private theorem tot_884 : Nat.totient 884 = 384 := by
  calc
    Nat.totient 884 = Nat.totient (2*442) := by rw [show (2*442 : ℕ) = 884 by decide]
    _ = 2 * Nat.totient 442 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 442)
    _ = 384 := by rw [tot_442]
private theorem tot_885 : Nat.totient 885 = 464 := by
  calc
    Nat.totient 885 = Nat.totient (3*295) := by rw [show (3*295 : ℕ) = 885 by decide]
    _ = (3-1) * Nat.totient 295 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 295)
    _ = 464 := by rw [tot_295]
private theorem tot_886 : Nat.totient 886 = 442 := by
  calc
    Nat.totient 886 = Nat.totient (2*443) := by rw [show (2*443 : ℕ) = 886 by decide]
    _ = (2-1) * Nat.totient 443 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 443)
    _ = 442 := by rw [tot_443]
private theorem tot_887 : Nat.totient 887 = 886 := by
  calc
    Nat.totient 887 = Nat.totient (887*1) := by rw [show (887*1 : ℕ) = 887 by decide]
    _ = (887-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 887) (by decide : ¬ 887 ∣ 1)
    _ = 886 := by rw [tot_1]
private theorem tot_888 : Nat.totient 888 = 288 := by
  calc
    Nat.totient 888 = Nat.totient (2*444) := by rw [show (2*444 : ℕ) = 888 by decide]
    _ = 2 * Nat.totient 444 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 444)
    _ = 288 := by rw [tot_444]
private theorem tot_889 : Nat.totient 889 = 756 := by
  calc
    Nat.totient 889 = Nat.totient (7*127) := by rw [show (7*127 : ℕ) = 889 by decide]
    _ = (7-1) * Nat.totient 127 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) (by decide : ¬ 7 ∣ 127)
    _ = 756 := by rw [tot_127]
private theorem tot_890 : Nat.totient 890 = 352 := by
  calc
    Nat.totient 890 = Nat.totient (2*445) := by rw [show (2*445 : ℕ) = 890 by decide]
    _ = (2-1) * Nat.totient 445 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 445)
    _ = 352 := by rw [tot_445]
private theorem tot_891 : Nat.totient 891 = 540 := by
  calc
    Nat.totient 891 = Nat.totient (3*297) := by rw [show (3*297 : ℕ) = 891 by decide]
    _ = 3 * Nat.totient 297 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 297)
    _ = 540 := by rw [tot_297]
private theorem tot_892 : Nat.totient 892 = 444 := by
  calc
    Nat.totient 892 = Nat.totient (2*446) := by rw [show (2*446 : ℕ) = 892 by decide]
    _ = 2 * Nat.totient 446 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 446)
    _ = 444 := by rw [tot_446]
private theorem tot_893 : Nat.totient 893 = 828 := by
  calc
    Nat.totient 893 = Nat.totient (19*47) := by rw [show (19*47 : ℕ) = 893 by decide]
    _ = (19-1) * Nat.totient 47 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 19) (by decide : ¬ 19 ∣ 47)
    _ = 828 := by rw [tot_47]
private theorem tot_894 : Nat.totient 894 = 296 := by
  calc
    Nat.totient 894 = Nat.totient (2*447) := by rw [show (2*447 : ℕ) = 894 by decide]
    _ = (2-1) * Nat.totient 447 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 447)
    _ = 296 := by rw [tot_447]
private theorem tot_895 : Nat.totient 895 = 712 := by
  calc
    Nat.totient 895 = Nat.totient (5*179) := by rw [show (5*179 : ℕ) = 895 by decide]
    _ = (5-1) * Nat.totient 179 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 179)
    _ = 712 := by rw [tot_179]
private theorem tot_896 : Nat.totient 896 = 384 := by
  calc
    Nat.totient 896 = Nat.totient (2*448) := by rw [show (2*448 : ℕ) = 896 by decide]
    _ = 2 * Nat.totient 448 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 448)
    _ = 384 := by rw [tot_448]
private theorem tot_897 : Nat.totient 897 = 528 := by
  calc
    Nat.totient 897 = Nat.totient (3*299) := by rw [show (3*299 : ℕ) = 897 by decide]
    _ = (3-1) * Nat.totient 299 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 299)
    _ = 528 := by rw [tot_299]
private theorem tot_898 : Nat.totient 898 = 448 := by
  calc
    Nat.totient 898 = Nat.totient (2*449) := by rw [show (2*449 : ℕ) = 898 by decide]
    _ = (2-1) * Nat.totient 449 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 449)
    _ = 448 := by rw [tot_449]
private theorem tot_899 : Nat.totient 899 = 840 := by
  calc
    Nat.totient 899 = Nat.totient (29*31) := by rw [show (29*31 : ℕ) = 899 by decide]
    _ = (29-1) * Nat.totient 31 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 29) (by decide : ¬ 29 ∣ 31)
    _ = 840 := by rw [tot_31]
private theorem tot_900 : Nat.totient 900 = 240 := by
  calc
    Nat.totient 900 = Nat.totient (2*450) := by rw [show (2*450 : ℕ) = 900 by decide]
    _ = 2 * Nat.totient 450 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 450)
    _ = 240 := by rw [tot_450]
private theorem tot_901 : Nat.totient 901 = 832 := by
  calc
    Nat.totient 901 = Nat.totient (17*53) := by rw [show (17*53 : ℕ) = 901 by decide]
    _ = (17-1) * Nat.totient 53 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 17) (by decide : ¬ 17 ∣ 53)
    _ = 832 := by rw [tot_53]
private theorem tot_902 : Nat.totient 902 = 400 := by
  calc
    Nat.totient 902 = Nat.totient (2*451) := by rw [show (2*451 : ℕ) = 902 by decide]
    _ = (2-1) * Nat.totient 451 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 451)
    _ = 400 := by rw [tot_451]
private theorem tot_903 : Nat.totient 903 = 504 := by
  calc
    Nat.totient 903 = Nat.totient (3*301) := by rw [show (3*301 : ℕ) = 903 by decide]
    _ = (3-1) * Nat.totient 301 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 301)
    _ = 504 := by rw [tot_301]
private theorem tot_904 : Nat.totient 904 = 448 := by
  calc
    Nat.totient 904 = Nat.totient (2*452) := by rw [show (2*452 : ℕ) = 904 by decide]
    _ = 2 * Nat.totient 452 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 452)
    _ = 448 := by rw [tot_452]
private theorem tot_905 : Nat.totient 905 = 720 := by
  calc
    Nat.totient 905 = Nat.totient (5*181) := by rw [show (5*181 : ℕ) = 905 by decide]
    _ = (5-1) * Nat.totient 181 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 181)
    _ = 720 := by rw [tot_181]
private theorem tot_906 : Nat.totient 906 = 300 := by
  calc
    Nat.totient 906 = Nat.totient (2*453) := by rw [show (2*453 : ℕ) = 906 by decide]
    _ = (2-1) * Nat.totient 453 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 453)
    _ = 300 := by rw [tot_453]
private theorem tot_907 : Nat.totient 907 = 906 := by
  calc
    Nat.totient 907 = Nat.totient (907*1) := by rw [show (907*1 : ℕ) = 907 by decide]
    _ = (907-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 907) (by decide : ¬ 907 ∣ 1)
    _ = 906 := by rw [tot_1]
private theorem tot_908 : Nat.totient 908 = 452 := by
  calc
    Nat.totient 908 = Nat.totient (2*454) := by rw [show (2*454 : ℕ) = 908 by decide]
    _ = 2 * Nat.totient 454 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 454)
    _ = 452 := by rw [tot_454]
private theorem tot_909 : Nat.totient 909 = 600 := by
  calc
    Nat.totient 909 = Nat.totient (3*303) := by rw [show (3*303 : ℕ) = 909 by decide]
    _ = 3 * Nat.totient 303 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 303)
    _ = 600 := by rw [tot_303]
private theorem tot_910 : Nat.totient 910 = 288 := by
  calc
    Nat.totient 910 = Nat.totient (2*455) := by rw [show (2*455 : ℕ) = 910 by decide]
    _ = (2-1) * Nat.totient 455 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 455)
    _ = 288 := by rw [tot_455]
private theorem tot_911 : Nat.totient 911 = 910 := by
  calc
    Nat.totient 911 = Nat.totient (911*1) := by rw [show (911*1 : ℕ) = 911 by decide]
    _ = (911-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 911) (by decide : ¬ 911 ∣ 1)
    _ = 910 := by rw [tot_1]
private theorem tot_912 : Nat.totient 912 = 288 := by
  calc
    Nat.totient 912 = Nat.totient (2*456) := by rw [show (2*456 : ℕ) = 912 by decide]
    _ = 2 * Nat.totient 456 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 456)
    _ = 288 := by rw [tot_456]
private theorem tot_913 : Nat.totient 913 = 820 := by
  calc
    Nat.totient 913 = Nat.totient (11*83) := by rw [show (11*83 : ℕ) = 913 by decide]
    _ = (11-1) * Nat.totient 83 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 11) (by decide : ¬ 11 ∣ 83)
    _ = 820 := by rw [tot_83]
private theorem tot_914 : Nat.totient 914 = 456 := by
  calc
    Nat.totient 914 = Nat.totient (2*457) := by rw [show (2*457 : ℕ) = 914 by decide]
    _ = (2-1) * Nat.totient 457 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 457)
    _ = 456 := by rw [tot_457]
private theorem tot_915 : Nat.totient 915 = 480 := by
  calc
    Nat.totient 915 = Nat.totient (3*305) := by rw [show (3*305 : ℕ) = 915 by decide]
    _ = (3-1) * Nat.totient 305 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 305)
    _ = 480 := by rw [tot_305]
private theorem tot_916 : Nat.totient 916 = 456 := by
  calc
    Nat.totient 916 = Nat.totient (2*458) := by rw [show (2*458 : ℕ) = 916 by decide]
    _ = 2 * Nat.totient 458 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 458)
    _ = 456 := by rw [tot_458]
private theorem tot_917 : Nat.totient 917 = 780 := by
  calc
    Nat.totient 917 = Nat.totient (7*131) := by rw [show (7*131 : ℕ) = 917 by decide]
    _ = (7-1) * Nat.totient 131 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) (by decide : ¬ 7 ∣ 131)
    _ = 780 := by rw [tot_131]
private theorem tot_918 : Nat.totient 918 = 288 := by
  calc
    Nat.totient 918 = Nat.totient (2*459) := by rw [show (2*459 : ℕ) = 918 by decide]
    _ = (2-1) * Nat.totient 459 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 459)
    _ = 288 := by rw [tot_459]
private theorem tot_919 : Nat.totient 919 = 918 := by
  calc
    Nat.totient 919 = Nat.totient (919*1) := by rw [show (919*1 : ℕ) = 919 by decide]
    _ = (919-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 919) (by decide : ¬ 919 ∣ 1)
    _ = 918 := by rw [tot_1]
private theorem tot_920 : Nat.totient 920 = 352 := by
  calc
    Nat.totient 920 = Nat.totient (2*460) := by rw [show (2*460 : ℕ) = 920 by decide]
    _ = 2 * Nat.totient 460 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 460)
    _ = 352 := by rw [tot_460]
private theorem tot_921 : Nat.totient 921 = 612 := by
  calc
    Nat.totient 921 = Nat.totient (3*307) := by rw [show (3*307 : ℕ) = 921 by decide]
    _ = (3-1) * Nat.totient 307 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 307)
    _ = 612 := by rw [tot_307]
private theorem tot_922 : Nat.totient 922 = 460 := by
  calc
    Nat.totient 922 = Nat.totient (2*461) := by rw [show (2*461 : ℕ) = 922 by decide]
    _ = (2-1) * Nat.totient 461 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 461)
    _ = 460 := by rw [tot_461]
private theorem tot_923 : Nat.totient 923 = 840 := by
  calc
    Nat.totient 923 = Nat.totient (13*71) := by rw [show (13*71 : ℕ) = 923 by decide]
    _ = (13-1) * Nat.totient 71 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 13) (by decide : ¬ 13 ∣ 71)
    _ = 840 := by rw [tot_71]
private theorem tot_924 : Nat.totient 924 = 240 := by
  calc
    Nat.totient 924 = Nat.totient (2*462) := by rw [show (2*462 : ℕ) = 924 by decide]
    _ = 2 * Nat.totient 462 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 462)
    _ = 240 := by rw [tot_462]
private theorem tot_925 : Nat.totient 925 = 720 := by
  calc
    Nat.totient 925 = Nat.totient (5*185) := by rw [show (5*185 : ℕ) = 925 by decide]
    _ = 5 * Nat.totient 185 := Nat.totient_mul_of_dvd (by decide : 5 ∣ 185)
    _ = 720 := by rw [tot_185]
private theorem tot_926 : Nat.totient 926 = 462 := by
  calc
    Nat.totient 926 = Nat.totient (2*463) := by rw [show (2*463 : ℕ) = 926 by decide]
    _ = (2-1) * Nat.totient 463 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 463)
    _ = 462 := by rw [tot_463]
private theorem tot_927 : Nat.totient 927 = 612 := by
  calc
    Nat.totient 927 = Nat.totient (3*309) := by rw [show (3*309 : ℕ) = 927 by decide]
    _ = 3 * Nat.totient 309 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 309)
    _ = 612 := by rw [tot_309]
private theorem tot_928 : Nat.totient 928 = 448 := by
  calc
    Nat.totient 928 = Nat.totient (2*464) := by rw [show (2*464 : ℕ) = 928 by decide]
    _ = 2 * Nat.totient 464 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 464)
    _ = 448 := by rw [tot_464]
private theorem tot_929 : Nat.totient 929 = 928 := by
  calc
    Nat.totient 929 = Nat.totient (929*1) := by rw [show (929*1 : ℕ) = 929 by decide]
    _ = (929-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 929) (by decide : ¬ 929 ∣ 1)
    _ = 928 := by rw [tot_1]
private theorem tot_930 : Nat.totient 930 = 240 := by
  calc
    Nat.totient 930 = Nat.totient (2*465) := by rw [show (2*465 : ℕ) = 930 by decide]
    _ = (2-1) * Nat.totient 465 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 465)
    _ = 240 := by rw [tot_465]
private theorem tot_931 : Nat.totient 931 = 756 := by
  calc
    Nat.totient 931 = Nat.totient (7*133) := by rw [show (7*133 : ℕ) = 931 by decide]
    _ = 7 * Nat.totient 133 := Nat.totient_mul_of_dvd (by decide : 7 ∣ 133)
    _ = 756 := by rw [tot_133]
private theorem tot_932 : Nat.totient 932 = 464 := by
  calc
    Nat.totient 932 = Nat.totient (2*466) := by rw [show (2*466 : ℕ) = 932 by decide]
    _ = 2 * Nat.totient 466 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 466)
    _ = 464 := by rw [tot_466]
private theorem tot_933 : Nat.totient 933 = 620 := by
  calc
    Nat.totient 933 = Nat.totient (3*311) := by rw [show (3*311 : ℕ) = 933 by decide]
    _ = (3-1) * Nat.totient 311 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 311)
    _ = 620 := by rw [tot_311]
private theorem tot_934 : Nat.totient 934 = 466 := by
  calc
    Nat.totient 934 = Nat.totient (2*467) := by rw [show (2*467 : ℕ) = 934 by decide]
    _ = (2-1) * Nat.totient 467 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 467)
    _ = 466 := by rw [tot_467]
private theorem tot_935 : Nat.totient 935 = 640 := by
  calc
    Nat.totient 935 = Nat.totient (5*187) := by rw [show (5*187 : ℕ) = 935 by decide]
    _ = (5-1) * Nat.totient 187 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 187)
    _ = 640 := by rw [tot_187]
private theorem tot_936 : Nat.totient 936 = 288 := by
  calc
    Nat.totient 936 = Nat.totient (2*468) := by rw [show (2*468 : ℕ) = 936 by decide]
    _ = 2 * Nat.totient 468 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 468)
    _ = 288 := by rw [tot_468]
private theorem tot_937 : Nat.totient 937 = 936 := by
  calc
    Nat.totient 937 = Nat.totient (937*1) := by rw [show (937*1 : ℕ) = 937 by decide]
    _ = (937-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 937) (by decide : ¬ 937 ∣ 1)
    _ = 936 := by rw [tot_1]
private theorem tot_938 : Nat.totient 938 = 396 := by
  calc
    Nat.totient 938 = Nat.totient (2*469) := by rw [show (2*469 : ℕ) = 938 by decide]
    _ = (2-1) * Nat.totient 469 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 469)
    _ = 396 := by rw [tot_469]
private theorem tot_939 : Nat.totient 939 = 624 := by
  calc
    Nat.totient 939 = Nat.totient (3*313) := by rw [show (3*313 : ℕ) = 939 by decide]
    _ = (3-1) * Nat.totient 313 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 313)
    _ = 624 := by rw [tot_313]
private theorem tot_940 : Nat.totient 940 = 368 := by
  calc
    Nat.totient 940 = Nat.totient (2*470) := by rw [show (2*470 : ℕ) = 940 by decide]
    _ = 2 * Nat.totient 470 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 470)
    _ = 368 := by rw [tot_470]
private theorem tot_941 : Nat.totient 941 = 940 := by
  calc
    Nat.totient 941 = Nat.totient (941*1) := by rw [show (941*1 : ℕ) = 941 by decide]
    _ = (941-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 941) (by decide : ¬ 941 ∣ 1)
    _ = 940 := by rw [tot_1]
private theorem tot_942 : Nat.totient 942 = 312 := by
  calc
    Nat.totient 942 = Nat.totient (2*471) := by rw [show (2*471 : ℕ) = 942 by decide]
    _ = (2-1) * Nat.totient 471 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 471)
    _ = 312 := by rw [tot_471]
private theorem tot_943 : Nat.totient 943 = 880 := by
  calc
    Nat.totient 943 = Nat.totient (23*41) := by rw [show (23*41 : ℕ) = 943 by decide]
    _ = (23-1) * Nat.totient 41 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 23) (by decide : ¬ 23 ∣ 41)
    _ = 880 := by rw [tot_41]
private theorem tot_944 : Nat.totient 944 = 464 := by
  calc
    Nat.totient 944 = Nat.totient (2*472) := by rw [show (2*472 : ℕ) = 944 by decide]
    _ = 2 * Nat.totient 472 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 472)
    _ = 464 := by rw [tot_472]
private theorem tot_945 : Nat.totient 945 = 432 := by
  calc
    Nat.totient 945 = Nat.totient (3*315) := by rw [show (3*315 : ℕ) = 945 by decide]
    _ = 3 * Nat.totient 315 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 315)
    _ = 432 := by rw [tot_315]
private theorem tot_946 : Nat.totient 946 = 420 := by
  calc
    Nat.totient 946 = Nat.totient (2*473) := by rw [show (2*473 : ℕ) = 946 by decide]
    _ = (2-1) * Nat.totient 473 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 473)
    _ = 420 := by rw [tot_473]
private theorem tot_947 : Nat.totient 947 = 946 := by
  calc
    Nat.totient 947 = Nat.totient (947*1) := by rw [show (947*1 : ℕ) = 947 by decide]
    _ = (947-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 947) (by decide : ¬ 947 ∣ 1)
    _ = 946 := by rw [tot_1]
private theorem tot_948 : Nat.totient 948 = 312 := by
  calc
    Nat.totient 948 = Nat.totient (2*474) := by rw [show (2*474 : ℕ) = 948 by decide]
    _ = 2 * Nat.totient 474 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 474)
    _ = 312 := by rw [tot_474]
private theorem tot_949 : Nat.totient 949 = 864 := by
  calc
    Nat.totient 949 = Nat.totient (13*73) := by rw [show (13*73 : ℕ) = 949 by decide]
    _ = (13-1) * Nat.totient 73 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 13) (by decide : ¬ 13 ∣ 73)
    _ = 864 := by rw [tot_73]
private theorem tot_950 : Nat.totient 950 = 360 := by
  calc
    Nat.totient 950 = Nat.totient (2*475) := by rw [show (2*475 : ℕ) = 950 by decide]
    _ = (2-1) * Nat.totient 475 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 475)
    _ = 360 := by rw [tot_475]
private theorem tot_951 : Nat.totient 951 = 632 := by
  calc
    Nat.totient 951 = Nat.totient (3*317) := by rw [show (3*317 : ℕ) = 951 by decide]
    _ = (3-1) * Nat.totient 317 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 317)
    _ = 632 := by rw [tot_317]
private theorem tot_952 : Nat.totient 952 = 384 := by
  calc
    Nat.totient 952 = Nat.totient (2*476) := by rw [show (2*476 : ℕ) = 952 by decide]
    _ = 2 * Nat.totient 476 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 476)
    _ = 384 := by rw [tot_476]
private theorem tot_953 : Nat.totient 953 = 952 := by
  calc
    Nat.totient 953 = Nat.totient (953*1) := by rw [show (953*1 : ℕ) = 953 by decide]
    _ = (953-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 953) (by decide : ¬ 953 ∣ 1)
    _ = 952 := by rw [tot_1]
private theorem tot_954 : Nat.totient 954 = 312 := by
  calc
    Nat.totient 954 = Nat.totient (2*477) := by rw [show (2*477 : ℕ) = 954 by decide]
    _ = (2-1) * Nat.totient 477 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 477)
    _ = 312 := by rw [tot_477]
private theorem tot_955 : Nat.totient 955 = 760 := by
  calc
    Nat.totient 955 = Nat.totient (5*191) := by rw [show (5*191 : ℕ) = 955 by decide]
    _ = (5-1) * Nat.totient 191 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 191)
    _ = 760 := by rw [tot_191]
private theorem tot_956 : Nat.totient 956 = 476 := by
  calc
    Nat.totient 956 = Nat.totient (2*478) := by rw [show (2*478 : ℕ) = 956 by decide]
    _ = 2 * Nat.totient 478 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 478)
    _ = 476 := by rw [tot_478]
private theorem tot_957 : Nat.totient 957 = 560 := by
  calc
    Nat.totient 957 = Nat.totient (3*319) := by rw [show (3*319 : ℕ) = 957 by decide]
    _ = (3-1) * Nat.totient 319 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 319)
    _ = 560 := by rw [tot_319]
private theorem tot_958 : Nat.totient 958 = 478 := by
  calc
    Nat.totient 958 = Nat.totient (2*479) := by rw [show (2*479 : ℕ) = 958 by decide]
    _ = (2-1) * Nat.totient 479 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 479)
    _ = 478 := by rw [tot_479]
private theorem tot_959 : Nat.totient 959 = 816 := by
  calc
    Nat.totient 959 = Nat.totient (7*137) := by rw [show (7*137 : ℕ) = 959 by decide]
    _ = (7-1) * Nat.totient 137 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) (by decide : ¬ 7 ∣ 137)
    _ = 816 := by rw [tot_137]
private theorem tot_960 : Nat.totient 960 = 256 := by
  calc
    Nat.totient 960 = Nat.totient (2*480) := by rw [show (2*480 : ℕ) = 960 by decide]
    _ = 2 * Nat.totient 480 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 480)
    _ = 256 := by rw [tot_480]
private theorem tot_961 : Nat.totient 961 = 930 := by
  calc
    Nat.totient 961 = Nat.totient (31*31) := by rw [show (31*31 : ℕ) = 961 by decide]
    _ = 31 * Nat.totient 31 := Nat.totient_mul_of_dvd (by decide : 31 ∣ 31)
    _ = 930 := by rw [tot_31]
private theorem tot_962 : Nat.totient 962 = 432 := by
  calc
    Nat.totient 962 = Nat.totient (2*481) := by rw [show (2*481 : ℕ) = 962 by decide]
    _ = (2-1) * Nat.totient 481 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 481)
    _ = 432 := by rw [tot_481]
private theorem tot_963 : Nat.totient 963 = 636 := by
  calc
    Nat.totient 963 = Nat.totient (3*321) := by rw [show (3*321 : ℕ) = 963 by decide]
    _ = 3 * Nat.totient 321 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 321)
    _ = 636 := by rw [tot_321]
private theorem tot_964 : Nat.totient 964 = 480 := by
  calc
    Nat.totient 964 = Nat.totient (2*482) := by rw [show (2*482 : ℕ) = 964 by decide]
    _ = 2 * Nat.totient 482 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 482)
    _ = 480 := by rw [tot_482]
private theorem tot_965 : Nat.totient 965 = 768 := by
  calc
    Nat.totient 965 = Nat.totient (5*193) := by rw [show (5*193 : ℕ) = 965 by decide]
    _ = (5-1) * Nat.totient 193 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 193)
    _ = 768 := by rw [tot_193]
private theorem tot_966 : Nat.totient 966 = 264 := by
  calc
    Nat.totient 966 = Nat.totient (2*483) := by rw [show (2*483 : ℕ) = 966 by decide]
    _ = (2-1) * Nat.totient 483 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 483)
    _ = 264 := by rw [tot_483]
private theorem tot_967 : Nat.totient 967 = 966 := by
  calc
    Nat.totient 967 = Nat.totient (967*1) := by rw [show (967*1 : ℕ) = 967 by decide]
    _ = (967-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 967) (by decide : ¬ 967 ∣ 1)
    _ = 966 := by rw [tot_1]
private theorem tot_968 : Nat.totient 968 = 440 := by
  calc
    Nat.totient 968 = Nat.totient (2*484) := by rw [show (2*484 : ℕ) = 968 by decide]
    _ = 2 * Nat.totient 484 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 484)
    _ = 440 := by rw [tot_484]
private theorem tot_969 : Nat.totient 969 = 576 := by
  calc
    Nat.totient 969 = Nat.totient (3*323) := by rw [show (3*323 : ℕ) = 969 by decide]
    _ = (3-1) * Nat.totient 323 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 323)
    _ = 576 := by rw [tot_323]
private theorem tot_970 : Nat.totient 970 = 384 := by
  calc
    Nat.totient 970 = Nat.totient (2*485) := by rw [show (2*485 : ℕ) = 970 by decide]
    _ = (2-1) * Nat.totient 485 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 485)
    _ = 384 := by rw [tot_485]
private theorem tot_971 : Nat.totient 971 = 970 := by
  calc
    Nat.totient 971 = Nat.totient (971*1) := by rw [show (971*1 : ℕ) = 971 by decide]
    _ = (971-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 971) (by decide : ¬ 971 ∣ 1)
    _ = 970 := by rw [tot_1]
private theorem tot_972 : Nat.totient 972 = 324 := by
  calc
    Nat.totient 972 = Nat.totient (2*486) := by rw [show (2*486 : ℕ) = 972 by decide]
    _ = 2 * Nat.totient 486 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 486)
    _ = 324 := by rw [tot_486]
private theorem tot_973 : Nat.totient 973 = 828 := by
  calc
    Nat.totient 973 = Nat.totient (7*139) := by rw [show (7*139 : ℕ) = 973 by decide]
    _ = (7-1) * Nat.totient 139 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) (by decide : ¬ 7 ∣ 139)
    _ = 828 := by rw [tot_139]
private theorem tot_974 : Nat.totient 974 = 486 := by
  calc
    Nat.totient 974 = Nat.totient (2*487) := by rw [show (2*487 : ℕ) = 974 by decide]
    _ = (2-1) * Nat.totient 487 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 487)
    _ = 486 := by rw [tot_487]
private theorem tot_975 : Nat.totient 975 = 480 := by
  calc
    Nat.totient 975 = Nat.totient (3*325) := by rw [show (3*325 : ℕ) = 975 by decide]
    _ = (3-1) * Nat.totient 325 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 325)
    _ = 480 := by rw [tot_325]
private theorem tot_976 : Nat.totient 976 = 480 := by
  calc
    Nat.totient 976 = Nat.totient (2*488) := by rw [show (2*488 : ℕ) = 976 by decide]
    _ = 2 * Nat.totient 488 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 488)
    _ = 480 := by rw [tot_488]
private theorem tot_977 : Nat.totient 977 = 976 := by
  calc
    Nat.totient 977 = Nat.totient (977*1) := by rw [show (977*1 : ℕ) = 977 by decide]
    _ = (977-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 977) (by decide : ¬ 977 ∣ 1)
    _ = 976 := by rw [tot_1]
private theorem tot_978 : Nat.totient 978 = 324 := by
  calc
    Nat.totient 978 = Nat.totient (2*489) := by rw [show (2*489 : ℕ) = 978 by decide]
    _ = (2-1) * Nat.totient 489 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 489)
    _ = 324 := by rw [tot_489]
private theorem tot_979 : Nat.totient 979 = 880 := by
  calc
    Nat.totient 979 = Nat.totient (11*89) := by rw [show (11*89 : ℕ) = 979 by decide]
    _ = (11-1) * Nat.totient 89 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 11) (by decide : ¬ 11 ∣ 89)
    _ = 880 := by rw [tot_89]
private theorem tot_980 : Nat.totient 980 = 336 := by
  calc
    Nat.totient 980 = Nat.totient (2*490) := by rw [show (2*490 : ℕ) = 980 by decide]
    _ = 2 * Nat.totient 490 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 490)
    _ = 336 := by rw [tot_490]
private theorem tot_981 : Nat.totient 981 = 648 := by
  calc
    Nat.totient 981 = Nat.totient (3*327) := by rw [show (3*327 : ℕ) = 981 by decide]
    _ = 3 * Nat.totient 327 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 327)
    _ = 648 := by rw [tot_327]
private theorem tot_982 : Nat.totient 982 = 490 := by
  calc
    Nat.totient 982 = Nat.totient (2*491) := by rw [show (2*491 : ℕ) = 982 by decide]
    _ = (2-1) * Nat.totient 491 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 491)
    _ = 490 := by rw [tot_491]
private theorem tot_983 : Nat.totient 983 = 982 := by
  calc
    Nat.totient 983 = Nat.totient (983*1) := by rw [show (983*1 : ℕ) = 983 by decide]
    _ = (983-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 983) (by decide : ¬ 983 ∣ 1)
    _ = 982 := by rw [tot_1]
private theorem tot_984 : Nat.totient 984 = 320 := by
  calc
    Nat.totient 984 = Nat.totient (2*492) := by rw [show (2*492 : ℕ) = 984 by decide]
    _ = 2 * Nat.totient 492 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 492)
    _ = 320 := by rw [tot_492]
private theorem tot_985 : Nat.totient 985 = 784 := by
  calc
    Nat.totient 985 = Nat.totient (5*197) := by rw [show (5*197 : ℕ) = 985 by decide]
    _ = (5-1) * Nat.totient 197 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 197)
    _ = 784 := by rw [tot_197]
private theorem tot_986 : Nat.totient 986 = 448 := by
  calc
    Nat.totient 986 = Nat.totient (2*493) := by rw [show (2*493 : ℕ) = 986 by decide]
    _ = (2-1) * Nat.totient 493 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 493)
    _ = 448 := by rw [tot_493]
private theorem tot_987 : Nat.totient 987 = 552 := by
  calc
    Nat.totient 987 = Nat.totient (3*329) := by rw [show (3*329 : ℕ) = 987 by decide]
    _ = (3-1) * Nat.totient 329 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 329)
    _ = 552 := by rw [tot_329]
private theorem tot_988 : Nat.totient 988 = 432 := by
  calc
    Nat.totient 988 = Nat.totient (2*494) := by rw [show (2*494 : ℕ) = 988 by decide]
    _ = 2 * Nat.totient 494 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 494)
    _ = 432 := by rw [tot_494]
private theorem tot_989 : Nat.totient 989 = 924 := by
  calc
    Nat.totient 989 = Nat.totient (23*43) := by rw [show (23*43 : ℕ) = 989 by decide]
    _ = (23-1) * Nat.totient 43 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 23) (by decide : ¬ 23 ∣ 43)
    _ = 924 := by rw [tot_43]
private theorem tot_990 : Nat.totient 990 = 240 := by
  calc
    Nat.totient 990 = Nat.totient (2*495) := by rw [show (2*495 : ℕ) = 990 by decide]
    _ = (2-1) * Nat.totient 495 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 495)
    _ = 240 := by rw [tot_495]
private theorem tot_991 : Nat.totient 991 = 990 := by
  calc
    Nat.totient 991 = Nat.totient (991*1) := by rw [show (991*1 : ℕ) = 991 by decide]
    _ = (991-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 991) (by decide : ¬ 991 ∣ 1)
    _ = 990 := by rw [tot_1]
private theorem tot_992 : Nat.totient 992 = 480 := by
  calc
    Nat.totient 992 = Nat.totient (2*496) := by rw [show (2*496 : ℕ) = 992 by decide]
    _ = 2 * Nat.totient 496 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 496)
    _ = 480 := by rw [tot_496]
private theorem tot_993 : Nat.totient 993 = 660 := by
  calc
    Nat.totient 993 = Nat.totient (3*331) := by rw [show (3*331 : ℕ) = 993 by decide]
    _ = (3-1) * Nat.totient 331 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 331)
    _ = 660 := by rw [tot_331]
private theorem tot_994 : Nat.totient 994 = 420 := by
  calc
    Nat.totient 994 = Nat.totient (2*497) := by rw [show (2*497 : ℕ) = 994 by decide]
    _ = (2-1) * Nat.totient 497 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 497)
    _ = 420 := by rw [tot_497]
private theorem tot_995 : Nat.totient 995 = 792 := by
  calc
    Nat.totient 995 = Nat.totient (5*199) := by rw [show (5*199 : ℕ) = 995 by decide]
    _ = (5-1) * Nat.totient 199 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 199)
    _ = 792 := by rw [tot_199]
private theorem tot_996 : Nat.totient 996 = 328 := by
  calc
    Nat.totient 996 = Nat.totient (2*498) := by rw [show (2*498 : ℕ) = 996 by decide]
    _ = 2 * Nat.totient 498 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 498)
    _ = 328 := by rw [tot_498]
private theorem tot_997 : Nat.totient 997 = 996 := by
  calc
    Nat.totient 997 = Nat.totient (997*1) := by rw [show (997*1 : ℕ) = 997 by decide]
    _ = (997-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 997) (by decide : ¬ 997 ∣ 1)
    _ = 996 := by rw [tot_1]
private theorem tot_998 : Nat.totient 998 = 498 := by
  calc
    Nat.totient 998 = Nat.totient (2*499) := by rw [show (2*499 : ℕ) = 998 by decide]
    _ = (2-1) * Nat.totient 499 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 499)
    _ = 498 := by rw [tot_499]
private theorem tot_999 : Nat.totient 999 = 648 := by
  calc
    Nat.totient 999 = Nat.totient (3*333) := by rw [show (3*333 : ℕ) = 999 by decide]
    _ = 3 * Nat.totient 333 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 333)
    _ = 648 := by rw [tot_333]
private theorem tot_1000 : Nat.totient 1000 = 400 := by
  calc
    Nat.totient 1000 = Nat.totient (2*500) := by rw [show (2*500 : ℕ) = 1000 by decide]
    _ = 2 * Nat.totient 500 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 500)
    _ = 400 := by rw [tot_500]
private theorem tot_1001 : Nat.totient 1001 = 720 := by
  calc
    Nat.totient 1001 = Nat.totient (7*143) := by rw [show (7*143 : ℕ) = 1001 by decide]
    _ = (7-1) * Nat.totient 143 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) (by decide : ¬ 7 ∣ 143)
    _ = 720 := by rw [tot_143]
private theorem tot_1002 : Nat.totient 1002 = 332 := by
  calc
    Nat.totient 1002 = Nat.totient (2*501) := by rw [show (2*501 : ℕ) = 1002 by decide]
    _ = (2-1) * Nat.totient 501 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 501)
    _ = 332 := by rw [tot_501]
private theorem tot_1003 : Nat.totient 1003 = 928 := by
  calc
    Nat.totient 1003 = Nat.totient (17*59) := by rw [show (17*59 : ℕ) = 1003 by decide]
    _ = (17-1) * Nat.totient 59 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 17) (by decide : ¬ 17 ∣ 59)
    _ = 928 := by rw [tot_59]
private theorem tot_1004 : Nat.totient 1004 = 500 := by
  calc
    Nat.totient 1004 = Nat.totient (2*502) := by rw [show (2*502 : ℕ) = 1004 by decide]
    _ = 2 * Nat.totient 502 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 502)
    _ = 500 := by rw [tot_502]
private theorem tot_1005 : Nat.totient 1005 = 528 := by
  calc
    Nat.totient 1005 = Nat.totient (3*335) := by rw [show (3*335 : ℕ) = 1005 by decide]
    _ = (3-1) * Nat.totient 335 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 335)
    _ = 528 := by rw [tot_335]
private theorem tot_1006 : Nat.totient 1006 = 502 := by
  calc
    Nat.totient 1006 = Nat.totient (2*503) := by rw [show (2*503 : ℕ) = 1006 by decide]
    _ = (2-1) * Nat.totient 503 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 503)
    _ = 502 := by rw [tot_503]
private theorem tot_1007 : Nat.totient 1007 = 936 := by
  calc
    Nat.totient 1007 = Nat.totient (19*53) := by rw [show (19*53 : ℕ) = 1007 by decide]
    _ = (19-1) * Nat.totient 53 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 19) (by decide : ¬ 19 ∣ 53)
    _ = 936 := by rw [tot_53]
private theorem tot_1008 : Nat.totient 1008 = 288 := by
  calc
    Nat.totient 1008 = Nat.totient (2*504) := by rw [show (2*504 : ℕ) = 1008 by decide]
    _ = 2 * Nat.totient 504 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 504)
    _ = 288 := by rw [tot_504]
private theorem tot_1009 : Nat.totient 1009 = 1008 := by
  calc
    Nat.totient 1009 = Nat.totient (1009*1) := by rw [show (1009*1 : ℕ) = 1009 by decide]
    _ = (1009-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 1009) (by decide : ¬ 1009 ∣ 1)
    _ = 1008 := by rw [tot_1]
private theorem tot_1010 : Nat.totient 1010 = 400 := by
  calc
    Nat.totient 1010 = Nat.totient (2*505) := by rw [show (2*505 : ℕ) = 1010 by decide]
    _ = (2-1) * Nat.totient 505 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 505)
    _ = 400 := by rw [tot_505]
private theorem tot_1011 : Nat.totient 1011 = 672 := by
  calc
    Nat.totient 1011 = Nat.totient (3*337) := by rw [show (3*337 : ℕ) = 1011 by decide]
    _ = (3-1) * Nat.totient 337 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 337)
    _ = 672 := by rw [tot_337]
private theorem tot_1012 : Nat.totient 1012 = 440 := by
  calc
    Nat.totient 1012 = Nat.totient (2*506) := by rw [show (2*506 : ℕ) = 1012 by decide]
    _ = 2 * Nat.totient 506 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 506)
    _ = 440 := by rw [tot_506]
private theorem tot_1013 : Nat.totient 1013 = 1012 := by
  calc
    Nat.totient 1013 = Nat.totient (1013*1) := by rw [show (1013*1 : ℕ) = 1013 by decide]
    _ = (1013-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 1013) (by decide : ¬ 1013 ∣ 1)
    _ = 1012 := by rw [tot_1]
private theorem tot_1014 : Nat.totient 1014 = 312 := by
  calc
    Nat.totient 1014 = Nat.totient (2*507) := by rw [show (2*507 : ℕ) = 1014 by decide]
    _ = (2-1) * Nat.totient 507 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 507)
    _ = 312 := by rw [tot_507]
private theorem tot_1015 : Nat.totient 1015 = 672 := by
  calc
    Nat.totient 1015 = Nat.totient (5*203) := by rw [show (5*203 : ℕ) = 1015 by decide]
    _ = (5-1) * Nat.totient 203 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) (by decide : ¬ 5 ∣ 203)
    _ = 672 := by rw [tot_203]
private theorem tot_1016 : Nat.totient 1016 = 504 := by
  calc
    Nat.totient 1016 = Nat.totient (2*508) := by rw [show (2*508 : ℕ) = 1016 by decide]
    _ = 2 * Nat.totient 508 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 508)
    _ = 504 := by rw [tot_508]
private theorem tot_1017 : Nat.totient 1017 = 672 := by
  calc
    Nat.totient 1017 = Nat.totient (3*339) := by rw [show (3*339 : ℕ) = 1017 by decide]
    _ = 3 * Nat.totient 339 := Nat.totient_mul_of_dvd (by decide : 3 ∣ 339)
    _ = 672 := by rw [tot_339]
private theorem tot_1018 : Nat.totient 1018 = 508 := by
  calc
    Nat.totient 1018 = Nat.totient (2*509) := by rw [show (2*509 : ℕ) = 1018 by decide]
    _ = (2-1) * Nat.totient 509 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 509)
    _ = 508 := by rw [tot_509]
private theorem tot_1019 : Nat.totient 1019 = 1018 := by
  calc
    Nat.totient 1019 = Nat.totient (1019*1) := by rw [show (1019*1 : ℕ) = 1019 by decide]
    _ = (1019-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 1019) (by decide : ¬ 1019 ∣ 1)
    _ = 1018 := by rw [tot_1]
private theorem tot_1020 : Nat.totient 1020 = 256 := by
  calc
    Nat.totient 1020 = Nat.totient (2*510) := by rw [show (2*510 : ℕ) = 1020 by decide]
    _ = 2 * Nat.totient 510 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 510)
    _ = 256 := by rw [tot_510]
private theorem tot_1021 : Nat.totient 1021 = 1020 := by
  calc
    Nat.totient 1021 = Nat.totient (1021*1) := by rw [show (1021*1 : ℕ) = 1021 by decide]
    _ = (1021-1) * Nat.totient 1 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 1021) (by decide : ¬ 1021 ∣ 1)
    _ = 1020 := by rw [tot_1]
private theorem tot_1022 : Nat.totient 1022 = 432 := by
  calc
    Nat.totient 1022 = Nat.totient (2*511) := by rw [show (2*511 : ℕ) = 1022 by decide]
    _ = (2-1) * Nat.totient 511 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 2) (by decide : ¬ 2 ∣ 511)
    _ = 432 := by rw [tot_511]
private theorem tot_1023 : Nat.totient 1023 = 600 := by
  calc
    Nat.totient 1023 = Nat.totient (3*341) := by rw [show (3*341 : ℕ) = 1023 by decide]
    _ = (3-1) * Nat.totient 341 := Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 3) (by decide : ¬ 3 ∣ 341)
    _ = 600 := by rw [tot_341]
private theorem tot_1024 : Nat.totient 1024 = 512 := by
  calc
    Nat.totient 1024 = Nat.totient (2*512) := by rw [show (2*512 : ℕ) = 1024 by decide]
    _ = 2 * Nat.totient 512 := Nat.totient_mul_of_dvd (by decide : 2 ∣ 512)
    _ = 512 := by rw [tot_512]

theorem phi136 : Nat.totient 136 = 64 := tot_136
theorem phi888 : Nat.totient 888 = 288 := tot_888
theorem phi160 : Nat.totient 160 = 64 := tot_160
theorem phi864 : Nat.totient 864 = 288 := tot_864
theorem phi1024 : Nat.totient 1024 = 512 := tot_1024

theorem rank_gap : Q.rank - P.rank = 1 := by rw [rank_Q, rank_P]
theorem dim_decomposition : (120 : ℕ) + 36 + 3 + 1 = 160 := by decide
theorem master_expansion (x : ℤ) :
    (160*x-36)*(160*x-37) = 25600*x^2-11680*x+1332 := by ring
theorem totient_rank_bridge : Nat.totient 888 = 8 * P.rank := by
  rw [phi888, rank_P]
theorem shell_rank_bridge : (888 : ℕ) = 24 * Q.rank := by rw [rank_Q]
theorem totient_factorization :
    (888:ℚ)*(1/2)*(2/3)*(36/37) = 288 := by norm_num
theorem totient_ratio :
    (288:ℚ)/888 = 36/(3*37) := by norm_num
theorem totient_combined : Nat.totient 888 = Nat.totient 136 * 9 / 2 := by
  rw [phi888, phi136]
theorem euler_deficit :
    Nat.totient 1024 - Nat.totient 136 - Nat.totient 888 = 160 := by
  rw [phi1024, phi136, phi888]

-- A codon is an ordered triple of four nucleotide labels.
abbrev Codon := Fin 4 × Fin 4 × Fin 4
def hamming (a b : Codon) : ℕ :=
  (if a.1 = b.1 then 0 else 1) +
  (if a.2.1 = b.2.1 then 0 else 1) +
  (if a.2.2 = b.2.2 then 0 else 1)
def lexBefore (a b : Codon) : Prop :=
  a.1 < b.1 ∨
  (a.1 = b.1 ∧ a.2.1 < b.2.1) ∨
  (a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)
instance (a b : Codon) : Decidable (lexBefore a b) := by
  unfold lexBefore
  infer_instance
def mutationEdges : Finset (Codon × Codon) :=
  Finset.univ.filter (fun e => hamming e.1 e.2 = 1 ∧ lexBefore e.1 e.2)
theorem codon_count : Fintype.card Codon = 64 := by decide +kernel
theorem mutation_edges : mutationEdges.card = 288 := by decide +kernel
theorem codon_totient_bridge : Nat.totient 136 = Fintype.card Codon := by
  rw [phi136, codon_count]
theorem mutation_totient_bridge : Nat.totient 888 = mutationEdges.card := by
  rw [phi888, mutation_edges]

-- Exhaustive finite inverse-totient test, scoped to positive splits of 1024.
def splits : List ℕ :=
  (List.range 1024).filter (fun a =>
    decide (0 < a ∧ Nat.totient a = 64 ∧ Nat.totient (1024-a) = 288))
-- Attempt direct kernel reduction of the entire finite enumeration.
private def splitRange (s n : Nat) : List Nat :=
  (List.range' s n).filter (fun a => decide (0 < a ∧ Nat.totient a = 64 ∧ Nat.totient (1024-a) = 288))
private theorem splitRange_add (s a b : Nat) : splitRange s (a+b) = splitRange s a ++ splitRange (s+a) b := by
  unfold splitRange
  rw [← List.range'_append_1, List.filter_append]

private theorem split_0 : splitRange 0 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_0, tot_1, tot_2, tot_3, tot_4, tot_5, tot_6, tot_7, tot_8, tot_9, tot_10, tot_11, tot_12, tot_13, tot_14, tot_15, tot_1009, tot_1010, tot_1011, tot_1012, tot_1013, tot_1014, tot_1015, tot_1016, tot_1017, tot_1018, tot_1019, tot_1020, tot_1021, tot_1022, tot_1023, tot_1024]
private theorem totalSplit_16 : splitRange 0 16 = [] := by
  exact split_0
private theorem split_16 : splitRange 16 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_16, tot_17, tot_18, tot_19, tot_20, tot_21, tot_22, tot_23, tot_24, tot_25, tot_26, tot_27, tot_28, tot_29, tot_30, tot_31, tot_993, tot_994, tot_995, tot_996, tot_997, tot_998, tot_999, tot_1000, tot_1001, tot_1002, tot_1003, tot_1004, tot_1005, tot_1006, tot_1007, tot_1008]
private theorem totalSplit_32 : splitRange 0 32 = [] := by
  calc
    splitRange 0 32 = splitRange 0 16 ++ splitRange 16 16 := by simpa only [Nat.zero_add] using splitRange_add 0 16 16
    _ = [] := by rw [totalSplit_16,split_16]; rfl
private theorem split_32 : splitRange 32 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_32, tot_33, tot_34, tot_35, tot_36, tot_37, tot_38, tot_39, tot_40, tot_41, tot_42, tot_43, tot_44, tot_45, tot_46, tot_47, tot_977, tot_978, tot_979, tot_980, tot_981, tot_982, tot_983, tot_984, tot_985, tot_986, tot_987, tot_988, tot_989, tot_990, tot_991, tot_992]
private theorem totalSplit_48 : splitRange 0 48 = [] := by
  calc
    splitRange 0 48 = splitRange 0 32 ++ splitRange 32 16 := by simpa only [Nat.zero_add] using splitRange_add 0 32 16
    _ = [] := by rw [totalSplit_32,split_32]; rfl
private theorem split_48 : splitRange 48 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_48, tot_49, tot_50, tot_51, tot_52, tot_53, tot_54, tot_55, tot_56, tot_57, tot_58, tot_59, tot_60, tot_61, tot_62, tot_63, tot_961, tot_962, tot_963, tot_964, tot_965, tot_966, tot_967, tot_968, tot_969, tot_970, tot_971, tot_972, tot_973, tot_974, tot_975, tot_976]
private theorem totalSplit_64 : splitRange 0 64 = [] := by
  calc
    splitRange 0 64 = splitRange 0 48 ++ splitRange 48 16 := by simpa only [Nat.zero_add] using splitRange_add 0 48 16
    _ = [] := by rw [totalSplit_48,split_48]; rfl
private theorem split_64 : splitRange 64 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_64, tot_65, tot_66, tot_67, tot_68, tot_69, tot_70, tot_71, tot_72, tot_73, tot_74, tot_75, tot_76, tot_77, tot_78, tot_79, tot_945, tot_946, tot_947, tot_948, tot_949, tot_950, tot_951, tot_952, tot_953, tot_954, tot_955, tot_956, tot_957, tot_958, tot_959, tot_960]
private theorem totalSplit_80 : splitRange 0 80 = [] := by
  calc
    splitRange 0 80 = splitRange 0 64 ++ splitRange 64 16 := by simpa only [Nat.zero_add] using splitRange_add 0 64 16
    _ = [] := by rw [totalSplit_64,split_64]; rfl
private theorem split_80 : splitRange 80 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_80, tot_81, tot_82, tot_83, tot_84, tot_85, tot_86, tot_87, tot_88, tot_89, tot_90, tot_91, tot_92, tot_93, tot_94, tot_95, tot_929, tot_930, tot_931, tot_932, tot_933, tot_934, tot_935, tot_936, tot_937, tot_938, tot_939, tot_940, tot_941, tot_942, tot_943, tot_944]
private theorem totalSplit_96 : splitRange 0 96 = [] := by
  calc
    splitRange 0 96 = splitRange 0 80 ++ splitRange 80 16 := by simpa only [Nat.zero_add] using splitRange_add 0 80 16
    _ = [] := by rw [totalSplit_80,split_80]; rfl
private theorem split_96 : splitRange 96 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_96, tot_97, tot_98, tot_99, tot_100, tot_101, tot_102, tot_103, tot_104, tot_105, tot_106, tot_107, tot_108, tot_109, tot_110, tot_111, tot_913, tot_914, tot_915, tot_916, tot_917, tot_918, tot_919, tot_920, tot_921, tot_922, tot_923, tot_924, tot_925, tot_926, tot_927, tot_928]
private theorem totalSplit_112 : splitRange 0 112 = [] := by
  calc
    splitRange 0 112 = splitRange 0 96 ++ splitRange 96 16 := by simpa only [Nat.zero_add] using splitRange_add 0 96 16
    _ = [] := by rw [totalSplit_96,split_96]; rfl
private theorem split_112 : splitRange 112 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_112, tot_113, tot_114, tot_115, tot_116, tot_117, tot_118, tot_119, tot_120, tot_121, tot_122, tot_123, tot_124, tot_125, tot_126, tot_127, tot_897, tot_898, tot_899, tot_900, tot_901, tot_902, tot_903, tot_904, tot_905, tot_906, tot_907, tot_908, tot_909, tot_910, tot_911, tot_912]
private theorem totalSplit_128 : splitRange 0 128 = [] := by
  calc
    splitRange 0 128 = splitRange 0 112 ++ splitRange 112 16 := by simpa only [Nat.zero_add] using splitRange_add 0 112 16
    _ = [] := by rw [totalSplit_112,split_112]; rfl
private theorem split_128 : splitRange 128 16 = [136] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_128, tot_129, tot_130, tot_131, tot_132, tot_133, tot_134, tot_135, tot_136, tot_137, tot_138, tot_139, tot_140, tot_141, tot_142, tot_143, tot_881, tot_882, tot_883, tot_884, tot_885, tot_886, tot_887, tot_888, tot_889, tot_890, tot_891, tot_892, tot_893, tot_894, tot_895, tot_896]
private theorem totalSplit_144 : splitRange 0 144 = [136] := by
  calc
    splitRange 0 144 = splitRange 0 128 ++ splitRange 128 16 := by simpa only [Nat.zero_add] using splitRange_add 0 128 16
    _ = [136] := by rw [totalSplit_128,split_128]; rfl
private theorem split_144 : splitRange 144 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_144, tot_145, tot_146, tot_147, tot_148, tot_149, tot_150, tot_151, tot_152, tot_153, tot_154, tot_155, tot_156, tot_157, tot_158, tot_159, tot_865, tot_866, tot_867, tot_868, tot_869, tot_870, tot_871, tot_872, tot_873, tot_874, tot_875, tot_876, tot_877, tot_878, tot_879, tot_880]
private theorem totalSplit_160 : splitRange 0 160 = [136] := by
  calc
    splitRange 0 160 = splitRange 0 144 ++ splitRange 144 16 := by simpa only [Nat.zero_add] using splitRange_add 0 144 16
    _ = [136] := by rw [totalSplit_144,split_144]; rfl
private theorem split_160 : splitRange 160 16 = [160] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_160, tot_161, tot_162, tot_163, tot_164, tot_165, tot_166, tot_167, tot_168, tot_169, tot_170, tot_171, tot_172, tot_173, tot_174, tot_175, tot_849, tot_850, tot_851, tot_852, tot_853, tot_854, tot_855, tot_856, tot_857, tot_858, tot_859, tot_860, tot_861, tot_862, tot_863, tot_864]
private theorem totalSplit_176 : splitRange 0 176 = [136, 160] := by
  calc
    splitRange 0 176 = splitRange 0 160 ++ splitRange 160 16 := by simpa only [Nat.zero_add] using splitRange_add 0 160 16
    _ = [136, 160] := by rw [totalSplit_160,split_160]; rfl
private theorem split_176 : splitRange 176 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_176, tot_177, tot_178, tot_179, tot_180, tot_181, tot_182, tot_183, tot_184, tot_185, tot_186, tot_187, tot_188, tot_189, tot_190, tot_191, tot_833, tot_834, tot_835, tot_836, tot_837, tot_838, tot_839, tot_840, tot_841, tot_842, tot_843, tot_844, tot_845, tot_846, tot_847, tot_848]
private theorem totalSplit_192 : splitRange 0 192 = [136, 160] := by
  calc
    splitRange 0 192 = splitRange 0 176 ++ splitRange 176 16 := by simpa only [Nat.zero_add] using splitRange_add 0 176 16
    _ = [136, 160] := by rw [totalSplit_176,split_176]; rfl
private theorem split_192 : splitRange 192 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_192, tot_193, tot_194, tot_195, tot_196, tot_197, tot_198, tot_199, tot_200, tot_201, tot_202, tot_203, tot_204, tot_205, tot_206, tot_207, tot_817, tot_818, tot_819, tot_820, tot_821, tot_822, tot_823, tot_824, tot_825, tot_826, tot_827, tot_828, tot_829, tot_830, tot_831, tot_832]
private theorem totalSplit_208 : splitRange 0 208 = [136, 160] := by
  calc
    splitRange 0 208 = splitRange 0 192 ++ splitRange 192 16 := by simpa only [Nat.zero_add] using splitRange_add 0 192 16
    _ = [136, 160] := by rw [totalSplit_192,split_192]; rfl
private theorem split_208 : splitRange 208 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_208, tot_209, tot_210, tot_211, tot_212, tot_213, tot_214, tot_215, tot_216, tot_217, tot_218, tot_219, tot_220, tot_221, tot_222, tot_223, tot_801, tot_802, tot_803, tot_804, tot_805, tot_806, tot_807, tot_808, tot_809, tot_810, tot_811, tot_812, tot_813, tot_814, tot_815, tot_816]
private theorem totalSplit_224 : splitRange 0 224 = [136, 160] := by
  calc
    splitRange 0 224 = splitRange 0 208 ++ splitRange 208 16 := by simpa only [Nat.zero_add] using splitRange_add 0 208 16
    _ = [136, 160] := by rw [totalSplit_208,split_208]; rfl
private theorem split_224 : splitRange 224 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_224, tot_225, tot_226, tot_227, tot_228, tot_229, tot_230, tot_231, tot_232, tot_233, tot_234, tot_235, tot_236, tot_237, tot_238, tot_239, tot_785, tot_786, tot_787, tot_788, tot_789, tot_790, tot_791, tot_792, tot_793, tot_794, tot_795, tot_796, tot_797, tot_798, tot_799, tot_800]
private theorem totalSplit_240 : splitRange 0 240 = [136, 160] := by
  calc
    splitRange 0 240 = splitRange 0 224 ++ splitRange 224 16 := by simpa only [Nat.zero_add] using splitRange_add 0 224 16
    _ = [136, 160] := by rw [totalSplit_224,split_224]; rfl
private theorem split_240 : splitRange 240 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_240, tot_241, tot_242, tot_243, tot_244, tot_245, tot_246, tot_247, tot_248, tot_249, tot_250, tot_251, tot_252, tot_253, tot_254, tot_255, tot_769, tot_770, tot_771, tot_772, tot_773, tot_774, tot_775, tot_776, tot_777, tot_778, tot_779, tot_780, tot_781, tot_782, tot_783, tot_784]
private theorem totalSplit_256 : splitRange 0 256 = [136, 160] := by
  calc
    splitRange 0 256 = splitRange 0 240 ++ splitRange 240 16 := by simpa only [Nat.zero_add] using splitRange_add 0 240 16
    _ = [136, 160] := by rw [totalSplit_240,split_240]; rfl
private theorem split_256 : splitRange 256 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_256, tot_257, tot_258, tot_259, tot_260, tot_261, tot_262, tot_263, tot_264, tot_265, tot_266, tot_267, tot_268, tot_269, tot_270, tot_271, tot_753, tot_754, tot_755, tot_756, tot_757, tot_758, tot_759, tot_760, tot_761, tot_762, tot_763, tot_764, tot_765, tot_766, tot_767, tot_768]
private theorem totalSplit_272 : splitRange 0 272 = [136, 160] := by
  calc
    splitRange 0 272 = splitRange 0 256 ++ splitRange 256 16 := by simpa only [Nat.zero_add] using splitRange_add 0 256 16
    _ = [136, 160] := by rw [totalSplit_256,split_256]; rfl
private theorem split_272 : splitRange 272 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_272, tot_273, tot_274, tot_275, tot_276, tot_277, tot_278, tot_279, tot_280, tot_281, tot_282, tot_283, tot_284, tot_285, tot_286, tot_287, tot_737, tot_738, tot_739, tot_740, tot_741, tot_742, tot_743, tot_744, tot_745, tot_746, tot_747, tot_748, tot_749, tot_750, tot_751, tot_752]
private theorem totalSplit_288 : splitRange 0 288 = [136, 160] := by
  calc
    splitRange 0 288 = splitRange 0 272 ++ splitRange 272 16 := by simpa only [Nat.zero_add] using splitRange_add 0 272 16
    _ = [136, 160] := by rw [totalSplit_272,split_272]; rfl
private theorem split_288 : splitRange 288 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_288, tot_289, tot_290, tot_291, tot_292, tot_293, tot_294, tot_295, tot_296, tot_297, tot_298, tot_299, tot_300, tot_301, tot_302, tot_303, tot_721, tot_722, tot_723, tot_724, tot_725, tot_726, tot_727, tot_728, tot_729, tot_730, tot_731, tot_732, tot_733, tot_734, tot_735, tot_736]
private theorem totalSplit_304 : splitRange 0 304 = [136, 160] := by
  calc
    splitRange 0 304 = splitRange 0 288 ++ splitRange 288 16 := by simpa only [Nat.zero_add] using splitRange_add 0 288 16
    _ = [136, 160] := by rw [totalSplit_288,split_288]; rfl
private theorem split_304 : splitRange 304 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_304, tot_305, tot_306, tot_307, tot_308, tot_309, tot_310, tot_311, tot_312, tot_313, tot_314, tot_315, tot_316, tot_317, tot_318, tot_319, tot_705, tot_706, tot_707, tot_708, tot_709, tot_710, tot_711, tot_712, tot_713, tot_714, tot_715, tot_716, tot_717, tot_718, tot_719, tot_720]
private theorem totalSplit_320 : splitRange 0 320 = [136, 160] := by
  calc
    splitRange 0 320 = splitRange 0 304 ++ splitRange 304 16 := by simpa only [Nat.zero_add] using splitRange_add 0 304 16
    _ = [136, 160] := by rw [totalSplit_304,split_304]; rfl
private theorem split_320 : splitRange 320 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_320, tot_321, tot_322, tot_323, tot_324, tot_325, tot_326, tot_327, tot_328, tot_329, tot_330, tot_331, tot_332, tot_333, tot_334, tot_335, tot_689, tot_690, tot_691, tot_692, tot_693, tot_694, tot_695, tot_696, tot_697, tot_698, tot_699, tot_700, tot_701, tot_702, tot_703, tot_704]
private theorem totalSplit_336 : splitRange 0 336 = [136, 160] := by
  calc
    splitRange 0 336 = splitRange 0 320 ++ splitRange 320 16 := by simpa only [Nat.zero_add] using splitRange_add 0 320 16
    _ = [136, 160] := by rw [totalSplit_320,split_320]; rfl
private theorem split_336 : splitRange 336 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_336, tot_337, tot_338, tot_339, tot_340, tot_341, tot_342, tot_343, tot_344, tot_345, tot_346, tot_347, tot_348, tot_349, tot_350, tot_351, tot_673, tot_674, tot_675, tot_676, tot_677, tot_678, tot_679, tot_680, tot_681, tot_682, tot_683, tot_684, tot_685, tot_686, tot_687, tot_688]
private theorem totalSplit_352 : splitRange 0 352 = [136, 160] := by
  calc
    splitRange 0 352 = splitRange 0 336 ++ splitRange 336 16 := by simpa only [Nat.zero_add] using splitRange_add 0 336 16
    _ = [136, 160] := by rw [totalSplit_336,split_336]; rfl
private theorem split_352 : splitRange 352 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_352, tot_353, tot_354, tot_355, tot_356, tot_357, tot_358, tot_359, tot_360, tot_361, tot_362, tot_363, tot_364, tot_365, tot_366, tot_367, tot_657, tot_658, tot_659, tot_660, tot_661, tot_662, tot_663, tot_664, tot_665, tot_666, tot_667, tot_668, tot_669, tot_670, tot_671, tot_672]
private theorem totalSplit_368 : splitRange 0 368 = [136, 160] := by
  calc
    splitRange 0 368 = splitRange 0 352 ++ splitRange 352 16 := by simpa only [Nat.zero_add] using splitRange_add 0 352 16
    _ = [136, 160] := by rw [totalSplit_352,split_352]; rfl
private theorem split_368 : splitRange 368 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_368, tot_369, tot_370, tot_371, tot_372, tot_373, tot_374, tot_375, tot_376, tot_377, tot_378, tot_379, tot_380, tot_381, tot_382, tot_383, tot_641, tot_642, tot_643, tot_644, tot_645, tot_646, tot_647, tot_648, tot_649, tot_650, tot_651, tot_652, tot_653, tot_654, tot_655, tot_656]
private theorem totalSplit_384 : splitRange 0 384 = [136, 160] := by
  calc
    splitRange 0 384 = splitRange 0 368 ++ splitRange 368 16 := by simpa only [Nat.zero_add] using splitRange_add 0 368 16
    _ = [136, 160] := by rw [totalSplit_368,split_368]; rfl
private theorem split_384 : splitRange 384 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_384, tot_385, tot_386, tot_387, tot_388, tot_389, tot_390, tot_391, tot_392, tot_393, tot_394, tot_395, tot_396, tot_397, tot_398, tot_399, tot_625, tot_626, tot_627, tot_628, tot_629, tot_630, tot_631, tot_632, tot_633, tot_634, tot_635, tot_636, tot_637, tot_638, tot_639, tot_640]
private theorem totalSplit_400 : splitRange 0 400 = [136, 160] := by
  calc
    splitRange 0 400 = splitRange 0 384 ++ splitRange 384 16 := by simpa only [Nat.zero_add] using splitRange_add 0 384 16
    _ = [136, 160] := by rw [totalSplit_384,split_384]; rfl
private theorem split_400 : splitRange 400 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_400, tot_401, tot_402, tot_403, tot_404, tot_405, tot_406, tot_407, tot_408, tot_409, tot_410, tot_411, tot_412, tot_413, tot_414, tot_415, tot_609, tot_610, tot_611, tot_612, tot_613, tot_614, tot_615, tot_616, tot_617, tot_618, tot_619, tot_620, tot_621, tot_622, tot_623, tot_624]
private theorem totalSplit_416 : splitRange 0 416 = [136, 160] := by
  calc
    splitRange 0 416 = splitRange 0 400 ++ splitRange 400 16 := by simpa only [Nat.zero_add] using splitRange_add 0 400 16
    _ = [136, 160] := by rw [totalSplit_400,split_400]; rfl
private theorem split_416 : splitRange 416 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_416, tot_417, tot_418, tot_419, tot_420, tot_421, tot_422, tot_423, tot_424, tot_425, tot_426, tot_427, tot_428, tot_429, tot_430, tot_431, tot_593, tot_594, tot_595, tot_596, tot_597, tot_598, tot_599, tot_600, tot_601, tot_602, tot_603, tot_604, tot_605, tot_606, tot_607, tot_608]
private theorem totalSplit_432 : splitRange 0 432 = [136, 160] := by
  calc
    splitRange 0 432 = splitRange 0 416 ++ splitRange 416 16 := by simpa only [Nat.zero_add] using splitRange_add 0 416 16
    _ = [136, 160] := by rw [totalSplit_416,split_416]; rfl
private theorem split_432 : splitRange 432 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_432, tot_433, tot_434, tot_435, tot_436, tot_437, tot_438, tot_439, tot_440, tot_441, tot_442, tot_443, tot_444, tot_445, tot_446, tot_447, tot_577, tot_578, tot_579, tot_580, tot_581, tot_582, tot_583, tot_584, tot_585, tot_586, tot_587, tot_588, tot_589, tot_590, tot_591, tot_592]
private theorem totalSplit_448 : splitRange 0 448 = [136, 160] := by
  calc
    splitRange 0 448 = splitRange 0 432 ++ splitRange 432 16 := by simpa only [Nat.zero_add] using splitRange_add 0 432 16
    _ = [136, 160] := by rw [totalSplit_432,split_432]; rfl
private theorem split_448 : splitRange 448 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_448, tot_449, tot_450, tot_451, tot_452, tot_453, tot_454, tot_455, tot_456, tot_457, tot_458, tot_459, tot_460, tot_461, tot_462, tot_463, tot_561, tot_562, tot_563, tot_564, tot_565, tot_566, tot_567, tot_568, tot_569, tot_570, tot_571, tot_572, tot_573, tot_574, tot_575, tot_576]
private theorem totalSplit_464 : splitRange 0 464 = [136, 160] := by
  calc
    splitRange 0 464 = splitRange 0 448 ++ splitRange 448 16 := by simpa only [Nat.zero_add] using splitRange_add 0 448 16
    _ = [136, 160] := by rw [totalSplit_448,split_448]; rfl
private theorem split_464 : splitRange 464 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_464, tot_465, tot_466, tot_467, tot_468, tot_469, tot_470, tot_471, tot_472, tot_473, tot_474, tot_475, tot_476, tot_477, tot_478, tot_479, tot_545, tot_546, tot_547, tot_548, tot_549, tot_550, tot_551, tot_552, tot_553, tot_554, tot_555, tot_556, tot_557, tot_558, tot_559, tot_560]
private theorem totalSplit_480 : splitRange 0 480 = [136, 160] := by
  calc
    splitRange 0 480 = splitRange 0 464 ++ splitRange 464 16 := by simpa only [Nat.zero_add] using splitRange_add 0 464 16
    _ = [136, 160] := by rw [totalSplit_464,split_464]; rfl
private theorem split_480 : splitRange 480 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_480, tot_481, tot_482, tot_483, tot_484, tot_485, tot_486, tot_487, tot_488, tot_489, tot_490, tot_491, tot_492, tot_493, tot_494, tot_495, tot_529, tot_530, tot_531, tot_532, tot_533, tot_534, tot_535, tot_536, tot_537, tot_538, tot_539, tot_540, tot_541, tot_542, tot_543, tot_544]
private theorem totalSplit_496 : splitRange 0 496 = [136, 160] := by
  calc
    splitRange 0 496 = splitRange 0 480 ++ splitRange 480 16 := by simpa only [Nat.zero_add] using splitRange_add 0 480 16
    _ = [136, 160] := by rw [totalSplit_480,split_480]; rfl
private theorem split_496 : splitRange 496 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_496, tot_497, tot_498, tot_499, tot_500, tot_501, tot_502, tot_503, tot_504, tot_505, tot_506, tot_507, tot_508, tot_509, tot_510, tot_511, tot_513, tot_514, tot_515, tot_516, tot_517, tot_518, tot_519, tot_520, tot_521, tot_522, tot_523, tot_524, tot_525, tot_526, tot_527, tot_528]
private theorem totalSplit_512 : splitRange 0 512 = [136, 160] := by
  calc
    splitRange 0 512 = splitRange 0 496 ++ splitRange 496 16 := by simpa only [Nat.zero_add] using splitRange_add 0 496 16
    _ = [136, 160] := by rw [totalSplit_496,split_496]; rfl
private theorem split_512 : splitRange 512 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_497, tot_498, tot_499, tot_500, tot_501, tot_502, tot_503, tot_504, tot_505, tot_506, tot_507, tot_508, tot_509, tot_510, tot_511, tot_512, tot_513, tot_514, tot_515, tot_516, tot_517, tot_518, tot_519, tot_520, tot_521, tot_522, tot_523, tot_524, tot_525, tot_526, tot_527]
private theorem totalSplit_528 : splitRange 0 528 = [136, 160] := by
  calc
    splitRange 0 528 = splitRange 0 512 ++ splitRange 512 16 := by simpa only [Nat.zero_add] using splitRange_add 0 512 16
    _ = [136, 160] := by rw [totalSplit_512,split_512]; rfl
private theorem split_528 : splitRange 528 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_481, tot_482, tot_483, tot_484, tot_485, tot_486, tot_487, tot_488, tot_489, tot_490, tot_491, tot_492, tot_493, tot_494, tot_495, tot_496, tot_528, tot_529, tot_530, tot_531, tot_532, tot_533, tot_534, tot_535, tot_536, tot_537, tot_538, tot_539, tot_540, tot_541, tot_542, tot_543]
private theorem totalSplit_544 : splitRange 0 544 = [136, 160] := by
  calc
    splitRange 0 544 = splitRange 0 528 ++ splitRange 528 16 := by simpa only [Nat.zero_add] using splitRange_add 0 528 16
    _ = [136, 160] := by rw [totalSplit_528,split_528]; rfl
private theorem split_544 : splitRange 544 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_465, tot_466, tot_467, tot_468, tot_469, tot_470, tot_471, tot_472, tot_473, tot_474, tot_475, tot_476, tot_477, tot_478, tot_479, tot_480, tot_544, tot_545, tot_546, tot_547, tot_548, tot_549, tot_550, tot_551, tot_552, tot_553, tot_554, tot_555, tot_556, tot_557, tot_558, tot_559]
private theorem totalSplit_560 : splitRange 0 560 = [136, 160] := by
  calc
    splitRange 0 560 = splitRange 0 544 ++ splitRange 544 16 := by simpa only [Nat.zero_add] using splitRange_add 0 544 16
    _ = [136, 160] := by rw [totalSplit_544,split_544]; rfl
private theorem split_560 : splitRange 560 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_449, tot_450, tot_451, tot_452, tot_453, tot_454, tot_455, tot_456, tot_457, tot_458, tot_459, tot_460, tot_461, tot_462, tot_463, tot_464, tot_560, tot_561, tot_562, tot_563, tot_564, tot_565, tot_566, tot_567, tot_568, tot_569, tot_570, tot_571, tot_572, tot_573, tot_574, tot_575]
private theorem totalSplit_576 : splitRange 0 576 = [136, 160] := by
  calc
    splitRange 0 576 = splitRange 0 560 ++ splitRange 560 16 := by simpa only [Nat.zero_add] using splitRange_add 0 560 16
    _ = [136, 160] := by rw [totalSplit_560,split_560]; rfl
private theorem split_576 : splitRange 576 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_433, tot_434, tot_435, tot_436, tot_437, tot_438, tot_439, tot_440, tot_441, tot_442, tot_443, tot_444, tot_445, tot_446, tot_447, tot_448, tot_576, tot_577, tot_578, tot_579, tot_580, tot_581, tot_582, tot_583, tot_584, tot_585, tot_586, tot_587, tot_588, tot_589, tot_590, tot_591]
private theorem totalSplit_592 : splitRange 0 592 = [136, 160] := by
  calc
    splitRange 0 592 = splitRange 0 576 ++ splitRange 576 16 := by simpa only [Nat.zero_add] using splitRange_add 0 576 16
    _ = [136, 160] := by rw [totalSplit_576,split_576]; rfl
private theorem split_592 : splitRange 592 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_417, tot_418, tot_419, tot_420, tot_421, tot_422, tot_423, tot_424, tot_425, tot_426, tot_427, tot_428, tot_429, tot_430, tot_431, tot_432, tot_592, tot_593, tot_594, tot_595, tot_596, tot_597, tot_598, tot_599, tot_600, tot_601, tot_602, tot_603, tot_604, tot_605, tot_606, tot_607]
private theorem totalSplit_608 : splitRange 0 608 = [136, 160] := by
  calc
    splitRange 0 608 = splitRange 0 592 ++ splitRange 592 16 := by simpa only [Nat.zero_add] using splitRange_add 0 592 16
    _ = [136, 160] := by rw [totalSplit_592,split_592]; rfl
private theorem split_608 : splitRange 608 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_401, tot_402, tot_403, tot_404, tot_405, tot_406, tot_407, tot_408, tot_409, tot_410, tot_411, tot_412, tot_413, tot_414, tot_415, tot_416, tot_608, tot_609, tot_610, tot_611, tot_612, tot_613, tot_614, tot_615, tot_616, tot_617, tot_618, tot_619, tot_620, tot_621, tot_622, tot_623]
private theorem totalSplit_624 : splitRange 0 624 = [136, 160] := by
  calc
    splitRange 0 624 = splitRange 0 608 ++ splitRange 608 16 := by simpa only [Nat.zero_add] using splitRange_add 0 608 16
    _ = [136, 160] := by rw [totalSplit_608,split_608]; rfl
private theorem split_624 : splitRange 624 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_385, tot_386, tot_387, tot_388, tot_389, tot_390, tot_391, tot_392, tot_393, tot_394, tot_395, tot_396, tot_397, tot_398, tot_399, tot_400, tot_624, tot_625, tot_626, tot_627, tot_628, tot_629, tot_630, tot_631, tot_632, tot_633, tot_634, tot_635, tot_636, tot_637, tot_638, tot_639]
private theorem totalSplit_640 : splitRange 0 640 = [136, 160] := by
  calc
    splitRange 0 640 = splitRange 0 624 ++ splitRange 624 16 := by simpa only [Nat.zero_add] using splitRange_add 0 624 16
    _ = [136, 160] := by rw [totalSplit_624,split_624]; rfl
private theorem split_640 : splitRange 640 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_369, tot_370, tot_371, tot_372, tot_373, tot_374, tot_375, tot_376, tot_377, tot_378, tot_379, tot_380, tot_381, tot_382, tot_383, tot_384, tot_640, tot_641, tot_642, tot_643, tot_644, tot_645, tot_646, tot_647, tot_648, tot_649, tot_650, tot_651, tot_652, tot_653, tot_654, tot_655]
private theorem totalSplit_656 : splitRange 0 656 = [136, 160] := by
  calc
    splitRange 0 656 = splitRange 0 640 ++ splitRange 640 16 := by simpa only [Nat.zero_add] using splitRange_add 0 640 16
    _ = [136, 160] := by rw [totalSplit_640,split_640]; rfl
private theorem split_656 : splitRange 656 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_353, tot_354, tot_355, tot_356, tot_357, tot_358, tot_359, tot_360, tot_361, tot_362, tot_363, tot_364, tot_365, tot_366, tot_367, tot_368, tot_656, tot_657, tot_658, tot_659, tot_660, tot_661, tot_662, tot_663, tot_664, tot_665, tot_666, tot_667, tot_668, tot_669, tot_670, tot_671]
private theorem totalSplit_672 : splitRange 0 672 = [136, 160] := by
  calc
    splitRange 0 672 = splitRange 0 656 ++ splitRange 656 16 := by simpa only [Nat.zero_add] using splitRange_add 0 656 16
    _ = [136, 160] := by rw [totalSplit_656,split_656]; rfl
private theorem split_672 : splitRange 672 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_337, tot_338, tot_339, tot_340, tot_341, tot_342, tot_343, tot_344, tot_345, tot_346, tot_347, tot_348, tot_349, tot_350, tot_351, tot_352, tot_672, tot_673, tot_674, tot_675, tot_676, tot_677, tot_678, tot_679, tot_680, tot_681, tot_682, tot_683, tot_684, tot_685, tot_686, tot_687]
private theorem totalSplit_688 : splitRange 0 688 = [136, 160] := by
  calc
    splitRange 0 688 = splitRange 0 672 ++ splitRange 672 16 := by simpa only [Nat.zero_add] using splitRange_add 0 672 16
    _ = [136, 160] := by rw [totalSplit_672,split_672]; rfl
private theorem split_688 : splitRange 688 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_321, tot_322, tot_323, tot_324, tot_325, tot_326, tot_327, tot_328, tot_329, tot_330, tot_331, tot_332, tot_333, tot_334, tot_335, tot_336, tot_688, tot_689, tot_690, tot_691, tot_692, tot_693, tot_694, tot_695, tot_696, tot_697, tot_698, tot_699, tot_700, tot_701, tot_702, tot_703]
private theorem totalSplit_704 : splitRange 0 704 = [136, 160] := by
  calc
    splitRange 0 704 = splitRange 0 688 ++ splitRange 688 16 := by simpa only [Nat.zero_add] using splitRange_add 0 688 16
    _ = [136, 160] := by rw [totalSplit_688,split_688]; rfl
private theorem split_704 : splitRange 704 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_305, tot_306, tot_307, tot_308, tot_309, tot_310, tot_311, tot_312, tot_313, tot_314, tot_315, tot_316, tot_317, tot_318, tot_319, tot_320, tot_704, tot_705, tot_706, tot_707, tot_708, tot_709, tot_710, tot_711, tot_712, tot_713, tot_714, tot_715, tot_716, tot_717, tot_718, tot_719]
private theorem totalSplit_720 : splitRange 0 720 = [136, 160] := by
  calc
    splitRange 0 720 = splitRange 0 704 ++ splitRange 704 16 := by simpa only [Nat.zero_add] using splitRange_add 0 704 16
    _ = [136, 160] := by rw [totalSplit_704,split_704]; rfl
private theorem split_720 : splitRange 720 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_289, tot_290, tot_291, tot_292, tot_293, tot_294, tot_295, tot_296, tot_297, tot_298, tot_299, tot_300, tot_301, tot_302, tot_303, tot_304, tot_720, tot_721, tot_722, tot_723, tot_724, tot_725, tot_726, tot_727, tot_728, tot_729, tot_730, tot_731, tot_732, tot_733, tot_734, tot_735]
private theorem totalSplit_736 : splitRange 0 736 = [136, 160] := by
  calc
    splitRange 0 736 = splitRange 0 720 ++ splitRange 720 16 := by simpa only [Nat.zero_add] using splitRange_add 0 720 16
    _ = [136, 160] := by rw [totalSplit_720,split_720]; rfl
private theorem split_736 : splitRange 736 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_273, tot_274, tot_275, tot_276, tot_277, tot_278, tot_279, tot_280, tot_281, tot_282, tot_283, tot_284, tot_285, tot_286, tot_287, tot_288, tot_736, tot_737, tot_738, tot_739, tot_740, tot_741, tot_742, tot_743, tot_744, tot_745, tot_746, tot_747, tot_748, tot_749, tot_750, tot_751]
private theorem totalSplit_752 : splitRange 0 752 = [136, 160] := by
  calc
    splitRange 0 752 = splitRange 0 736 ++ splitRange 736 16 := by simpa only [Nat.zero_add] using splitRange_add 0 736 16
    _ = [136, 160] := by rw [totalSplit_736,split_736]; rfl
private theorem split_752 : splitRange 752 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_257, tot_258, tot_259, tot_260, tot_261, tot_262, tot_263, tot_264, tot_265, tot_266, tot_267, tot_268, tot_269, tot_270, tot_271, tot_272, tot_752, tot_753, tot_754, tot_755, tot_756, tot_757, tot_758, tot_759, tot_760, tot_761, tot_762, tot_763, tot_764, tot_765, tot_766, tot_767]
private theorem totalSplit_768 : splitRange 0 768 = [136, 160] := by
  calc
    splitRange 0 768 = splitRange 0 752 ++ splitRange 752 16 := by simpa only [Nat.zero_add] using splitRange_add 0 752 16
    _ = [136, 160] := by rw [totalSplit_752,split_752]; rfl
private theorem split_768 : splitRange 768 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_241, tot_242, tot_243, tot_244, tot_245, tot_246, tot_247, tot_248, tot_249, tot_250, tot_251, tot_252, tot_253, tot_254, tot_255, tot_256, tot_768, tot_769, tot_770, tot_771, tot_772, tot_773, tot_774, tot_775, tot_776, tot_777, tot_778, tot_779, tot_780, tot_781, tot_782, tot_783]
private theorem totalSplit_784 : splitRange 0 784 = [136, 160] := by
  calc
    splitRange 0 784 = splitRange 0 768 ++ splitRange 768 16 := by simpa only [Nat.zero_add] using splitRange_add 0 768 16
    _ = [136, 160] := by rw [totalSplit_768,split_768]; rfl
private theorem split_784 : splitRange 784 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_225, tot_226, tot_227, tot_228, tot_229, tot_230, tot_231, tot_232, tot_233, tot_234, tot_235, tot_236, tot_237, tot_238, tot_239, tot_240, tot_784, tot_785, tot_786, tot_787, tot_788, tot_789, tot_790, tot_791, tot_792, tot_793, tot_794, tot_795, tot_796, tot_797, tot_798, tot_799]
private theorem totalSplit_800 : splitRange 0 800 = [136, 160] := by
  calc
    splitRange 0 800 = splitRange 0 784 ++ splitRange 784 16 := by simpa only [Nat.zero_add] using splitRange_add 0 784 16
    _ = [136, 160] := by rw [totalSplit_784,split_784]; rfl
private theorem split_800 : splitRange 800 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_209, tot_210, tot_211, tot_212, tot_213, tot_214, tot_215, tot_216, tot_217, tot_218, tot_219, tot_220, tot_221, tot_222, tot_223, tot_224, tot_800, tot_801, tot_802, tot_803, tot_804, tot_805, tot_806, tot_807, tot_808, tot_809, tot_810, tot_811, tot_812, tot_813, tot_814, tot_815]
private theorem totalSplit_816 : splitRange 0 816 = [136, 160] := by
  calc
    splitRange 0 816 = splitRange 0 800 ++ splitRange 800 16 := by simpa only [Nat.zero_add] using splitRange_add 0 800 16
    _ = [136, 160] := by rw [totalSplit_800,split_800]; rfl
private theorem split_816 : splitRange 816 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_193, tot_194, tot_195, tot_196, tot_197, tot_198, tot_199, tot_200, tot_201, tot_202, tot_203, tot_204, tot_205, tot_206, tot_207, tot_208, tot_816, tot_817, tot_818, tot_819, tot_820, tot_821, tot_822, tot_823, tot_824, tot_825, tot_826, tot_827, tot_828, tot_829, tot_830, tot_831]
private theorem totalSplit_832 : splitRange 0 832 = [136, 160] := by
  calc
    splitRange 0 832 = splitRange 0 816 ++ splitRange 816 16 := by simpa only [Nat.zero_add] using splitRange_add 0 816 16
    _ = [136, 160] := by rw [totalSplit_816,split_816]; rfl
private theorem split_832 : splitRange 832 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_177, tot_178, tot_179, tot_180, tot_181, tot_182, tot_183, tot_184, tot_185, tot_186, tot_187, tot_188, tot_189, tot_190, tot_191, tot_192, tot_832, tot_833, tot_834, tot_835, tot_836, tot_837, tot_838, tot_839, tot_840, tot_841, tot_842, tot_843, tot_844, tot_845, tot_846, tot_847]
private theorem totalSplit_848 : splitRange 0 848 = [136, 160] := by
  calc
    splitRange 0 848 = splitRange 0 832 ++ splitRange 832 16 := by simpa only [Nat.zero_add] using splitRange_add 0 832 16
    _ = [136, 160] := by rw [totalSplit_832,split_832]; rfl
private theorem split_848 : splitRange 848 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_161, tot_162, tot_163, tot_164, tot_165, tot_166, tot_167, tot_168, tot_169, tot_170, tot_171, tot_172, tot_173, tot_174, tot_175, tot_176, tot_848, tot_849, tot_850, tot_851, tot_852, tot_853, tot_854, tot_855, tot_856, tot_857, tot_858, tot_859, tot_860, tot_861, tot_862, tot_863]
private theorem totalSplit_864 : splitRange 0 864 = [136, 160] := by
  calc
    splitRange 0 864 = splitRange 0 848 ++ splitRange 848 16 := by simpa only [Nat.zero_add] using splitRange_add 0 848 16
    _ = [136, 160] := by rw [totalSplit_848,split_848]; rfl
private theorem split_864 : splitRange 864 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_145, tot_146, tot_147, tot_148, tot_149, tot_150, tot_151, tot_152, tot_153, tot_154, tot_155, tot_156, tot_157, tot_158, tot_159, tot_160, tot_864, tot_865, tot_866, tot_867, tot_868, tot_869, tot_870, tot_871, tot_872, tot_873, tot_874, tot_875, tot_876, tot_877, tot_878, tot_879]
private theorem totalSplit_880 : splitRange 0 880 = [136, 160] := by
  calc
    splitRange 0 880 = splitRange 0 864 ++ splitRange 864 16 := by simpa only [Nat.zero_add] using splitRange_add 0 864 16
    _ = [136, 160] := by rw [totalSplit_864,split_864]; rfl
private theorem split_880 : splitRange 880 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_129, tot_130, tot_131, tot_132, tot_133, tot_134, tot_135, tot_136, tot_137, tot_138, tot_139, tot_140, tot_141, tot_142, tot_143, tot_144, tot_880, tot_881, tot_882, tot_883, tot_884, tot_885, tot_886, tot_887, tot_888, tot_889, tot_890, tot_891, tot_892, tot_893, tot_894, tot_895]
private theorem totalSplit_896 : splitRange 0 896 = [136, 160] := by
  calc
    splitRange 0 896 = splitRange 0 880 ++ splitRange 880 16 := by simpa only [Nat.zero_add] using splitRange_add 0 880 16
    _ = [136, 160] := by rw [totalSplit_880,split_880]; rfl
private theorem split_896 : splitRange 896 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_113, tot_114, tot_115, tot_116, tot_117, tot_118, tot_119, tot_120, tot_121, tot_122, tot_123, tot_124, tot_125, tot_126, tot_127, tot_128, tot_896, tot_897, tot_898, tot_899, tot_900, tot_901, tot_902, tot_903, tot_904, tot_905, tot_906, tot_907, tot_908, tot_909, tot_910, tot_911]
private theorem totalSplit_912 : splitRange 0 912 = [136, 160] := by
  calc
    splitRange 0 912 = splitRange 0 896 ++ splitRange 896 16 := by simpa only [Nat.zero_add] using splitRange_add 0 896 16
    _ = [136, 160] := by rw [totalSplit_896,split_896]; rfl
private theorem split_912 : splitRange 912 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_97, tot_98, tot_99, tot_100, tot_101, tot_102, tot_103, tot_104, tot_105, tot_106, tot_107, tot_108, tot_109, tot_110, tot_111, tot_112, tot_912, tot_913, tot_914, tot_915, tot_916, tot_917, tot_918, tot_919, tot_920, tot_921, tot_922, tot_923, tot_924, tot_925, tot_926, tot_927]
private theorem totalSplit_928 : splitRange 0 928 = [136, 160] := by
  calc
    splitRange 0 928 = splitRange 0 912 ++ splitRange 912 16 := by simpa only [Nat.zero_add] using splitRange_add 0 912 16
    _ = [136, 160] := by rw [totalSplit_912,split_912]; rfl
private theorem split_928 : splitRange 928 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_81, tot_82, tot_83, tot_84, tot_85, tot_86, tot_87, tot_88, tot_89, tot_90, tot_91, tot_92, tot_93, tot_94, tot_95, tot_96, tot_928, tot_929, tot_930, tot_931, tot_932, tot_933, tot_934, tot_935, tot_936, tot_937, tot_938, tot_939, tot_940, tot_941, tot_942, tot_943]
private theorem totalSplit_944 : splitRange 0 944 = [136, 160] := by
  calc
    splitRange 0 944 = splitRange 0 928 ++ splitRange 928 16 := by simpa only [Nat.zero_add] using splitRange_add 0 928 16
    _ = [136, 160] := by rw [totalSplit_928,split_928]; rfl
private theorem split_944 : splitRange 944 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_65, tot_66, tot_67, tot_68, tot_69, tot_70, tot_71, tot_72, tot_73, tot_74, tot_75, tot_76, tot_77, tot_78, tot_79, tot_80, tot_944, tot_945, tot_946, tot_947, tot_948, tot_949, tot_950, tot_951, tot_952, tot_953, tot_954, tot_955, tot_956, tot_957, tot_958, tot_959]
private theorem totalSplit_960 : splitRange 0 960 = [136, 160] := by
  calc
    splitRange 0 960 = splitRange 0 944 ++ splitRange 944 16 := by simpa only [Nat.zero_add] using splitRange_add 0 944 16
    _ = [136, 160] := by rw [totalSplit_944,split_944]; rfl
private theorem split_960 : splitRange 960 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_49, tot_50, tot_51, tot_52, tot_53, tot_54, tot_55, tot_56, tot_57, tot_58, tot_59, tot_60, tot_61, tot_62, tot_63, tot_64, tot_960, tot_961, tot_962, tot_963, tot_964, tot_965, tot_966, tot_967, tot_968, tot_969, tot_970, tot_971, tot_972, tot_973, tot_974, tot_975]
private theorem totalSplit_976 : splitRange 0 976 = [136, 160] := by
  calc
    splitRange 0 976 = splitRange 0 960 ++ splitRange 960 16 := by simpa only [Nat.zero_add] using splitRange_add 0 960 16
    _ = [136, 160] := by rw [totalSplit_960,split_960]; rfl
private theorem split_976 : splitRange 976 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_33, tot_34, tot_35, tot_36, tot_37, tot_38, tot_39, tot_40, tot_41, tot_42, tot_43, tot_44, tot_45, tot_46, tot_47, tot_48, tot_976, tot_977, tot_978, tot_979, tot_980, tot_981, tot_982, tot_983, tot_984, tot_985, tot_986, tot_987, tot_988, tot_989, tot_990, tot_991]
private theorem totalSplit_992 : splitRange 0 992 = [136, 160] := by
  calc
    splitRange 0 992 = splitRange 0 976 ++ splitRange 976 16 := by simpa only [Nat.zero_add] using splitRange_add 0 976 16
    _ = [136, 160] := by rw [totalSplit_976,split_976]; rfl
private theorem split_992 : splitRange 992 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_17, tot_18, tot_19, tot_20, tot_21, tot_22, tot_23, tot_24, tot_25, tot_26, tot_27, tot_28, tot_29, tot_30, tot_31, tot_32, tot_992, tot_993, tot_994, tot_995, tot_996, tot_997, tot_998, tot_999, tot_1000, tot_1001, tot_1002, tot_1003, tot_1004, tot_1005, tot_1006, tot_1007]
private theorem totalSplit_1008 : splitRange 0 1008 = [136, 160] := by
  calc
    splitRange 0 1008 = splitRange 0 992 ++ splitRange 992 16 := by simpa only [Nat.zero_add] using splitRange_add 0 992 16
    _ = [136, 160] := by rw [totalSplit_992,split_992]; rfl
private theorem split_1008 : splitRange 1008 16 = [] := by
  norm_num [splitRange, List.range', List.filter_cons, tot_1, tot_2, tot_3, tot_4, tot_5, tot_6, tot_7, tot_8, tot_9, tot_10, tot_11, tot_12, tot_13, tot_14, tot_15, tot_16, tot_1008, tot_1009, tot_1010, tot_1011, tot_1012, tot_1013, tot_1014, tot_1015, tot_1016, tot_1017, tot_1018, tot_1019, tot_1020, tot_1021, tot_1022, tot_1023]
private theorem totalSplit_1024 : splitRange 0 1024 = [136, 160] := by
  calc
    splitRange 0 1024 = splitRange 0 1008 ++ splitRange 1008 16 := by simpa only [Nat.zero_add] using splitRange_add 0 1008 16
    _ = [136, 160] := by rw [totalSplit_1008,split_1008]; rfl
theorem double_euler_closure : splits = [136,160] := by
  simpa only [splits,splitRange,List.range_eq_range'] using totalSplit_1024
theorem split_unique (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hs : a+b=1024) (hp : Nat.totient a=64) (hq : Nat.totient b=288) :
    (a=136 ∧ b=888) ∨ (a=160 ∧ b=864) := by
  have hsub : 1024-a=b := by omega
  have hm : a ∈ splits := by
    unfold splits
    rw [List.mem_filter]
    exact ⟨List.mem_range.mpr (by omega), by simp [ha,hp,hsub,hq]⟩
  rw [double_euler_closure] at hm
  simp at hm
  omega

theorem all_identities_hold :
    Nat.totient 888 = mutationEdges.card ∧
    Nat.totient 136 = Fintype.card Codon ∧
    Nat.totient 888 = 8 * P.rank ∧
    Q.rank - P.rank = 1 ∧
    Nat.totient 1024 - Nat.totient 136 - Nat.totient 888 = 160 ∧
    splits = [136,160] :=
  ⟨mutation_totient_bridge, codon_totient_bridge, totient_rank_bridge,
   rank_gap, euler_deficit, double_euler_closure⟩

#print axioms phi136
#print axioms phi888
#print axioms phi160
#print axioms phi864
#print axioms phi1024
#print axioms rank_gap
#print axioms totient_rank_bridge
#print axioms shell_rank_bridge
#print axioms euler_deficit
#print axioms codon_count
#print axioms mutation_edges
#print axioms double_euler_closure
#print axioms split_unique
#print axioms all_identities_hold
end ROVGRID.EulerTotient
end
