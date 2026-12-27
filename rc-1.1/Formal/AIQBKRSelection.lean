import Mathlib

/- Source: rovgrid_inputs/ROVGRID_AIQ_BKR_Selection.lean -/
section
namespace ROVGRID.AIQBKR

-- Integer polynomial weights, not conversion of a fixed integer to another radix.
def W (u v w B : ℤ) : ℤ := u + v * B + w * B^2
def F0 (B : ℤ) := W 31 27 24 B
def F1 (B : ℤ) := W 24 31 27 B
def F2 (B : ℤ) := W 27 24 31 B
def G0 (B : ℤ) := W 8 18 7 B
def G1 (B : ℤ) := W 7 8 18 B
def G2 (B : ℤ) := W 18 7 8 B
def Q0 (B : ℤ) := W 11 0 1 B
def Q1 (B : ℤ) := W 1 11 0 B
def R0 (B : ℤ) := W 3 1 9 B
def Y0 (B : ℤ) := W 5 2 0 B
def D (B : ℤ) := (B - 1) * (B - 10)

theorem cycle_sum (u v w B : ℤ) :
    W u v w B + W w u v B + W v w u B =
      (u + v + w) * (1 + B + B^2) := by
  unfold W
  ring

theorem F_factor (B : ℤ) : F2 B - 2 * F1 B + F0 B = D B := by
  unfold F2 F1 F0 W D
  ring

theorem G_factor (B : ℤ) : G2 B - G0 B = D B := by
  unfold G2 G0 W D
  ring

theorem Qcycle_factor (B : ℤ) : Q0 B - Q1 B = D B := by
  unfold Q0 Q1 W D
  ring

theorem Qcycle_repunit (B : ℤ) :
    Q0 B - (B^2 + B + 1) = 10 - B := by
  unfold Q0 W
  ring

theorem gap_ratio_factor (B : ℤ) :
    (G1 B - G0 B) - 3 * (F1 B - F0 B) = 2 * D B := by
  unfold G1 G0 F1 F0 W D
  ring

theorem centered_cross_factor (B : ℤ) :
    3 * (F0 B - G0 B) - 49 * (B^2 + B + 1) = 2 * D B := by
  unfold F0 G0 W D
  ring

theorem Ycycle_factor (B : ℤ) :
    R0 B - G0 B - Y0 B = (B - 10) * (2 * B + 1) := by
  unfold R0 G0 Y0 W
  ring

theorem mirror_factor (B : ℤ) :
    R0 B - W 9 1 3 B = 6 * (B - 1) * (B + 1) := by
  unfold R0 W
  ring

theorem root_D (B : ℤ) (hB : 2 ≤ B) : D B = 0 ↔ B = 10 := by
  unfold D
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2 <;> omega
  · intro h
    subst B
    norm_num

theorem root_Ycycle (B : ℤ) (hB : 2 ≤ B) :
    R0 B - G0 B - Y0 B = 0 ↔ B = 10 := by
  rw [Ycycle_factor]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2 <;> omega
  · intro h
    subst B
    norm_num

theorem root_F (B : ℤ) (hB : 2 ≤ B) :
    F2 B - 2 * F1 B + F0 B = 0 ↔ B = 10 := by
  rw [F_factor, root_D B hB]

theorem root_G (B : ℤ) (hB : 2 ≤ B) :
    G2 B - G0 B = 0 ↔ B = 10 := by
  rw [G_factor, root_D B hB]

theorem root_Qcycle (B : ℤ) (hB : 2 ≤ B) :
    Q0 B - Q1 B = 0 ↔ B = 10 := by
  rw [Qcycle_factor, root_D B hB]

theorem root_repunit (B : ℤ) :
    Q0 B - (B^2 + B + 1) = 0 ↔ B = 10 := by
  rw [Qcycle_repunit]
  omega

theorem root_gap_ratio (B : ℤ) (hB : 2 ≤ B) :
    (G1 B - G0 B) - 3 * (F1 B - F0 B) = 0 ↔ B = 10 := by
  rw [gap_ratio_factor]
  have h : 2 * D B = 0 ↔ D B = 0 := by omega
  rw [h, root_D B hB]

theorem root_centered_cross (B : ℤ) (hB : 2 ≤ B) :
    3 * (F0 B - G0 B) - 49 * (B^2 + B + 1) = 0 ↔ B = 10 := by
  rw [centered_cross_factor]
  have h : 2 * D B = 0 ↔ D B = 0 := by omega
  rw [h, root_D B hB]

#print axioms root_F
#print axioms root_G
#print axioms root_Qcycle
#print axioms root_repunit
#print axioms root_gap_ratio
#print axioms root_centered_cross
#print axioms root_Ycycle

end ROVGRID.AIQBKR
end
