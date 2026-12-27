import Mathlib

/- Source: rovgrid_inputs/ROVGRID_Greek_Hebrew_Cycle.lean -/
section
namespace ROVGRID.GreekHebrewCycle

-- Coefficient weight model: W(u,v,w;B)=u+vB+wB².
-- Coefficient triples and their rotations are fixed inputs.
def W (u v w B : ℤ) : ℤ := u + v * B + w * B^2
def H0 (B : ℤ) := W 8 18 7 B
def H1 (B : ℤ) := W 7 8 18 B
def H2 (B : ℤ) := W 18 7 8 B
def G0 (B : ℤ) := W 18 17 7 B
def G1 (B : ℤ) := W 7 18 17 B
def G2 (B : ℤ) := W 17 7 18 B
def L0 (B : ℤ) := W 12 2 2 B
def L1 (B : ℤ) := W 2 12 2 B
def L2 (B : ℤ) := W 2 2 12 B
def E0 (B : ℤ) := W 12 12 1 B
def E1 (B : ℤ) := W 1 12 12 B
def E2 (B : ℤ) := W 12 1 12 B

theorem full_first (B : ℤ) : G0 B - H0 B = 10 - B := by
  unfold G0 H0 W
  ring

theorem full_second (B : ℤ) : G1 B - H1 B = B * (10 - B) := by
  unfold G1 H1 W
  ring

theorem full_third (B : ℤ) : G2 B - H2 B = 10 * B^2 - 1 := by
  unfold G2 H2 W
  ring

theorem outer_first (B : ℤ) : E0 B - L0 B = B * (10 - B) := by
  unfold E0 L0 W
  ring

theorem outer_second (B : ℤ) : E1 B - L1 B = 10 * B^2 - 1 := by
  unfold E1 L1 W
  ring

theorem outer_third (B : ℤ) : E2 B - L2 B = 10 - B := by
  unfold E2 L2 W
  ring

theorem full_root (B : ℤ) : G0 B = H0 B ↔ B = 10 := by
  have h := full_first B
  omega

theorem outer_root (B : ℤ) (hb : 2 ≤ B) : E0 B = L0 B ↔ B = 10 := by
  constructor
  · intro h
    have hz : B * (10 - B) = 0 := by
      rw [← outer_first, h, sub_self]
    rcases mul_eq_zero.mp hz with h1 | h2 <;> omega
  · intro h
    subst B
    norm_num [E0, L0, W]

theorem light_cycle_sum (B : ℤ) : L0 B + L1 B + L2 B = 16 * (B^2 + B + 1) := by
  unfold L0 L1 L2 W
  ring

theorem cross_cycle_sum (B : ℤ) : (G0 B + G1 B + G2 B) - (H0 B + H1 B + H2 B) = 9 * (B^2 + B + 1) := by
  unfold G0 G1 G2 H0 H1 H2 W
  ring

theorem primitive_bridge (B : ℤ) : 4 * (L0 B - B) - G0 B = (B - 10) * (B - 3) := by
  unfold L0 G0 W
  ring

theorem primitive_roots (B : ℤ) : 4 * (L0 B - B) = G0 B ↔ B = 10 ∨ B = 3 := by
  constructor
  · intro h
    have hz : (B - 10) * (B - 3) = 0 := by
      rw [← primitive_bridge, h, sub_self]
    rcases mul_eq_zero.mp hz with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rintro (h | h) <;> subst B <;> norm_num [L0, G0, W]

theorem primitive_box : (4:ℤ)*10 + 4*13 + 10*13 = 222 ∧ (4:ℤ)*10*13 = 520 := by norm_num

theorem expanded_box : (8:ℤ)*20 + 8*26 + 20*26 = 888 ∧ (8:ℤ)*20*26 = 4160 := by norm_num

#print axioms full_root
#print axioms outer_root
#print axioms primitive_roots

end ROVGRID.GreekHebrewCycle
end
