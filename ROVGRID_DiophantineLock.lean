import Mathlib

/-!
Conditional Diophantine bridge between rational and geometric resolution.
The geometric law J_geo = 1 + A*B*m is a proposed assumption, not a
consequence of 0 ≠ 1. The cutoff n ≤ 9 is supplied by the original
RationalIntegralClosure result; this file does not re-prove its pi bound.
-/
namespace ROVGRID.DiophantineLock

def B (A : ℤ) := 2*A+1
def F (A : ℤ) := A*(B A)^2+1

theorem general_bridge (A m n h : ℤ) :
    B A + h*n = 1 + A*B A*m ↔
      A*B A*m - h*n = 2*A := by
  unfold B
  constructor <;> intro he <;> linarith

theorem specialized_bridge (m n : ℤ) :
    7 + 74*n = 1 + 21*m ↔ 21*m - 74*n = 6 := by
  omega

theorem all_solutions (m n : ℤ) :
    21*m - 74*n = 6 ↔
      ∃ k : ℤ, m = 32 + 74*k ∧ n = 9 + 21*k := by
  constructor
  · intro h
    refine ⟨(n-9)/21, ?_, ?_⟩ <;> omega
  · rintro ⟨k, hm, hn⟩
    omega

theorem unique_cutoff (m n : ℤ)
    (h : 21*m - 74*n = 6) (hn : 0 ≤ n) (hc : n ≤ 9) :
    m = 32 ∧ n = 9 := by
  omega

theorem locked_values :
    (2*32 : ℤ) = 64 ∧ (32 : ℤ)^2 = 1024 ∧
    (148 : ℤ)*(1+11*9) = 14800 ∧
    (7 : ℤ)*(7+74*9) = 4711 := by
  norm_num

theorem fixed_offset :
    (22 : ℚ)/7 - 14800/4711 = 6/4711 := by
  norm_num

#print axioms general_bridge
#print axioms specialized_bridge
#print axioms all_solutions
#print axioms unique_cutoff
#print axioms locked_values
#print axioms fixed_offset
end ROVGRID.DiophantineLock
