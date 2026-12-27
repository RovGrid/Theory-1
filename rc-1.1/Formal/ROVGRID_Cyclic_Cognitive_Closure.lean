import Mathlib

/- ROVGRID_Cyclic_Cognitive_Closure | Theory-1 | a909efea706deddaafcb3acab06d5481cdd7e008 | ROVGRID_Cyclic_Cognitive_Closure.lean | historical check 50613871902 -/
section
namespace RovGridCyclic

def norm3 (a b c : ℝ) : ℝ := a^2+b^2+c^2-a*b-b*c-c*a

theorem norm3_pairs (a b c : ℝ) :
    2 * norm3 a b c = (a-b)^2+(b-c)^2+(c-a)^2 := by
  unfold norm3
  ring

theorem norm3_shift (a b c t : ℝ) :
    norm3 (a+t) (b+t) (c+t) = norm3 a b c := by
  unfold norm3
  ring

theorem norm3_zero_iff (a b c : ℝ) : norm3 a b c = 0 ↔ a=b ∧ b=c := by
  constructor
  · intro h
    have hp := norm3_pairs a b c
    rw [h] at hp
    have h1 : (a-b)^2 = 0 := by nlinarith [sq_nonneg (b-c), sq_nonneg (c-a)]
    have h2 : (b-c)^2 = 0 := by nlinarith [sq_nonneg (a-b), sq_nonneg (c-a)]
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h1,h2⟩
    rw [h1,h2]
    unfold norm3
    ring

theorem fold4_energy (a b c d : ℝ) :
    (a+b+c+d)^2+(a+b-c-d)^2+(a-b+c-d)^2+(a-b-c+d)^2 =
    4*(a^2+b^2+c^2+d^2) := by ring

theorem center4 (a b c d m : ℝ) :
    4*((a-m)^2+(b-m)^2+(c-m)^2+(d-m)^2) =
    (a+b-c-d)^2+(a-b+c-d)^2+(a-b-c+d)^2+16*(m-(a+b+c+d)/4)^2 := by ring

def hexCount (A : ℝ) : ℝ := 1+3*A*(A+1)
def K (A : ℝ) : ℝ := A*(A-1)

theorem cyclotomic_hex (A : ℝ) :
    (3*A+1)^2+(3*A+1)+1 = 3*hexCount A := by
  unfold hexCount
  ring

theorem radius_factor (A : ℝ) :
    K A ^ 2 - 3*A*(A+1) = A*(A-3)*(A^2+A+1) := by
  unfold K
  ring

theorem radius_unique (A : ℝ) (hA : 0 < A) :
    hexCount A = 1+K A ^ 2 ↔ A=3 := by
  constructor
  · intro h
    have hh : K A ^ 2 - 3*A*(A+1) = 0 := by
      unfold hexCount at h
      linarith
    rw [radius_factor] at hh
    have hp : A^2+A+1 ≠ 0 := by
      nlinarith [sq_nonneg (A+1/2)]
    rcases mul_eq_zero.mp hh with hz | hz
    · rcases mul_eq_zero.mp hz with hz | hz
      · exact False.elim (ne_of_gt hA hz)
      · linarith
    · exact False.elim (hp hz)
  · intro h
    subst A
    norm_num [hexCount,K]

-- Rationally scaled projections: y denotes the original vertical coordinate times sqrt(3).
theorem projection_sum (x y : ℝ) : x+(-x+y)/2+(-x-y)/2 = 0 := by ring

theorem projection_energy (x y : ℝ) :
    x^2+((-x+y)/2)^2+((-x-y)/2)^2 = (3*x^2+y^2)/2 := by ring

theorem projection_fold (x y : ℝ) :
    2*norm3 x ((-x+y)/2) ((-x-y)/2) = 3*(3*x^2+y^2)/2 := by
  unfold norm3
  ring

theorem selected_values :
    hexCount 3 = 37 ∧ K 3 = 6 ∧ 24*hexCount 3 = 888 := by
  norm_num [hexCount,K]

theorem shell_partition : (7^4-5^4 : ℚ)/2 + (5^4-3^4 : ℚ)/4 = 1024 := by norm_num

theorem cuboid_norms : norm3 4 10 13 = 63 ∧ norm3 8 20 26 = 252 := by
  norm_num [norm3]

#print axioms norm3_pairs
#print axioms norm3_shift
#print axioms norm3_zero_iff
#print axioms fold4_energy
#print axioms center4
#print axioms cyclotomic_hex
#print axioms radius_factor
#print axioms radius_unique
#print axioms projection_sum
#print axioms projection_energy
#print axioms projection_fold
#print axioms selected_values
#print axioms shell_partition
#print axioms cuboid_norms

end RovGridCyclic
end
