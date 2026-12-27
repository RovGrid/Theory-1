import Mathlib

/- ROVGRID_NecessityScale | Theory-1 | 66bcedda547f76a5524471081989a4a86c36a9bc | ROVGRID_NecessityScale.lean | historical check 49306807849 -/
section
/-!
# Necessity audit: normalized shell thickness and rational obstruction
The thickness h is an explicit parameter. The cubic shell convention is
the centered finite difference divided by 2h. This is an extension
of the fixed-unit cubic shell, not a derivation of the convention from
binary distinction. The dimension-four obstruction refers to the
original unit-thickness shell family.
-/

namespace ROVGRID.NecessityScale
set_option maxHeartbeats 1000000

def shell (h x : ℚ) : ℚ := 4*x^3 + 4*h^2*x
def halfShell (h k : ℚ) : ℚ := shell h (2*k)/2
def volume (k : ℚ) : ℚ := 128*k^3

theorem centered_difference (h x : ℚ) (hh : h ≠ 0) :
    ((x+h)^4-(x-h)^4)/(2*h) = shell h x := by
  apply (div_eq_iff (mul_ne_zero (by norm_num : (2:ℚ) ≠ 0) hh)).2
  unfold shell
  ring

theorem residual (h k : ℚ) :
    shell h (3*k) + halfShell h k - volume k =
      4*k*(2*h-k)*(2*h+k) := by
  unfold halfShell shell volume
  ring

theorem positive_ratio_unique (h k : ℚ) (hh : 0 < h) (hk : 0 < k) :
    shell h (3*k)+halfShell h k = volume k ↔ k=2*h := by
  constructor
  · intro he
    have hz : 4*k*(2*h-k)*(2*h+k)=0 := by
      linarith only [he,residual h k]
    have hz1 : 4*k*(2*h-k)=0 :=
      (mul_eq_zero.mp hz).resolve_right (by linarith)
    have hz2 : 2*h-k=0 :=
      (mul_eq_zero.mp hz1).resolve_left (ne_of_gt (by positivity))
    linarith
  · rintro rfl
    unfold halfShell shell volume
    ring

theorem scaled_counts (h k : ℚ) (hh : 0 < h) (hk : 0 < k)
    (hc : shell h (3*k)+halfShell h k = volume k) :
    volume k = 1024*h^3 ∧ halfShell h k = 136*h^3 ∧
    shell h (3*k) = 888*h^3 := by
  rw [(positive_ratio_unique h k hh hk).mp hc]
  unfold halfShell shell volume
  constructor
  · ring
  · constructor
    · ring
    · ring

theorem unit_scale_unique (k : ℚ) (hk : 0 < k) :
    shell 1 (3*k)+halfShell 1 k = volume k ↔ k=2 := by
  simpa using positive_ratio_unique 1 k (by norm_num) hk

theorem absolute_scale_countermodel :
    ∃ h k : ℚ, 0<h ∧ 0<k ∧
      shell h (3*k)+halfShell h k = volume k ∧ volume k ≠ 1024 := by
  refine ⟨2,4,by norm_num,by norm_num,?_,?_⟩
  · norm_num [shell,halfShell,volume]
  · norm_num [volume]

-- The original A=4 residual has a positive real zero below one, but
-- after clearing denominators a reduced rational zero is impossible.
theorem dimension_four_residual (k : ℚ) :
    3*((4*k+1)^5-(4*k-1)^5)+((3*k+1)^5-(3*k-1)^5)-
      27*(5*k)^4 = -(8385*k^4-1140*k^2-8) := by
  ring

theorem mod9_obstruction :
    ∀ p q : ZMod 9, (8385 : ZMod 9)*p^4 =
      1140*p^2*q^2+8*q^4 → p.val % 3 = 0 ∧ q.val % 3 = 0 := by
  decide

theorem no_reduced_fraction_four (p q : ℕ) (hc : Nat.Coprime p q) :
    8385*p^4 ≠ 1140*p^2*q^2+8*q^4 := by
  intro he
  have he' : (8385 : ZMod 9)*(p:ZMod 9)^4 =
      1140*(p:ZMod 9)^2*(q:ZMod 9)^2+8*(q:ZMod 9)^4 := by
    have hcast := congrArg (fun x : ℕ => (x : ZMod 9)) he
    push_cast at hcast
    exact hcast
  have hm := mod9_obstruction (p:ZMod 9) (q:ZMod 9) he'
  simp only [ZMod.val_natCast] at hm
  obtain ⟨hp0,hq0⟩ := hm
  have hp : 3 ∣ p := by omega
  have hq : 3 ∣ q := by omega
  have hd := Nat.dvd_gcd hp hq
  rw [show Nat.gcd p q = 1 from hc] at hd
  norm_num at hd

#print axioms centered_difference
#print axioms residual
#print axioms positive_ratio_unique
#print axioms scaled_counts
#print axioms unit_scale_unique
#print axioms absolute_scale_countermodel
#print axioms dimension_four_residual
#print axioms mod9_obstruction
#print axioms no_reduced_fraction_four
end ROVGRID.NecessityScale
end
