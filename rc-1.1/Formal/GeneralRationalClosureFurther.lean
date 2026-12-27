import Mathlib

/- GeneralRationalClosureFurther | Theory-1 | 5216e593c2e8ffcfc50a9fb1745d034479f50908 | research/GeneralRationalClosureFurther.lean | historical check 49751235531 -/
section
namespace ROVGRID.GeneralRationalClosureFurther
set_option warningAsError true

-- Candidate lemmas; not certified until CI explicitly checks this file.
theorem ratio_increases (B C s D E : ℝ)
    (hs : 0 < s) (hd : 0 < D) (he : D < E) :
    C/B-s/D < C/B-s/E := by
  have h : s/E < s/D := (div_lt_div_iff₀ (lt_trans hd he) hd).2 (by nlinarith)
  linarith

theorem ratio_floor_bounds (A B s D : ℝ)
    (hb : 1 < B) (hs : 0 < s) (hd : 0 < D)
    (h : s*B < D) :
    A < A+1/B-s/D ∧ A+1/B-s/D < A+1 := by
  have hb0 : 0 < B := by linarith
  have h1 : s/D < 1/B := (div_lt_div_iff₀ hd hb0).2 (by linarith)
  have h2 : 1/B < 1 := (div_lt_iff₀ hb0).2 (by linarith)
  have h3 : 0 < s/D := div_pos hs hd
  constructor <;> linarith

theorem common_divisor_period (N D u v K g : ℤ)
    (hg : g ∣ K) :
    (g ∣ N ∧ g ∣ D) ↔ (g ∣ N+K*u ∧ g ∣ D+K*v) := by
  have hu : g ∣ K*u := dvd_mul_of_dvd_left hg u
  have hv : g ∣ K*v := dvd_mul_of_dvd_left hg v
  constructor
  · rintro ⟨hn, hd⟩
    exact ⟨dvd_add hn hu, dvd_add hd hv⟩
  · rintro ⟨hn, hd⟩
    constructor
    · have hh := dvd_sub hn hu
      simpa using hh
    · have hh := dvd_sub hd hv
      simpa using hh

#print axioms ratio_increases
#print axioms ratio_floor_bounds
#print axioms common_divisor_period
end ROVGRID.GeneralRationalClosureFurther
end
