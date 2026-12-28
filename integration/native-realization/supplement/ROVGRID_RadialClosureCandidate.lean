import Mathlib

/- Candidate for a subsequent Lean replay. Not compiled in this DDAR run.
These are the algebraic identities behind a fixed-radius regular-cycle
construction. No claim that d=3 follows from a planar orbit. -/
namespace ROVGRID.RadialClosure

def chordSq (r c s : ℝ) : ℝ :=
  (r*c-r)^2 + (r*s)^2

def consecutiveDet (r c s : ℝ) : ℝ :=
  (r*c-r)*(2*r*c*s) - (r*s)*(r*(c^2-s^2)-r)

theorem chord_sq_identity (r c s : ℝ) (h : c^2+s^2=1) :
    chordSq r c s = 2*r^2*(1-c) := by
  calc
    chordSq r c s = r^2*((c^2+s^2)-2*c+1) := by unfold chordSq; ring
    _ = 2*r^2*(1-c) := by rw [h]; ring

theorem consecutive_det_identity (r c s : ℝ) (h : c^2+s^2=1) :
    consecutiveDet r c s = 2*r^2*s*(1-c) := by
  calc
    consecutiveDet r c s = r^2*s*((c^2+s^2)+1-2*c) := by
      unfold consecutiveDet
      ring
    _ = 2*r^2*s*(1-c) := by rw [h]; ring

theorem nondegenerate_three_consecutive (r c s : ℝ)
    (h : c^2+s^2=1) (hr : 0<r) (hs : 0<s) (hc : c<1) :
    0 < consecutiveDet r c s := by
  rw [consecutive_det_identity r c s h]
  have h1 : 0 < 1-c := sub_pos.mpr hc
  positivity

theorem equal_chord_radius_iff (r c s : ℝ) (h : c^2+s^2=1) (hr : 0<r) :
    chordSq r c s = r^2 ↔ c = 1/2 := by
  rw [chord_sq_identity r c s h]
  constructor
  · intro he
    have hf : r^2*(1-2*c)=0 := by linear_combination he
    rcases mul_eq_zero.mp hf with hz | hz
    · exact False.elim ((pow_ne_zero 2 (ne_of_gt hr)) hz)
    · linarith
  · intro hc
    rw [hc]
    ring

theorem square_countermodel :
    consecutiveDet 1 0 1 = 2 ∧ chordSq 1 0 1 = 2 := by
  norm_num [consecutiveDet, chordSq]

end ROVGRID.RadialClosure
