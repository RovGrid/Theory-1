import Mathlib

/- Source: rovgrid_inputs/ROVGRID_Prime_Lucas_Reconstruction.lean -/
section
namespace ROVGRID.PrimeLucasReconstruction

-- All geometric lengths are rational. The projection model is an explicit
-- assumption; the prime data do not by themselves identify this model.
def T (n : ℚ) : ℚ := n * (n + 1) / 2
def faceSum (a b c : ℚ) : ℚ := a*b + a*c + b*c
def edgeSum (a b c : ℚ) : ℚ := 4*(a+b+c)
def x (u v p : ℚ) : ℚ := u - v + (T v - p)
def y (v p : ℚ) : ℚ := T v - p
def z (v p : ℚ) : ℚ := 2*(v - (T v - p))

-- Invert two half-edge projections and one specified edge.
theorem reconstruction_iff (a b c u v p : ℚ) :
    (a+c/2=u ∧ b+c/2=v ∧ b=T v-p) ↔
      (a=x u v p ∧ b=y v p ∧ c=z v p) := by
  unfold x y z
  constructor
  · rintro ⟨hu,hv,hb⟩
    exact ⟨by linarith, hb, by linarith⟩
  · rintro ⟨ha,hb,hc⟩
    exact ⟨by linarith, by linarith, hb⟩

-- The total edge length and square gap do not require the third datum.
theorem projection_invariants (a b c u v : ℚ)
    (hu : a+c/2=u) (hv : b+c/2=v) :
    a+b+c=u+v ∧ b-a=v-u ∧
      v^2-u^2=(b-a)*(a+b+c) := by
  have hs : a+b+c=u+v := by linarith
  have hd : b-a=v-u := by linarith
  refine ⟨hs,hd,?_⟩
  rw [hs,hd]
  ring

-- Universal face-area formula in terms of projected lengths and half-edge.
theorem area_projection (a b c u v : ℚ)
    (hu : a+c/2=u) (hv : b+c/2=v) :
    faceSum a b c = u*v + c*(u+v)/2 - 3*c^2/4 := by
  have ha : a=u-c/2 := by linarith
  have hb : b=v-c/2 := by linarith
  rw [ha,hb]
  unfold faceSum
  ring

-- Lucas recurrence, and the square-gap law for any additive triple.
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n+2 => lucas (n+1) + lucas n

theorem lucas_values : lucas 3=4 ∧ lucas 4=7 ∧ lucas 5=11 ∧ lucas 6=18 := by
  decide

theorem additive_square_gap (r s t : ℚ) (h : t=r+s) (k : ℚ) :
    (k*t)^2-(k*s)^2=k^2*r*(s+t) := by
  rw [h]
  ring

theorem lucas_gap : (3:ℚ)*7=21 ∧ (3:ℚ)*11=33 ∧
    (33:ℚ)^2-21^2=3^2*4*18 ∧ (3:ℚ)^2*4*18=648 := by
  norm_num

-- Bounded prime rank: 1-based rank at p, if p itself is prime.
def primeCount (p : ℕ) : ℕ :=
  ((List.range (p+1)).filter (fun n => decide (Nat.Prime n))).length

-- Exact kernel certificate with small independent intervals rather than one huge reduction.
private def countRange (s n : Nat) : Nat :=
  ((List.range' s n).filter (fun x => decide (Nat.Prime x))).length

private theorem countRange_add (s a b : Nat) :
    countRange s (a+b) = countRange s a + countRange (s+a) b := by
  unfold countRange
  rw [← List.range'_append_1, List.filter_append, List.length_append]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_0 : countRange 0 20 = 8 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_20 : countRange 0 20 = 8 := chunk_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_20 : countRange 20 20 = 4 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_40 : countRange 0 40 = 12 := by
  calc
    countRange 0 40 = countRange 0 20 + countRange 20 20 := by simpa only [Nat.zero_add] using countRange_add 0 20 20
    _ = 12 := by rw [total_20,chunk_20]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_40 : countRange 40 20 = 5 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_60 : countRange 0 60 = 17 := by
  calc
    countRange 0 60 = countRange 0 40 + countRange 40 20 := by simpa only [Nat.zero_add] using countRange_add 0 40 20
    _ = 17 := by rw [total_40,chunk_40]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_60 : countRange 60 20 = 5 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_80 : countRange 0 80 = 22 := by
  calc
    countRange 0 80 = countRange 0 60 + countRange 60 20 := by simpa only [Nat.zero_add] using countRange_add 0 60 20
    _ = 22 := by rw [total_60,chunk_60]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_80 : countRange 80 20 = 3 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_100 : countRange 0 100 = 25 := by
  calc
    countRange 0 100 = countRange 0 80 + countRange 80 20 := by simpa only [Nat.zero_add] using countRange_add 0 80 20
    _ = 25 := by rw [total_80,chunk_80]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_100 : countRange 100 20 = 5 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_120 : countRange 0 120 = 30 := by
  calc
    countRange 0 120 = countRange 0 100 + countRange 100 20 := by simpa only [Nat.zero_add] using countRange_add 0 100 20
    _ = 30 := by rw [total_100,chunk_100]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_120 : countRange 120 20 = 4 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_140 : countRange 0 140 = 34 := by
  calc
    countRange 0 140 = countRange 0 120 + countRange 120 20 := by simpa only [Nat.zero_add] using countRange_add 0 120 20
    _ = 34 := by rw [total_120,chunk_120]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_140 : countRange 140 20 = 3 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_160 : countRange 0 160 = 37 := by
  calc
    countRange 0 160 = countRange 0 140 + countRange 140 20 := by simpa only [Nat.zero_add] using countRange_add 0 140 20
    _ = 37 := by rw [total_140,chunk_140]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_160 : countRange 160 20 = 4 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_180 : countRange 0 180 = 41 := by
  calc
    countRange 0 180 = countRange 0 160 + countRange 160 20 := by simpa only [Nat.zero_add] using countRange_add 0 160 20
    _ = 41 := by rw [total_160,chunk_160]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_180 : countRange 180 20 = 5 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_200 : countRange 0 200 = 46 := by
  calc
    countRange 0 200 = countRange 0 180 + countRange 180 20 := by simpa only [Nat.zero_add] using countRange_add 0 180 20
    _ = 46 := by rw [total_180,chunk_180]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_200 : countRange 200 20 = 1 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_220 : countRange 0 220 = 47 := by
  calc
    countRange 0 220 = countRange 0 200 + countRange 200 20 := by simpa only [Nat.zero_add] using countRange_add 0 200 20
    _ = 47 := by rw [total_200,chunk_200]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_220 : countRange 220 20 = 5 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_240 : countRange 0 240 = 52 := by
  calc
    countRange 0 240 = countRange 0 220 + countRange 220 20 := by simpa only [Nat.zero_add] using countRange_add 0 220 20
    _ = 52 := by rw [total_220,chunk_220]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_240 : countRange 240 20 = 3 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_260 : countRange 0 260 = 55 := by
  calc
    countRange 0 260 = countRange 0 240 + countRange 240 20 := by simpa only [Nat.zero_add] using countRange_add 0 240 20
    _ = 55 := by rw [total_240,chunk_240]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_260 : countRange 260 20 = 4 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_280 : countRange 0 280 = 59 := by
  calc
    countRange 0 280 = countRange 0 260 + countRange 260 20 := by simpa only [Nat.zero_add] using countRange_add 0 260 20
    _ = 59 := by rw [total_260,chunk_260]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_280 : countRange 280 20 = 3 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_300 : countRange 0 300 = 62 := by
  calc
    countRange 0 300 = countRange 0 280 + countRange 280 20 := by simpa only [Nat.zero_add] using countRange_add 0 280 20
    _ = 62 := by rw [total_280,chunk_280]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_300 : countRange 300 20 = 4 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_320 : countRange 0 320 = 66 := by
  calc
    countRange 0 320 = countRange 0 300 + countRange 300 20 := by simpa only [Nat.zero_add] using countRange_add 0 300 20
    _ = 66 := by rw [total_300,chunk_300]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_320 : countRange 320 20 = 2 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_340 : countRange 0 340 = 68 := by
  calc
    countRange 0 340 = countRange 0 320 + countRange 320 20 := by simpa only [Nat.zero_add] using countRange_add 0 320 20
    _ = 68 := by rw [total_320,chunk_320]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_340 : countRange 340 20 = 4 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_360 : countRange 0 360 = 72 := by
  calc
    countRange 0 360 = countRange 0 340 + countRange 340 20 := by simpa only [Nat.zero_add] using countRange_add 0 340 20
    _ = 72 := by rw [total_340,chunk_340]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_360 : countRange 360 20 = 3 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_380 : countRange 0 380 = 75 := by
  calc
    countRange 0 380 = countRange 0 360 + countRange 360 20 := by simpa only [Nat.zero_add] using countRange_add 0 360 20
    _ = 75 := by rw [total_360,chunk_360]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_380 : countRange 380 20 = 3 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_400 : countRange 0 400 = 78 := by
  calc
    countRange 0 400 = countRange 0 380 + countRange 380 20 := by simpa only [Nat.zero_add] using countRange_add 0 380 20
    _ = 78 := by rw [total_380,chunk_380]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_400 : countRange 400 20 = 3 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_420 : countRange 0 420 = 81 := by
  calc
    countRange 0 420 = countRange 0 400 + countRange 400 20 := by simpa only [Nat.zero_add] using countRange_add 0 400 20
    _ = 81 := by rw [total_400,chunk_400]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_420 : countRange 420 20 = 4 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_440 : countRange 0 440 = 85 := by
  calc
    countRange 0 440 = countRange 0 420 + countRange 420 20 := by simpa only [Nat.zero_add] using countRange_add 0 420 20
    _ = 85 := by rw [total_420,chunk_420]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_440 : countRange 440 20 = 3 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_460 : countRange 0 460 = 88 := by
  calc
    countRange 0 460 = countRange 0 440 + countRange 440 20 := by simpa only [Nat.zero_add] using countRange_add 0 440 20
    _ = 88 := by rw [total_440,chunk_440]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_460 : countRange 460 20 = 4 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_480 : countRange 0 480 = 92 := by
  calc
    countRange 0 480 = countRange 0 460 + countRange 460 20 := by simpa only [Nat.zero_add] using countRange_add 0 460 20
    _ = 92 := by rw [total_460,chunk_460]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_480 : countRange 480 20 = 3 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_500 : countRange 0 500 = 95 := by
  calc
    countRange 0 500 = countRange 0 480 + countRange 480 20 := by simpa only [Nat.zero_add] using countRange_add 0 480 20
    _ = 95 := by rw [total_480,chunk_480]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_500 : countRange 500 20 = 2 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_520 : countRange 0 520 = 97 := by
  calc
    countRange 0 520 = countRange 0 500 + countRange 500 20 := by simpa only [Nat.zero_add] using countRange_add 0 500 20
    _ = 97 := by rw [total_500,chunk_500]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_520 : countRange 520 20 = 2 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_540 : countRange 0 540 = 99 := by
  calc
    countRange 0 540 = countRange 0 520 + countRange 520 20 := by simpa only [Nat.zero_add] using countRange_add 0 520 20
    _ = 99 := by rw [total_520,chunk_520]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_540 : countRange 540 2 = 1 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_542 : countRange 0 542 = 100 := by
  calc
    countRange 0 542 = countRange 0 540 + countRange 540 2 := by simpa only [Nat.zero_add] using countRange_add 0 540 2
    _ = 100 := by rw [total_540,chunk_540]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_542 : countRange 542 20 = 2 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_562 : countRange 0 562 = 102 := by
  calc
    countRange 0 562 = countRange 0 542 + countRange 542 20 := by simpa only [Nat.zero_add] using countRange_add 0 542 20
    _ = 102 := by rw [total_542,chunk_542]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_562 : countRange 562 20 = 4 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_582 : countRange 0 582 = 106 := by
  calc
    countRange 0 582 = countRange 0 562 + countRange 562 20 := by simpa only [Nat.zero_add] using countRange_add 0 562 20
    _ = 106 := by rw [total_562,chunk_562]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_582 : countRange 582 20 = 4 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_602 : countRange 0 602 = 110 := by
  calc
    countRange 0 602 = countRange 0 582 + countRange 582 20 := by simpa only [Nat.zero_add] using countRange_add 0 582 20
    _ = 110 := by rw [total_582,chunk_582]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_602 : countRange 602 20 = 4 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_622 : countRange 0 622 = 114 := by
  calc
    countRange 0 622 = countRange 0 602 + countRange 602 20 := by simpa only [Nat.zero_add] using countRange_add 0 602 20
    _ = 114 := by rw [total_602,chunk_602]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_622 : countRange 622 20 = 2 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_642 : countRange 0 642 = 116 := by
  calc
    countRange 0 642 = countRange 0 622 + countRange 622 20 := by simpa only [Nat.zero_add] using countRange_add 0 622 20
    _ = 116 := by rw [total_622,chunk_622]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_642 : countRange 642 20 = 5 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_662 : countRange 0 662 = 121 := by
  calc
    countRange 0 662 = countRange 0 642 + countRange 642 20 := by simpa only [Nat.zero_add] using countRange_add 0 642 20
    _ = 121 := by rw [total_642,chunk_642]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_662 : countRange 662 20 = 2 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_682 : countRange 0 682 = 123 := by
  calc
    countRange 0 682 = countRange 0 662 + countRange 662 20 := by simpa only [Nat.zero_add] using countRange_add 0 662 20
    _ = 123 := by rw [total_662,chunk_662]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_682 : countRange 682 20 = 3 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_702 : countRange 0 702 = 126 := by
  calc
    countRange 0 702 = countRange 0 682 + countRange 682 20 := by simpa only [Nat.zero_add] using countRange_add 0 682 20
    _ = 126 := by rw [total_682,chunk_682]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_702 : countRange 702 20 = 2 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_722 : countRange 0 722 = 128 := by
  calc
    countRange 0 722 = countRange 0 702 + countRange 702 20 := by simpa only [Nat.zero_add] using countRange_add 0 702 20
    _ = 128 := by rw [total_702,chunk_702]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_722 : countRange 722 20 = 3 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_742 : countRange 0 742 = 131 := by
  calc
    countRange 0 742 = countRange 0 722 + countRange 722 20 := by simpa only [Nat.zero_add] using countRange_add 0 722 20
    _ = 131 := by rw [total_722,chunk_722]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_742 : countRange 742 20 = 4 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_762 : countRange 0 762 = 135 := by
  calc
    countRange 0 762 = countRange 0 742 + countRange 742 20 := by simpa only [Nat.zero_add] using countRange_add 0 742 20
    _ = 135 := by rw [total_742,chunk_742]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_762 : countRange 762 20 = 2 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_782 : countRange 0 782 = 137 := by
  calc
    countRange 0 782 = countRange 0 762 + countRange 762 20 := by simpa only [Nat.zero_add] using countRange_add 0 762 20
    _ = 137 := by rw [total_762,chunk_762]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_782 : countRange 782 20 = 2 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_802 : countRange 0 802 = 139 := by
  calc
    countRange 0 802 = countRange 0 782 + countRange 782 20 := by simpa only [Nat.zero_add] using countRange_add 0 782 20
    _ = 139 := by rw [total_782,chunk_782]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_802 : countRange 802 20 = 3 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_822 : countRange 0 822 = 142 := by
  calc
    countRange 0 822 = countRange 0 802 + countRange 802 20 := by simpa only [Nat.zero_add] using countRange_add 0 802 20
    _ = 142 := by rw [total_802,chunk_802]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_822 : countRange 822 20 = 4 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_842 : countRange 0 842 = 146 := by
  calc
    countRange 0 842 = countRange 0 822 + countRange 822 20 := by simpa only [Nat.zero_add] using countRange_add 0 822 20
    _ = 146 := by rw [total_822,chunk_822]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_842 : countRange 842 20 = 3 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_862 : countRange 0 862 = 149 := by
  calc
    countRange 0 862 = countRange 0 842 + countRange 842 20 := by simpa only [Nat.zero_add] using countRange_add 0 842 20
    _ = 149 := by rw [total_842,chunk_842]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_862 : countRange 862 20 = 3 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_882 : countRange 0 882 = 152 := by
  calc
    countRange 0 882 = countRange 0 862 + countRange 862 20 := by simpa only [Nat.zero_add] using countRange_add 0 862 20
    _ = 152 := by rw [total_862,chunk_862]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_882 : countRange 882 20 = 2 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_902 : countRange 0 902 = 154 := by
  calc
    countRange 0 902 = countRange 0 882 + countRange 882 20 := by simpa only [Nat.zero_add] using countRange_add 0 882 20
    _ = 154 := by rw [total_882,chunk_882]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_902 : countRange 902 20 = 3 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_922 : countRange 0 922 = 157 := by
  calc
    countRange 0 922 = countRange 0 902 + countRange 902 20 := by simpa only [Nat.zero_add] using countRange_add 0 902 20
    _ = 157 := by rw [total_902,chunk_902]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_922 : countRange 922 20 = 3 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_942 : countRange 0 942 = 160 := by
  calc
    countRange 0 942 = countRange 0 922 + countRange 922 20 := by simpa only [Nat.zero_add] using countRange_add 0 922 20
    _ = 160 := by rw [total_922,chunk_922]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_942 : countRange 942 20 = 2 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_962 : countRange 0 962 = 162 := by
  calc
    countRange 0 962 = countRange 0 942 + countRange 942 20 := by simpa only [Nat.zero_add] using countRange_add 0 942 20
    _ = 162 := by rw [total_942,chunk_942]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_962 : countRange 962 20 = 3 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_982 : countRange 0 982 = 165 := by
  calc
    countRange 0 982 = countRange 0 962 + countRange 962 20 := by simpa only [Nat.zero_add] using countRange_add 0 962 20
    _ = 165 := by rw [total_962,chunk_962]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_982 : countRange 982 20 = 3 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_1002 : countRange 0 1002 = 168 := by
  calc
    countRange 0 1002 = countRange 0 982 + countRange 982 20 := by simpa only [Nat.zero_add] using countRange_add 0 982 20
    _ = 168 := by rw [total_982,chunk_982]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_1002 : countRange 1002 20 = 4 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_1022 : countRange 0 1022 = 172 := by
  calc
    countRange 0 1022 = countRange 0 1002 + countRange 1002 20 := by simpa only [Nat.zero_add] using countRange_add 0 1002 20
    _ = 172 := by rw [total_1002,chunk_1002]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_1022 : countRange 1022 20 = 3 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_1042 : countRange 0 1042 = 175 := by
  calc
    countRange 0 1042 = countRange 0 1022 + countRange 1022 20 := by simpa only [Nat.zero_add] using countRange_add 0 1022 20
    _ = 175 := by rw [total_1022,chunk_1022]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_1042 : countRange 1042 20 = 3 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_1062 : countRange 0 1062 = 178 := by
  calc
    countRange 0 1062 = countRange 0 1042 + countRange 1042 20 := by simpa only [Nat.zero_add] using countRange_add 0 1042 20
    _ = 178 := by rw [total_1042,chunk_1042]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_1062 : countRange 1062 20 = 2 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_1082 : countRange 0 1082 = 180 := by
  calc
    countRange 0 1082 = countRange 0 1062 + countRange 1062 20 := by simpa only [Nat.zero_add] using countRange_add 0 1062 20
    _ = 180 := by rw [total_1062,chunk_1062]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_1082 : countRange 1082 20 = 4 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_1102 : countRange 0 1102 = 184 := by
  calc
    countRange 0 1102 = countRange 0 1082 + countRange 1082 20 := by simpa only [Nat.zero_add] using countRange_add 0 1082 20
    _ = 184 := by rw [total_1082,chunk_1082]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_1102 : countRange 1102 20 = 3 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_1122 : countRange 0 1122 = 187 := by
  calc
    countRange 0 1122 = countRange 0 1102 + countRange 1102 20 := by simpa only [Nat.zero_add] using countRange_add 0 1102 20
    _ = 187 := by rw [total_1102,chunk_1102]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_1122 : countRange 1122 20 = 2 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_1142 : countRange 0 1142 = 189 := by
  calc
    countRange 0 1142 = countRange 0 1122 + countRange 1122 20 := by simpa only [Nat.zero_add] using countRange_add 0 1122 20
    _ = 189 := by rw [total_1122,chunk_1122]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_1142 : countRange 1142 20 = 2 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_1162 : countRange 0 1162 = 191 := by
  calc
    countRange 0 1162 = countRange 0 1142 + countRange 1142 20 := by simpa only [Nat.zero_add] using countRange_add 0 1142 20
    _ = 191 := by rw [total_1142,chunk_1142]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_1162 : countRange 1162 20 = 3 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_1182 : countRange 0 1182 = 194 := by
  calc
    countRange 0 1182 = countRange 0 1162 + countRange 1162 20 := by simpa only [Nat.zero_add] using countRange_add 0 1162 20
    _ = 194 := by rw [total_1162,chunk_1162]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_1182 : countRange 1182 20 = 3 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_1202 : countRange 0 1202 = 197 := by
  calc
    countRange 0 1202 = countRange 0 1182 + countRange 1182 20 := by simpa only [Nat.zero_add] using countRange_add 0 1182 20
    _ = 197 := by rw [total_1182,chunk_1182]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_1202 : countRange 1202 20 = 2 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_1222 : countRange 0 1222 = 199 := by
  calc
    countRange 0 1222 = countRange 0 1202 + countRange 1202 20 := by simpa only [Nat.zero_add] using countRange_add 0 1202 20
    _ = 199 := by rw [total_1202,chunk_1202]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_1222 : countRange 1222 20 = 4 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_1242 : countRange 0 1242 = 203 := by
  calc
    countRange 0 1242 = countRange 0 1222 + countRange 1222 20 := by simpa only [Nat.zero_add] using countRange_add 0 1222 20
    _ = 203 := by rw [total_1222,chunk_1222]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_1242 : countRange 1242 20 = 2 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_1262 : countRange 0 1262 = 205 := by
  calc
    countRange 0 1262 = countRange 0 1242 + countRange 1242 20 := by simpa only [Nat.zero_add] using countRange_add 0 1242 20
    _ = 205 := by rw [total_1242,chunk_1242]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_1262 : countRange 1262 20 = 2 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_1282 : countRange 0 1282 = 207 := by
  calc
    countRange 0 1282 = countRange 0 1262 + countRange 1262 20 := by simpa only [Nat.zero_add] using countRange_add 0 1262 20
    _ = 207 := by rw [total_1262,chunk_1262]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk_1282 : countRange 1282 20 = 5 := by norm_num [countRange, List.range', List.filter_cons]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem total_1302 : countRange 0 1302 = 212 := by
  calc
    countRange 0 1302 = countRange 0 1282 + countRange 1282 20 := by simpa only [Nat.zero_add] using countRange_add 0 1282 20
    _ = 212 := by rw [total_1282,chunk_1282]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_data : Nat.Prime 541 ∧ primeCount 541=100 ∧
    Nat.Prime 1301 ∧ primeCount 1301=212 := by
  refine ⟨by norm_num, ?_, by norm_num, ?_⟩
  · simpa only [primeCount,countRange,List.range_eq_range'] using total_542
  · simpa only [primeCount,countRange,List.range_eq_range'] using total_1302

theorem residual_data : (541:ℚ)-100=21^2 ∧
    (1301:ℚ)-212=33^2 ∧ T 33-541=20 := by
  norm_num [T]

-- Main inverse theorem. Neither the three target edges nor 888 is assumed.
theorem target_unique (a b c : ℚ)
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (h1 : (a+c/2)^2=541-100)
    (h2 : (b+c/2)^2=1301-212)
    (h3 : b=T 33-541) :
    a=8 ∧ b=20 ∧ c=26 ∧ faceSum a b c=888 ∧
    edgeSum a b c=216 := by
  have hu0 : 0<a+c/2 := by linarith
  have hv0 : 0<b+c/2 := by linarith
  have hu : a+c/2=21 := by
    have hh : (a+c/2-21)*(a+c/2+21)=0 := by nlinarith only [h1]
    rcases mul_eq_zero.mp hh with h | h
    · linarith
    · linarith
  have hv : b+c/2=33 := by
    have hh : (b+c/2-33)*(b+c/2+33)=0 := by nlinarith only [h2]
    rcases mul_eq_zero.mp hh with h | h
    · linarith
    · linarith
  have h := (reconstruction_iff a b c 21 33 541).mp ⟨hu,hv,h3⟩
  norm_num [x,y,z,T] at h
  rcases h with ⟨ha8,hb20,hc26⟩
  rw [ha8,hb20,hc26]
  norm_num [faceSum,edgeSum]

theorem target_exists :
    (8+(26:ℚ)/2)^2=541-100 ∧
    (20+(26:ℚ)/2)^2=1301-212 ∧ (20:ℚ)=T 33-541 := by
  norm_num [T]

-- Two projections alone leave an entire one-parameter family.
theorem projection_family (t : ℚ) :
    (21-t)+(2*t)/2=21 ∧ (33-t)+(2*t)/2=33 ∧
    faceSum (21-t) (33-t) (2*t)=693+54*t-3*t^2 := by
  unfold faceSum
  constructor
  · ring
  · constructor <;> ring

-- Even knowing 888 as well as the projections gives two solutions.
-- This demonstrates why the triangular third datum is useful.
theorem ambiguity_with_area (t : ℚ)
    (h : faceSum (21-t) (33-t) (2*t)=888) : t=5 ∨ t=13 := by
  unfold faceSum at h
  have hz : (t-5)*(t-13)=0 := by nlinarith only [h]
  rcases mul_eq_zero.mp hz with h5 | h13
  · left; linarith
  · right; linarith

theorem alternative_cuboid : faceSum 16 28 10=888 ∧
    edgeSum 16 28 10=216 ∧ (16+(10:ℚ)/2)^2=441 ∧
    (28+(10:ℚ)/2)^2=1089 := by
  norm_num [faceSum,edgeSum]

#print axioms reconstruction_iff
#print axioms projection_invariants
#print axioms prime_data
#print axioms target_unique
#print axioms ambiguity_with_area

end ROVGRID.PrimeLucasReconstruction
end
