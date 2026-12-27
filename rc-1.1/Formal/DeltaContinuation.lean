import Mathlib
import Codex_Handoff

/- Source: rg_extract/ROVGRID_1_1_Codex_Handoff/candidates/DeltaContinuation.lean -/
section
/- Local candidate extension. NOT compiled in the current environment.
   No new axioms or proof placeholders. Does not claim largeExclusion or target.
   The original Delta.lean is preserved separately. -/
namespace ROVGRID.Delta.Continuation
open ROVGRID.Delta

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

-- Exact residue-count certificates, each covering all indices via periodicity.
theorem count6 : fullCount 6 6 := by
  apply certificate 6 24 6 <;> decide +kernel

theorem count12 : fullCount 12 11 := by
  apply certificate 12 24 11 <;> decide +kernel

theorem count18 : fullCount 18 11 := by
  apply certificate 18 24 11 <;> decide +kernel

theorem count24 : fullCount 24 13 := by
  apply certificate 24 24 13 <;> decide +kernel

theorem count42 : fullCount 42 18 := by
  apply certificate 42 48 18 <;> decide +kernel

theorem count66 : fullCount 66 38 := by
  apply certificate 66 120 38 <;> decide +kernel

-- A residue modulo m is uniquely determined by its residue modulo d
-- and its quotient by d. Hence at most m/d lifts per residue.
theorem divisorCountBound {m d C M : Nat}
    (hm : 0 < m) (hd : 0 < d) (hdm : d ∣ m)
    (hc : fullCount d C) (hM : fullCount m M) :
    d * M ≤ m * C := by
  obtain ⟨xs, hx, hxl, hxmem⟩ := hM
  obtain ⟨ys, hy, hyl, hymem⟩ := hc
  have hdmCopy : d ∣ m := hdm
  obtain ⟨k, hk⟩ := hdm
  let s := xs.toFinset
  let t := ys.toFinset
  have hs : s.card = M := by
    change xs.toFinset.card = M
    rw [List.toFinset_card_of_nodup hx, hxl]
  have ht : t.card = C := by
    change ys.toFinset.card = C
    rw [List.toFinset_card_of_nodup hy, hyl]
  let lift : Nat × Nat → Nat := fun z => z.1 + d * z.2
  have hsub : s ⊆ (t ×ˢ Finset.range k).image lift := by
    intro v hv
    have hvlist : v ∈ xs := by simpa [s] using hv
    obtain ⟨n, hn⟩ := (hxmem v).mp hvlist
    have hvlt : v < m := by
      rw [← hn]
      exact Nat.mod_lt (fib n) hm
    have hvrem : v % d ∈ t := by
      change v % d ∈ ys.toFinset
      apply List.mem_toFinset.mpr
      apply (hymem (v % d)).mpr
      refine ⟨n, ?_⟩
      rw [← hn, Nat.mod_mod_of_dvd _ hdmCopy]
    have hvquot : v / d < k := by
      apply (Nat.div_lt_iff_lt_mul hd).2
      simpa [hk, Nat.mul_comm] using hvlt
    apply Finset.mem_image.mpr
    refine ⟨(v % d, v / d), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hvrem, Finset.mem_range.mpr hvquot⟩
    · exact Nat.mod_add_div v d
  have hcard : M ≤ C * k := calc
    M = s.card := hs.symm
    _ ≤ ((t ×ˢ Finset.range k).image lift).card := Finset.card_le_card hsub
    _ ≤ (t ×ˢ Finset.range k).card := Finset.card_image_le
    _ = C * k := by simp [ht]
  calc
    d * M ≤ d * (C * k) := Nat.mul_le_mul_left d hcard
    _ = m * C := by rw [hk]; ac_rfl

-- The historical threshold excludes every modulus with a sufficiently
-- low-density divisor, without enumerating the radius.
theorem excludeByDivisor (a d C : Nat) (ha : 5 ≤ a) (hd : 0 < d)
    (hdiv : d ∣ edges a) (hc : fullCount d C) (hratio : 77*C ≤ 48*d) :
    ¬ fullCount (edges a) (faces a+1) := by
  intro hit
  have he : 0 < edges a := by unfold edges; positivity
  have hp := divisorCountBound he hd hdiv hc hit
  have h1 := Nat.mul_le_mul_left 77 hp
  have h2 := Nat.mul_le_mul_left (edges a) hratio
  have h3 := Nat.mul_lt_mul_of_pos_left (bound a ha) hd
  nlinarith only [h1, h2, h3]

theorem excludeSmallDivisors (a : Nat) (ha : 5 ≤ a)
    (h : 18 ∣ edges a ∨ 24 ∣ edges a ∨ 42 ∣ edges a ∨ 66 ∣ edges a) :
    ¬ fullCount (edges a) (faces a+1) := by
  rcases h with h18 | h24 | h42 | h66
  · exact excludeByDivisor a 18 11 ha (by decide) h18 count18 (by decide)
  · exact excludeByDivisor a 24 13 ha (by decide) h24 count24 (by decide)
  · exact excludeByDivisor a 42 18 ha (by decide) h42 count42 (by decide)
  · exact excludeByDivisor a 66 38 ha (by decide) h66 count66 (by decide)

-- Signed Cassini invariant, avoiding truncated natural subtraction.
theorem cassiniSigned (n : Nat) :
    (fib (n+1) : Int)^2 - (fib n : Int)*(fib (n+1) : Int) -
      (fib n : Int)^2 = (-1 : Int)^n := by
  induction n with
  | zero => norm_num [fib]
  | succ n ih =>
    change (fib (n+2) : Int)^2 - (fib (n+1) : Int)*(fib (n+2) : Int) -
      (fib (n+1) : Int)^2 = (-1 : Int)^(n+1)
    have hf : (fib (n+2) : Int) = (fib n : Int) + (fib (n+1) : Int) := by
      simp only [fib, Nat.cast_add]
    rw [hf, pow_succ (-1 : Int) n, ← ih]
    ring

theorem lucasSquare (n : Nat) :
    (2*(fib (n+1) : Int) - (fib n : Int))^2 =
      5*(fib n : Int)^2 + 4*(-1 : Int)^n := by
  linear_combination 4 * (cassiniSigned n)

-- Elementary algebra behind the finite-field conic count.
theorem conicLine {K : Type*} [Field K] (x y t z c : K)
    (h0 : y^2 - 5*x^2 = c)
    (h1 : (y+t*z)^2 - 5*(x+z)^2 = c) :
    z * ((t^2-5)*z + 2*(y*t-5*x)) = 0 := by
  linear_combination h1 - h0

end ROVGRID.Delta.Continuation

#print axioms ROVGRID.Delta.Continuation.divisorCountBound
#print axioms ROVGRID.Delta.Continuation.excludeSmallDivisors
#print axioms ROVGRID.Delta.Continuation.cassiniSigned
#print axioms ROVGRID.Delta.Continuation.lucasSquare
#print axioms ROVGRID.Delta.Continuation.conicLine
end
