import Lean

namespace RovGrid.ReversibleCreationSelection

/-- Index n represents the positive dimension d=n+1. W is twice the
numerator of the normalized weighted cost, so W(n)/2^(n+2) = J(d). -/
def weighted (a b n : Nat) : Nat :=
  2*a*(n+1) + b*n*(n+1)

/-- Exact strict comparison of normalized scores, with positive denominators. -/
abbrev Better (w : Nat → Nat) (x y : Nat) : Prop :=
  w y * 2^x < w x * 2^y

abbrev EqualScore (w : Nat → Nat) (x y : Nat) : Prop :=
  w y * 2^x = w x * 2^y

def UniquePeak (w : Nat → Nat) (x : Nat) : Prop :=
  ∀ y, y ≠ x → Better w x y

theorem better_asymm {w : Nat → Nat} {x y : Nat} (h : Better w x y) :
    ¬ Better w y x := by
  unfold Better at *
  omega

theorem better_trans {w : Nat → Nat} {x y z : Nat}
    (h₁ : Better w x y) (h₂ : Better w y z) : Better w x z := by
  unfold Better at *
  have hp (k : Nat) : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
  have l := Nat.mul_lt_mul_of_pos_right h₂ (hp x)
  have r := Nat.mul_lt_mul_of_pos_right h₁ (hp z)
  have h : (w z * 2^x) * 2^y < (w x * 2^z) * 2^y := by
    calc
      _ = (w z * 2^y) * 2^x := by ac_rfl
      _ < (w y * 2^z) * 2^x := l
      _ = (w y * 2^x) * 2^z := by ac_rfl
      _ < (w x * 2^y) * 2^z := r
      _ = _ := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_right h

theorem better_succ_iff (w : Nat → Nat) (n : Nat) :
    Better w n (n+1) ↔ w (n+1) < 2*w n := by
  unfold Better
  rw [Nat.pow_succ]
  have h : w n * (2^n*2) = (2*w n)*2^n := by ac_rfl
  rw [h]
  constructor
  · exact Nat.lt_of_mul_lt_mul_right
  · intro h
    exact Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (by decide))

theorem descending_tail (w : Nat → Nat) (p : Nat)
    (h : ∀ n, p ≤ n → Better w n (n+1)) :
    ∀ k, Better w p (p+k+1) := by
  intro k
  induction k with
  | zero => simpa using h p (Nat.le_refl p)
  | succ k ih =>
    have hs := h (p+k+1) (by omega)
    exact better_trans ih hs

theorem weighted_first (a b : Nat) (hb : 0 < b) :
    Better (weighted a b) 1 0 := by
  unfold Better weighted
  simp
  omega

theorem weighted_second (a b : Nat) :
    Better (weighted a b) 2 1 ↔ a < b := by
  unfold Better weighted
  simp
  omega

theorem weighted_second_reverse (a b : Nat) :
    Better (weighted a b) 1 2 ↔ b < a := by
  unfold Better weighted
  simp
  omega

theorem weighted_second_equal (a b : Nat) :
    EqualScore (weighted a b) 2 1 ↔ a = b := by
  unfold EqualScore weighted
  simp
  omega

/-- Every successive score decreases from d=3 onward; exact nonnegative gap. -/
theorem weighted_gap (a b k : Nat) :
    2*weighted a b (k+2) =
      weighted a b (k+3) + 2*a*(k+2) + b*k*(k+3) := by
  unfold weighted
  grind

theorem weighted_descends (a b : Nat) (ha : 0 < a) (n : Nat) (hn : 2 ≤ n) :
    Better (weighted a b) n (n+1) := by
  rw [better_succ_iff]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
  subst n
  have eq := weighted_gap a b k
  have hp : 0 < 2*a*(k+2) := Nat.mul_pos (Nat.mul_pos (by decide) ha) (by omega)
  rw [Nat.add_comm 2 k]
  change weighted a b (k+3) < 2*weighted a b (k+2)
  omega

theorem weighted_peak_three (a b : Nat) (ha : 0 < a) (hab : a < b) :
    UniquePeak (weighted a b) 2 := by
  intro y hy
  have h21 := (weighted_second a b).2 hab
  have h10 := weighted_first a b (by omega)
  by_cases h0 : y = 0
  · subst y
    exact better_trans h21 h10
  by_cases h1 : y = 1
  · subst y
    exact h21
  have h3 : 3 ≤ y := by omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h3
  subst y
  have ht := descending_tail (weighted a b) 2 (weighted_descends a b ha) k
  simpa only [show 2+k+1 = 3+k by omega] using ht

theorem weighted_peak_two (a b : Nat) (hb : 0 < b) (hba : b < a) :
    UniquePeak (weighted a b) 1 := by
  intro y hy
  have h12 := (weighted_second_reverse a b).2 hba
  by_cases h0 : y = 0
  · subst y
    exact weighted_first a b hb
  by_cases h2 : y = 2
  · subst y
    exact h12
  have h3 : 3 ≤ y := by omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h3
  subst y
  have ht := descending_tail (weighted a b) 2 (weighted_descends a b (by omega)) k
  have hh := better_trans h12 ht
  simpa only [show 2+k+1 = 3+k by omega] using hh

theorem peak_three_iff (a b : Nat) (ha : 0 < a) :
    UniquePeak (weighted a b) 2 ↔ a < b := by
  constructor
  · intro h
    exact (weighted_second a b).1 (h 1 (by decide))
  · exact weighted_peak_three a b ha

theorem peak_two_iff (a b : Nat) (hb : 0 < b) :
    UniquePeak (weighted a b) 1 ↔ b < a := by
  constructor
  · intro h
    exact (weighted_second_reverse a b).1 (h 2 (by decide))
  · exact weighted_peak_two a b hb

theorem weighted_tie (a : Nat) (ha : 0 < a) :
    EqualScore (weighted a a) 2 1 ∧
    ∀ y, y ≠ 1 → y ≠ 2 →
      Better (weighted a a) 1 y ∧ Better (weighted a a) 2 y := by
  refine ⟨(weighted_second_equal a a).2 rfl, ?_⟩
  intro y h1 h2
  have eq := (weighted_second_equal a a).2 rfl
  unfold EqualScore at eq
  have transfer : Better (weighted a a) 1 y ↔ Better (weighted a a) 2 y := by
    unfold Better
    change weighted a a y * 2 < weighted a a 1 * 2^y ↔
      weighted a a y * 4 < weighted a a 2 * 2^y
    have e : weighted a a 2 = 2*weighted a a 1 := by omega
    rw [e]
    rw [Nat.mul_assoc]
    omega
  by_cases h0 : y = 0
  · subst y
    have h := weighted_first a a ha
    exact ⟨h, transfer.1 h⟩
  have h3 : 3 ≤ y := by omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h3
  subst y
  have ht := descending_tail (weighted a a) 2 (weighted_descends a a ha) k
  have hh : Better (weighted a a) 2 (3+k) := by
    simpa only [show 2+k+1 = 3+k by omega] using ht
  exact ⟨transfer.2 hh, hh⟩

/-- A single active direction costs two flips to create and restore. -/
def cost (k : Nat) := 2*k

theorem unit_cost : cost 1 = 2 := rfl
theorem pair_cost : cost 2 = 4 := rfl

theorem creation_score (n : Nat) : weighted 2 4 n = 4*(n+1)^2 := by
  unfold weighted
  grind

theorem reversible_creation_selects_three : UniquePeak (weighted 2 4) 2 :=
  weighted_peak_three 2 4 (by decide) (by decide)

/-- Twice the weighted cost through third order; d = n+1.
2J numerator = 4d+4d(d-1)+2d(d-1)(d-2). -/
def tripleWeighted (n : Nat) : Nat :=
  weighted 2 4 n + 2*(n+1)*n*(n-1)

theorem triple_gap (k : Nat) :
    2*tripleWeighted (k+4) =
      tripleWeighted (k+5) + 2*k^3 + 22*k^2 + 72*k + 56 := by
  unfold tripleWeighted weighted
  have h₁ : k+4-1 = k+3 := by omega
  have h₂ : k+5-1 = k+4 := by omega
  rw [h₁,h₂]
  grind

theorem triple_descends (n : Nat) (hn : 4 ≤ n) :
    Better tripleWeighted n (n+1) := by
  rw [better_succ_iff]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
  subst n
  have h := triple_gap k
  rw [Nat.add_comm 4 k]
  change tripleWeighted (k+5) < 2*tripleWeighted (k+4)
  omega

theorem triple_peak_four : UniquePeak tripleWeighted 3 := by
  intro y hy
  have h01 : Better tripleWeighted 3 0 := by decide
  have h11 : Better tripleWeighted 3 1 := by decide
  have h21 : Better tripleWeighted 3 2 := by decide
  have h41 : Better tripleWeighted 3 4 := by decide
  by_cases h0 : y = 0
  · simpa [h0] using h01
  by_cases h1 : y = 1
  · simpa [h1] using h11
  by_cases h2 : y = 2
  · simpa [h2] using h21
  by_cases h4 : y = 4
  · simpa [h4] using h41
  have h5 : 5 ≤ y := by omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h5
  subst y
  have ht := descending_tail tripleWeighted 4 triple_descends k
  have hh := better_trans h41 ht
  simpa only [show 4+k+1 = 5+k by omega] using hh

/-- Sum of Hamming weights over all binary words. Appending a binary
coordinate duplicates all old words and adds one active entry to half. -/
def allActive : Nat → Nat
  | 0 => 0
  | n+1 => 2*allActive n + 2^n

theorem all_rank_cost (d : Nat) : 2*allActive d = d*2^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [allActive, Nat.pow_succ]
    calc
      2*(2*allActive d+2^d) = 2*(2*allActive d)+2*2^d := by grind
      _ = 2*(d*2^d)+2*2^d := by rw [ih]
      _ = (d+1)*(2^d*2) := by grind

theorem all_rank_normalized_grows (d : Nat) :
    2*allActive d * 2^(d+1) < 2*allActive (d+1) * 2^d := by
  rw [all_rank_cost d, all_rank_cost (d+1)]
  have hp : 0 < (2:Nat)^d * 2^(d+1) :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  calc
    d*2^d*2^(d+1) = d*(2^d*2^(d+1)) := by ac_rfl
    _ < (d+1)*(2^d*2^(d+1)) := Nat.mul_lt_mul_of_pos_right (by omega) hp
    _ = _ := by ac_rfl

theorem reversible_flip (x : Bool) : Bool.not (Bool.not x) = x := by
  cases x <;> decide

theorem pair_only_not_unrestricted :
    Better (weighted 2 4) 2 3 ∧ Better tripleWeighted 3 2 := by decide

/-- Pascal recurrence from adding an inactive or active coordinate. -/
def rankCount : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | d+1, 0 => rankCount d 0
  | d+1, k+1 => rankCount d (k+1) + rankCount d k

theorem rank_zero (d : Nat) : rankCount d 0 = 1 := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih

theorem rank_one (d : Nat) : rankCount d 1 = d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [rankCount, ih, rank_zero]

theorem rank_two (n : Nat) : 2*rankCount (n+1) 2 = n*(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [rankCount, rank_one]
    calc
      2*(rankCount (n+1) 2 + (n+1)) =
        2*rankCount (n+1) 2 + 2*(n+1) := by grind
      _ = _ := by rw [ih]; grind

theorem rank_three (n : Nat) :
    6*rankCount (n+1) 3 = (n+1)*n*(n-1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [rankCount]
    have ht := rank_two n
    cases n with
    | zero => decide
    | succ n =>
      simp only [Nat.add_sub_cancel] at ih ⊢ ht
      calc
        6*(rankCount (n+1+1) 3 + rankCount (n+1+1) 2) =
          6*rankCount (n+1+1) 3 + 3*(2*rankCount (n+1+1) 2) := by grind
        _ = _ := by rw [ih,ht]; grind

theorem weighted_from_counts (a b n : Nat) :
    weighted a b n = 2*(a*rankCount (n+1) 1 + b*rankCount (n+1) 2) := by
  have h := rank_two n
  rw [rank_one]
  unfold weighted
  calc
    _ = 2*a*(n+1) + b*(2*rankCount (n+1) 2) := by rw [h]; ac_rfl
    _ = _ := by grind

theorem triple_from_counts (n : Nat) :
    tripleWeighted n =
      2*(cost 1 * rankCount (n+1) 1 + cost 2 * rankCount (n+1) 2 +
        cost 3 * rankCount (n+1) 3) := by
  unfold tripleWeighted
  rw [weighted_from_counts]
  have h := rank_three n
  unfold cost
  calc
    _ = 2*(2*rankCount (n+1) 1 + 4*rankCount (n+1) 2) +
        2*(6*rankCount (n+1) 3) := by rw [h]; ac_rfl
    _ = _ := by grind

/-- Explicit list of weights of all binary words, with multiplicity.
This is the weight histogram before collecting identical weights. -/
def wordWeights : Nat → List Nat
  | 0 => [0]
  | d+1 => wordWeights d ++ (wordWeights d).map Nat.succ

theorem wordWeights_length (d : Nat) : (wordWeights d).length = 2^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [wordWeights,List.length_append,List.length_map,ih,Nat.pow_succ]
    omega

theorem sum_map_succ (l : List Nat) : (l.map Nat.succ).sum = l.sum + l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.length_cons]
    omega

theorem wordWeights_sum (d : Nat) : (wordWeights d).sum = allActive d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [wordWeights,List.sum_append,sum_map_succ,ih,wordWeights_length,allActive]
    omega

theorem all_rank_word_cost (d : Nat) :
    2*(wordWeights d).sum = d*2^d := by
  rw [wordWeights_sum,all_rank_cost]

/-- Positive rational weights a/c and b/e are compared exactly after scaling
both by the same positive integer c*e. -/
def rationalWeighted (a c b e : Nat) := weighted (a*e) (b*c)

theorem rational_peak_three_iff (a c b e : Nat)
    (ha : 0 < a) (he : 0 < e) :
    UniquePeak (rationalWeighted a c b e) 2 ↔ a*e < b*c :=
  peak_three_iff (a*e) (b*c) (Nat.mul_pos ha he)

theorem rational_peak_two_iff (a c b e : Nat)
    (hb : 0 < b) (hc : 0 < c) :
    UniquePeak (rationalWeighted a c b e) 1 ↔ b*c < a*e :=
  peak_two_iff (a*e) (b*c) (Nat.mul_pos hb hc)

theorem rational_tie (a c b e : Nat)
    (ha : 0 < a) (he : 0 < e) (h : a*e = b*c) :
    EqualScore (rationalWeighted a c b e) 2 1 ∧
    ∀ y, y ≠ 1 → y ≠ 2 →
      Better (rationalWeighted a c b e) 1 y ∧ Better (rationalWeighted a c b e) 2 y := by
  unfold rationalWeighted
  rw [← h]
  exact weighted_tie (a*e) (Nat.mul_pos ha he)

theorem unique_peak_exclusive (w : Nat → Nat) (x y : Nat)
    (hx : UniquePeak w x) (hy : UniquePeak w y) : x = y := by
  by_cases h : x = y
  · exact h
  · exact False.elim (better_asymm (hx y (Ne.symm h)) (hy x h))

/-- Every elementary activation or deactivation changes support size by one.
Walk records the number of such steps, not the number of possible routes. -/
inductive Walk : Nat → Nat → Nat → Prop where
  | nil (x : Nat) : Walk x x 0
  | snoc {x y z n : Nat} : Walk x y n →
      (z = y+1 ∨ y = z+1) → Walk x z (n+1)

theorem walk_bounds {x y n : Nat} (h : Walk x y n) :
    x ≤ y+n ∧ y ≤ x+n := by
  induction h with
  | nil => omega
  | snoc h hs ih => rcases hs with h | h <;> omega

theorem walk_prepend {x y z n : Nat} (hs : y = x+1 ∨ x = y+1)
    (h : Walk y z n) : Walk x z (n+1) := by
  induction h with
  | nil => exact Walk.snoc (Walk.nil x) hs
  | snoc h ht ih =>
    exact Walk.snoc ih ht

theorem create_walk (k : Nat) : Walk 0 k k := by
  induction k with
  | zero => exact Walk.nil 0
  | succ k ih => exact Walk.snoc ih (Or.inl rfl)

theorem restore_walk (k : Nat) : Walk k 0 k := by
  induction k with
  | zero => exact Walk.nil 0
  | succ k ih => exact walk_prepend (Or.inr rfl) ih

theorem cycle_cost_lower {k p q : Nat}
    (creation : Walk 0 k p) (restoration : Walk k 0 q) :
    cost k ≤ p+q := by
  have hc := walk_bounds creation
  have hr := walk_bounds restoration
  unfold cost
  omega

theorem cycle_cost_attained (k : Nat) :
    ∃ p q, Walk 0 k p ∧ Walk k 0 q ∧ p+q = cost k :=
  ⟨k,k,create_walk k,restore_walk k,by unfold cost; omega⟩

theorem min_cycle_cost (k t : Nat) :
    (∃ p q, Walk 0 k p ∧ Walk k 0 q ∧ p+q = t) → cost k ≤ t := by
  rintro ⟨p,q,hp,hq,ht⟩
  exact ht ▸ cycle_cost_lower hp hq

end RovGrid.ReversibleCreationSelection
