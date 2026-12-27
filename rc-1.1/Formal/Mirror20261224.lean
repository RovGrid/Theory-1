import Std

/- Source: rg_extract/latest/Mirror.lean -/
section
namespace Mirror
-- Digits stored least significant first. Width includes leading zeros.
def value : List Int → Int
  | [] => 0
  | a::s => a + 10 * value s

def valid (s : List Int) := ∀ a ∈ s, 0 ≤ a ∧ a ≤ 9

theorem append (s : List Int) (a : Int) :
    value (s ++ [a]) = value s + 10^s.length * a := by
  induction s with
  | nil => simp [value]
  | cons b s ih =>
    simp only [List.cons_append, value, ih, List.length_cons, Int.pow_succ]
    grind

theorem bound (s : List Int) (h : valid s) :
    0 ≤ value s ∧ value s < 10^s.length := by
  induction s with
  | nil => simp [value]
  | cons b s ih =>
    simp [valid] at h
    have := ih h.2
    simp only [value, List.length_cons, Int.pow_succ]
    omega

-- c is the units carry (-1 at the outermost step, 1 inside).
theorem peel (s : List Int) (a b c : Int)
    (ha : 0 ≤ a ∧ a ≤ 9) (hb : 0 ≤ b ∧ b ≤ 9)
    (hc : c = -1 ∨ c = 1) (hs : valid s)
    (he : 2 * value (b :: (s ++ [a])) + c =
      value (a :: (s.reverse ++ [b])) + (c+1)*10*10^s.length*5) :
    (c = -1 ∧ a = 3 ∧ b = 7 ∨ c = 1 ∧ a = 9 ∧ b = 9) ∧
    2 * value s + 1 = value s.reverse + 10^s.length := by
  have p := bound s hs
  have q := bound s.reverse (by simpa [valid] using hs)
  rw [List.length_reverse] at q
  simp only [value,append,List.length_reverse] at he
  have d : ∃ d : Int, -1 ≤ d ∧ d ≤ 1 ∧ 2*b+c=a+10*d := by
    refine ⟨value s.reverse+10^s.length*b+(c+1)*10^s.length*5-2*(value s+10^s.length*a),?_⟩
    rcases hc with rfl|rfl <;> grind
  obtain ⟨d,hd1,hd2,hd⟩ := d
  have hstep : 2*value s+d-value s.reverse=(b+(c+1)*5-2*a)*10^s.length := by grind
  have lo : -1 ≤ b+(c+1)*5-2*a := by
    apply Classical.byContradiction; intro h
    have hz := Int.mul_le_mul_of_nonneg_right (show b+(c+1)*5-2*a ≤ -2 by omega) (show 0 ≤ (10:Int)^s.length by omega)
    grind
  have hi : b+(c+1)*5-2*a ≤ 1 := by
    apply Classical.byContradiction; intro h
    have hz := Int.mul_le_mul_of_nonneg_right (show 2 ≤ b+(c+1)*5-2*a by omega) (show 0 ≤ (10:Int)^s.length by omega)
    grind
  have no : d ≥ 0 → b+(c+1)*5-2*a ≠ -1 := by
    intro h hh
    rw [hh] at hstep
    omega
  have hh : (c = -1 ∧ a = 3 ∧ b = 7 ∨ c = 1 ∧ a = 9 ∧ b = 9) ∧ d = 1 := by
    rcases hc with h|h <;> (have hdcase : d = -1 ∨ d = 0 ∨ d = 1 := by omega) <;> rcases hdcase with h0|h0|h0 <;> omega
  grind
def nines (s : List Int) := ∀ x ∈ s, x=9

theorem inside (s : List Int) (hs : valid s) :
    2*value s + 1 = value s.reverse + 10^s.length ↔ nines s := by
  match s with
  | [] => simp [nines,value]
  | b :: t =>
    rcases List.eq_nil_or_concat t with h|⟨m,a,h⟩
    · subst t
      simp [value,nines]
      omega
    · rw [List.concat_eq_append] at h
      subst t
      simp [valid] at hs
      have hm : valid m := by intro x hx; exact hs.2 x (.inl hx)
      have ih := inside m hm
      rw [List.reverse_cons,List.reverse_append]
      simp only [List.reverse_singleton,List.singleton_append,List.length_cons,
        List.length_append,Int.pow_succ]
      constructor
      · intro he
        have hh := peel m a b 1 (hs.2 a (.inr rfl)) hs.1 (by decide) hm (by grind)
        have h9 := ih.mp hh.2
        simp [nines] at *
        grind
      · intro h
        simp [nines] at h
        have ht := ih.mpr (by intro x hx; exact h.2 x (.inl hx))
        have ha := h.2 a (.inr rfl)
        simp only [value,append]
        grind
termination_by s.length
decreasing_by simp_all <;> omega

theorem allWidths (a b : Int) (s : List Int)
    (ha : 0 ≤ a ∧ a ≤ 9) (hb : 0 ≤ b ∧ b ≤ 9) (hs : valid s) :
    2*value (b :: (s ++ [a])) - 1 = value (b :: (s ++ [a])).reverse ↔
    a=3 ∧ b=7 ∧ nines s := by
  rw [List.reverse_cons,List.reverse_append]
  simp only [List.reverse_singleton,List.singleton_append]
  constructor
  · intro h
    have hp := peel s a b (-1) ha hb (by decide) hs (by grind)
    exact ⟨by omega,by omega,(inside s hs).mp hp.2⟩
  · rintro ⟨rfl,rfl,h⟩
    have hh := (inside s hs).mpr h
    simp only [value,append]
    grind

theorem two (a b : Int) (ha : 1 ≤ a ∧ a ≤ 9) (_hb : 1 ≤ b ∧ b ≤ 9) :
    2*(10*a+b)-1=10*b+a ↔ a=3 ∧ b=7 := by omega
#print axioms allWidths
#print axioms two
end Mirror
end
